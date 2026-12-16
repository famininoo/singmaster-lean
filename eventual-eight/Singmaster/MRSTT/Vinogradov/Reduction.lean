-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Vinogradov.Defs
import Mathlib.Analysis.Calculus.Taylor

/-!
# Vinogradov's exponential sum estimate: reduction to polynomial phases

Lemma 4.1 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen is Iwaniec–Kowalski, Theorem 8.25
(Vinogradov's exponential sum estimate). Its proof starts (IK Steps I–II) by a Taylor expansion of
`f` at `n` to degree `R = 10 ⌈log F / log X⌉` and an average over the shifts `q = x y`,
`1 ≤ x, y ≤ V = ⌊X^(1/4)⌋`; this file proves that reduction:

* `taylor_iteratedDeriv`: Taylor's formula with Lagrange remainder for `f` smooth on an open set;
* `norm_expSum_le_avg`: `|∑_n e(f(n))|` is at most the average over `n` of
  `|∑_{x,y ≤ V} e(F_n(x y))|` plus `V² + 2π (b - a + 1) B V^(2(R+1))`, where `F_n` is the Taylor
  polynomial `vinoPoly f R n` and `B` bounds `|f^(R+1)| / (R+1)!`;
* `VinogradovPoly`: the statement that this average has the saving of Lemma 4.1 (the content of
  IK pp. 217–225), and `vinogradov_expSum_of_poly`: Lemma 4.1 follows from `VinogradovPoly`.
-/

namespace Singmaster

open Finset
open scoped Real

/-- **Taylor's formula** with Lagrange remainder, for a function smooth on an open set. -/
theorem taylor_iteratedDeriv {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) {u v : ℝ} (huv : u < v) (hsub : Set.Icc u v ⊆ U)
    (N : ℕ) : ∃ ξ ∈ Set.Ioo u v, f v - ∑ k ∈ range (N + 1),
      iteratedDeriv k f u / k.factorial * (v - u) ^ k =
        iteratedDeriv (N + 1) f ξ * (v - u) ^ (N + 1) / (N + 1).factorial := by
  have hI : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv.le
  have hudo : UniqueDiffOn ℝ (Set.uIcc u v) := by
    rw [hI]; exact uniqueDiffOn_Icc huv
  have hcd : ∀ m : ℕ, ContDiffOn ℝ m f (Set.uIcc u v) := fun m =>
    (hf.of_le (by exact_mod_cast le_top)).mono (hI ▸ hsub)
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin N f (Set.uIcc u v)) (Set.uIoo u v) :=
    ((hcd (N + 1)).differentiableOn_iteratedDerivWithin (by exact_mod_cast N.lt_succ_self)
      hudo).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange huv.ne (hcd N) hdiff
  have hat : ∀ (m : ℕ), ∀ x ∈ Set.Icc u v,
      iteratedDerivWithin m f (Set.uIcc u v) x = iteratedDeriv m f x :=
    fun m x hx => iteratedDerivWithin_eq_iteratedDeriv hudo
      (((hf.of_le (by exact_mod_cast le_top)).contDiffAt (hU.mem_nhds (hsub hx)))) (hI ▸ hx)
  refine ⟨ξ, by rwa [Set.uIoo_of_le huv.le] at hξ, ?_⟩
  rw [Set.uIoo_of_le huv.le] at hξ
  rw [hat _ ξ (Set.Ioo_subset_Icc_self hξ)] at h
  rw [taylor_within_apply] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hat k u (Set.left_mem_Icc.2 huv.le), smul_eq_mul]
  ring

/-- The Taylor polynomial of degree `R` of `f` at `n`, evaluated at `q`:
`F_n(q) = ∑_{r ≤ R} f⁽ʳ⁾(n) / r! * q ^ r`. -/
noncomputable def vinoPoly (f : ℝ → ℝ) (R : ℕ) (n q : ℝ) : ℝ :=
  ∑ r ∈ range (R + 1), iteratedDeriv r f n / r.factorial * q ^ r

/-- Shifting the summation variable of a sum of unimodular terms by `q ≤ Q` and dropping the
last `Q` terms changes the sum by at most `Q`. -/
theorem norm_sum_shift_le (g : ℤ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (A B : ℤ) (Q q : ℕ) (hq : q ≤ Q) :
    ‖∑ n ∈ Icc A B, g n - ∑ n ∈ Icc A (B - Q), g (n + q)‖ ≤ Q := by
  have hsub : (Icc A (B - Q)).image (· + (q : ℤ)) ⊆ Icc A B := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have himg : ∑ n ∈ Icc A (B - Q), g (n + q) =
      ∑ m ∈ (Icc A (B - Q)).image (· + (q : ℤ)), g m := by
    rw [Finset.sum_image]
    intro x _ y _ h
    simpa using h
  rw [himg, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ)), ‖g m‖
      ≤ ∑ m ∈ Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ)), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => hg m
    _ = ((Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ))).card : ℝ) := by simp
    _ ≤ Q := by
        have h1 := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_image_of_injective _ (add_left_injective _), Int.card_Icc,
          Int.card_Icc] at h1
        have : (Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ))).card ≤ Q := by
          omega
        exact_mod_cast this

/-- The Taylor error of `f(n + q)` against `F_n(q)`. -/
theorem abs_sub_vinoPoly_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1))) (R : ℕ) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (R + 1) f t| / (R + 1).factorial ≤ B)
    {n q : ℝ} (hn : a ≤ n) (hq : 0 < q) (hnq : n + q ≤ b) :
    |f (n + q) - vinoPoly f R n q| ≤ B * q ^ (R + 1) := by
  have hsub : Set.Icc n (n + q) ⊆ Set.Ioo (a - 1) (b + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ξ, hξ, h⟩ := taylor_iteratedDeriv isOpen_Ioo hf (show n < n + q by linarith) hsub R
  rw [add_sub_cancel_left] at h
  have h' : f (n + q) - vinoPoly f R n q =
      iteratedDeriv (R + 1) f ξ * q ^ (R + 1) / (R + 1).factorial := by
    rw [← h, vinoPoly]
  rw [h', abs_div, abs_mul, abs_pow, abs_of_pos hq, Nat.abs_cast, mul_comm, mul_div_assoc,
    mul_comm]
  have hξ' : ξ ∈ Set.Icc a b := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have := hB ξ hξ'
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Averaging over `q = x y`.** The sum of `e(f(n))` is bounded by the averaged sum of the
Taylor polynomials `e(F_n(x y))` over `1 ≤ x, y ≤ V`, plus the boundary term `V²` and the Taylor
error. -/
theorem norm_expSum_le_avg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1))) (R V : ℕ)
    (hV : 1 ≤ V) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (R + 1) f t| / (R + 1).factorial ≤ B) :
    ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤
      ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ +
      (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by
  set S := ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n) with hS
  set P : Finset (ℕ × ℕ) := Icc 1 V ×ˢ Icc 1 V with hP
  set E : ℝ := (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) with hE
  have hB0 : 0 ≤ B :=
    (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans (hB a ⟨le_rfl, hab⟩)
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  let T : ℕ × ℕ → ℂ := fun p => ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
    vinoE (vinoPoly f R n ((p.1 * p.2 : ℕ) : ℝ))
  have key : ∀ p ∈ P, ‖S - T p‖ ≤ E := by
    intro p hp
    rw [hP, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hp
    set q : ℕ := p.1 * p.2 with hq
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hqV : q ≤ V ^ 2 := by
      rw [hq, sq]; exact Nat.mul_le_mul hx2 hy2
    have h1 := norm_sum_shift_le (fun n : ℤ => vinoE (f n)) (fun n => (norm_vinoE _).le)
      ⌈a⌉ ⌊b⌋ (V ^ 2) q hqV
    have h2 : ‖∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ)) - T p‖ ≤
        2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by
      rw [show T p = ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
        vinoE (vinoPoly f R n q) from rfl, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
          ‖vinoE (f ((n + q : ℤ) : ℝ)) - vinoE (vinoPoly f R n q)‖ ≤
            2 * π * (B * (V : ℝ) ^ (2 * (R + 1))) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hna : a ≤ n := (Int.le_ceil a).trans (by exact_mod_cast hn.1)
        have hnb : (n : ℝ) + q ≤ b := by
          have h3 : n + (q : ℤ) ≤ ⌊b⌋ := by
            have : (q : ℤ) ≤ ((V ^ 2 : ℕ) : ℤ) := by exact_mod_cast hqV
            omega
          have h4 : ((n + (q : ℤ) : ℤ) : ℝ) ≤ b :=
            (Int.cast_le.2 h3).trans (Int.floor_le b)
          push_cast at h4
          exact h4
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
        have h5 := abs_sub_vinoPoly_le hf R hB hna hqpos hnb
        have h6 : (q : ℝ) ^ (R + 1) ≤ (V : ℝ) ^ (2 * (R + 1)) := by
          rw [pow_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          exact_mod_cast hqV
        refine (norm_vinoE_sub_le _ _).trans ?_
        push_cast
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h6 hB0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ))).card : ℝ) ≤ b - a + 1 := by
        rw [Int.card_Icc]
        have h7 : ((⌊b⌋ - ((V ^ 2 : ℕ) : ℤ) + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ b - a + 1 := by
          have := Int.floor_le b
          have := Int.le_ceil a
          have : (0 : ℝ) ≤ (V : ℝ) ^ 2 := by positivity
          push_cast
          linarith
        rcases le_or_gt 0 (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ) + 1 - ⌈a⌉) with h8 | h8
        · rw [← Int.cast_natCast, Int.toNat_of_nonneg h8]
          exact h7
        · rw [Int.toNat_of_nonpos h8.le]
          simp
          linarith
      calc ((Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ))).card : ℝ) *
            (2 * π * (B * (V : ℝ) ^ (2 * (R + 1))))
          ≤ (b - a + 1) * (2 * π * (B * (V : ℝ) ^ (2 * (R + 1)))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by ring
    have h1' : ‖S - ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ))‖ ≤
        (V : ℝ) ^ 2 := by
      have := h1
      simpa using this
    calc ‖S - T p‖ = ‖(S - ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
            vinoE (f ((n + q : ℤ) : ℝ))) +
          (∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ)) - T p)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1' h2)
  have hPcard : (P.card : ℝ) = (V : ℝ) ^ 2 := by simp [hP, sq]
  have hsum : ‖∑ p ∈ P, (S - T p)‖ ≤ P.card * E := by
    refine (norm_sum_le_of_le _ key).trans ?_
    simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hPpos : (0 : ℝ) < P.card := by rw [hPcard]; positivity
  have hTsum : ‖∑ p ∈ P, T p‖ ≤ ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ := by
    have hc : ∑ p ∈ P, T p = ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
        ∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ)) := by
      rw [Finset.sum_comm, hP]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_product]
    rw [hc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      norm_nonneg _)
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have hS' : (P.card : ℝ) * ‖S‖ ≤ (P.card : ℝ) * E + ‖∑ p ∈ P, T p‖ := by
    have : (P.card : ℝ) * ‖S‖ = ‖(P.card : ℂ) * S‖ := by
      rw [norm_mul]; simp
    rw [this]
    calc ‖(P.card : ℂ) * S‖ = ‖((P.card : ℂ) * S - ∑ p ∈ P, T p) + ∑ p ∈ P, T p‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsum le_rfl)
  rw [hPcard] at hS' hPpos
  have : ‖S‖ ≤ ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ + E := by
    have hne : ((V : ℝ) ^ 2) ≠ 0 := hPpos.ne'
    calc ‖S‖ = ((V : ℝ) ^ 2)⁻¹ * ((V : ℝ) ^ 2 * ‖S‖) := by field_simp
      _ ≤ ((V : ℝ) ^ 2)⁻¹ * ((V : ℝ) ^ 2 * E + ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
          ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖) := by
          gcongr
          exact hS'.trans (by linarith [hTsum])
      _ = _ := by field_simp; ring
  linarith [this, hE]

/-- The exponent bookkeeping behind the Taylor error: with `A = log F / log X`,
`10 A + 1 ≤ r ≤ 13 A` and `log α · log F² / log X³ < 1/2197`, one has
`r³ log α + log F - r log X / 2 ≤ - log X / 2`. -/
theorem taylor_exponent_le {L LF lα r : ℝ} (hL : 0 < L) (hLF : 4 * L ≤ LF) (hlα : 0 ≤ lα)
    (hs : lα * LF ^ 2 / L ^ 3 < 1 / 2197) (hr1 : 10 * (LF / L) + 1 ≤ r)
    (hr2 : r ≤ 13 * (LF / L)) : r ^ 3 * lα + LF - r * L / 2 ≤ -L / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = LF / L := ⟨_, rfl⟩
  rw [← hA] at hr1 hr2
  have hLFA : LF = A * L := by rw [hA]; field_simp
  have hA4 : 4 ≤ A := by
    rw [hA, le_div_iff₀ hL]; exact hLF
  have hr0 : 0 ≤ r := by linarith
  have h1 : lα * A ^ 2 < L / 2197 := by
    have : lα * LF ^ 2 / L ^ 3 = lα * A ^ 2 / L := by rw [hLFA]; field_simp
    rw [this, div_lt_iff₀ hL] at hs
    linarith
  have h2 : r ^ 3 ≤ (13 * A) ^ 3 := pow_le_pow_left₀ hr0 hr2 3
  have h3 : r ^ 3 * lα ≤ LF := by
    calc r ^ 3 * lα ≤ (13 * A) ^ 3 * lα := mul_le_mul_of_nonneg_right h2 hlα
      _ = 2197 * A * (lα * A ^ 2) := by ring
      _ ≤ 2197 * A * (L / 2197) := by gcongr
      _ = LF := by rw [hLFA]; ring
  have h4 : (10 * A + 1) * L / 2 ≤ r * L / 2 := by gcongr
  rw [hLFA] at h3 ⊢
  nlinarith [h3, h4]

/-- The two-sided derivative hypothesis of Vinogradov's estimate (MRSTT, Lemma 4.1). -/
def VinoDerivBound (X F α a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
    α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
      t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F

/-- **Vinogradov's estimate for polynomial phases** (Iwaniec–Kowalski, pp. 217–225): after the
Taylor reduction of `norm_expSum_le_avg`, the average over `n` of the sums
`|∑_{x, y ≤ V} e(F_n(x y))|`, with `V = ⌊X^(1/4)⌋` and `F_n` the Taylor polynomial of degree
`10 ⌈log F / log X⌉` of `f` at `n`, has the saving of Lemma 4.1. -/
def VinogradovPoly : Prop := ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    VinoDerivBound X F α a b f →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    (((⌊X ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊, ∑ y ∈ Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊,
        vinoE (vinoPoly f (10 * ⌈Real.log F / Real.log X⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2)

/-- **Lemma 4.1 from the polynomial-phase estimate.** -/
theorem vinogradov_expSum_of_poly (h : VinogradovPoly) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2) := by
  obtain ⟨c₀, hc₀, δ₀, hδ₀, C₀, hC₀, hh⟩ := h
  refine ⟨min c₀ 8, lt_min hc₀ (by norm_num), min δ₀ (1 / 2197), lt_min hδ₀ (by norm_num),
    C₀ + 11, by positivity, ?_⟩
  intro X F α a b f hX hF hα ha hab hb hcd hder hsmall
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLF : 4 * Real.log X ≤ Real.log F := by
    have := Real.log_le_log (by positivity) hF
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hα0 : 0 < α := by linarith
  have hlα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hsmall₀ : Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ₀ :=
    hsmall.trans_le (min_le_left _ _)
  have hsmall₁ : Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < 1 / 2197 :=
    hsmall.trans_le (min_le_right _ _)
  set L := Real.log X with hLdef
  set LF := Real.log F with hLFdef
  set A := LF / L with hAdef
  have hA4 : 4 ≤ A := by rw [hAdef, le_div_iff₀ hL]; exact hLF
  set Rn : ℕ := 10 * ⌈A⌉₊ with hRn
  have hceil1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have hceil2 : (⌈A⌉₊ : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceilZ : ((⌈A⌉ : ℤ) : ℝ) = (⌈A⌉₊ : ℝ) := by
    rw [← Int.natCast_ceil_eq_ceil (by linarith), Int.cast_natCast]
  set V : ℕ := ⌊X ^ ((1 : ℝ) / 4)⌋₊ with hVdef
  have hXq : 1 ≤ X ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hV : 1 ≤ V := Nat.le_floor (by simpa using hXq)
  have hVle : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hexpL : X = Real.exp L := (Real.exp_log hX0).symm
  -- bound on `V ^ 2`
  have hV2 : (V : ℝ) ^ 2 ≤ Real.exp (L / 2) := by
    calc (V : ℝ) ^ 2 ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
      _ = Real.exp (L / 2) := by
        rw [Real.rpow_def_of_pos hX0, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
  set r : ℕ := Rn + 1 with hr
  set B : ℝ := α ^ ((r : ℝ) ^ 3) * F / X ^ r with hBdef
  have hr1 : 1 ≤ r := by omega
  have hrcast : (r : ℝ) = 10 * (⌈A⌉₊ : ℝ) + 1 := by simp [hr, hRn]
  have hrle : (r : ℝ) ≤ 10 * ((⌈A⌉ : ℤ) : ℝ) + 1 := by rw [hceilZ, hrcast]
  have hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (Rn + 1) f t| / (Rn + 1).factorial ≤ B := by
    intro t ht
    have htX : X ≤ t := ha.trans ht.1
    have h1 := (hder r hr1 hrle t ht).2
    have hfac : (0 : ℝ) < r.factorial := by positivity
    have hXr : 0 < X ^ r := by positivity
    have h2 : X ^ r * (|iteratedDeriv r f t| / r.factorial) ≤ α ^ ((r : ℝ) ^ 3) * F := by
      calc X ^ r * (|iteratedDeriv r f t| / r.factorial)
          ≤ t ^ r * (|iteratedDeriv r f t| / r.factorial) := by gcongr
        _ = t ^ r * |iteratedDeriv r f t| / r.factorial := by ring
        _ ≤ _ := h1
    rw [hBdef, le_div_iff₀ hXr, mul_comm]
    exact h2
  have h1 : ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤
      ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f Rn n ((x * y : ℕ) : ℝ))‖ +
      (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1)) :=
    norm_expSum_le_avg hab hcd Rn V hV hB
  have havg : ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f Rn n ((x * y : ℕ) : ℝ))‖ ≤
      C₀ * α * X * Real.exp (-c₀ * L ^ 3 / LF ^ 2) :=
    hh X F α a b f hX hF hα ha hab hb hcd hder hsmall₀
  -- the exponential saving
  have hLF2 : 16 * L ^ 2 ≤ LF ^ 2 := by nlinarith
  have hLFpos : 0 < LF := by linarith
  have hK : L ^ 3 / LF ^ 2 ≤ L / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hL 2]
  have hK0 : 0 ≤ L ^ 3 / LF ^ 2 := by positivity
  have hmin : min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ L / 2 := by
    calc min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ 8 * (L / 16) := by
          gcongr
          exact min_le_right _ _
      _ = L / 2 := by ring
  set Ec : ℝ := Real.exp (-min c₀ 8 * L ^ 3 / LF ^ 2) with hEc
  have hEcdef : -min c₀ 8 * L ^ 3 / LF ^ 2 = -(min c₀ 8 * (L ^ 3 / LF ^ 2)) := by ring
  have hEc1 : Real.exp (-L / 2) ≤ Ec := by
    rw [hEc, hEcdef]
    exact Real.exp_le_exp.2 (by linarith)
  have hEc2 : Real.exp (-c₀ * L ^ 3 / LF ^ 2) ≤ Ec := by
    rw [hEc, hEcdef, show -c₀ * L ^ 3 / LF ^ 2 = -(c₀ * (L ^ 3 / LF ^ 2)) by ring]
    refine Real.exp_le_exp.2 ?_
    have : min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ c₀ * (L ^ 3 / LF ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hK0
    linarith
  have hXexp : X * Real.exp (-L / 2) = Real.exp (L / 2) := by
    rw [hexpL, ← Real.exp_add]
    congr 1; ring
  have hEc0 : 0 < Ec := Real.exp_pos _
  have hXE : Real.exp (L / 2) ≤ α * X * Ec := by
    calc Real.exp (L / 2) = X * Real.exp (-L / 2) := hXexp.symm
      _ ≤ X * Ec := by gcongr
      _ ≤ α * (X * Ec) := le_mul_of_one_le_left (mul_pos hX0 hEc0).le hα
      _ = α * X * Ec := by ring
  -- the Taylor error
  have hF0 : 0 < F := by linarith [pow_pos hX0 4]
  have hBpos : 0 < B := div_pos (mul_pos (Real.rpow_pos_of_pos hα0 _) hF0) (pow_pos hX0 r)
  have hBV : B * (V : ℝ) ^ (2 * (Rn + 1)) ≤ Real.exp (-L / 2) := by
    have hr3 : (V : ℝ) ^ (2 * r) ≤ Real.exp (r * L / 2) := by
      rw [pow_mul]
      calc ((V : ℝ) ^ 2) ^ r ≤ Real.exp (L / 2) ^ r := by gcongr
        _ = Real.exp (r * L / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hBe : B = Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L) := by
      rw [hBdef, Real.rpow_def_of_pos hα0, Real.exp_sub, Real.exp_add,
        show X ^ r = Real.exp (r * L) by rw [Real.exp_nat_mul, ← hexpL],
        show F = Real.exp LF from (Real.exp_log hF0).symm]
    have hexp := taylor_exponent_le hL hLF hlα hsmall₁ (r := (r : ℝ))
      (by rw [hrcast, ← hAdef]; linarith) (by rw [hrcast, ← hAdef]; linarith)
    calc B * (V : ℝ) ^ (2 * r) ≤ Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L) *
          Real.exp (r * L / 2) := by rw [hBe]; gcongr
      _ = Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L + r * L / 2) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (-L / 2) := Real.exp_le_exp.2 (by linarith)
  have hE2 : 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1)) ≤ 10 * Real.exp (L / 2) := by
    have hpi := Real.pi_lt_d2
    have hba : b - a + 1 ≤ X + 1 := by linarith
    have hX1 : X + 1 ≤ 3 / 2 * X := by linarith
    have hB0 : 0 ≤ B * (V : ℝ) ^ (2 * (Rn + 1)) := mul_nonneg hBpos.le (by positivity)
    calc 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1))
        = (2 * π * (b - a + 1)) * (B * (V : ℝ) ^ (2 * (Rn + 1))) := by ring
      _ ≤ (2 * π * (3 / 2 * X)) * Real.exp (-L / 2) := by
          gcongr
          exact hba.trans hX1
      _ = 3 * π * Real.exp (L / 2) := by rw [← hXexp]; ring
      _ ≤ 10 * Real.exp (L / 2) := by gcongr; linarith
  have hfinal : ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤ (C₀ + 11) * α * X * Ec := by
    have hav : C₀ * α * X * Real.exp (-c₀ * L ^ 3 / LF ^ 2) ≤ C₀ * α * X * Ec := by
      gcongr
    linarith [h1, havg, hav, hV2, hXE, hE2]
  exact hfinal

end Singmaster
