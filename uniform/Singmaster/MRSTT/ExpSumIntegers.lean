-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Statements
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exponential sums over integers (MRSTT, Proposition 4.2)

Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture in the interior of Pascal's
triangle*, Proposition 4.2: for `j ≪ log^{1/2} X`, `N, M ≪ exp (log^{3/2-ε} X)` and an interval
`I ⊆ [X, X + X log^{-100} X]`,
`∑_{n ∈ I} e (N / n + M / n ^ j) ≪ X (1 + F) ^ (-c) log^{O(A)} X + X log^{-A} X`,
where `F = |N| / X + |M| / X ^ j` (`norm_sum_eC_inv_pow_le`).

The proof follows the paper. The phase `f t = N / t + M / t ^ j` has
`t ^ r |f⁽ʳ⁾ t| / r! = |N / t + C(r + j - 1, r) M / t ^ j|` (`phase_deriv`). For `r ≤ R` these
quantities are `≍ F` up to `α ^ r³` outside `R` intervals of length `O(X / α)` (`phase_upper`,
`phase_bad_diam`), with `α = log^{8A} X`. The integers near these intervals are removed
(`norm_sum_Icc_le_of_bad`), and on the at most `R + 1` remaining blocks one applies either
the van der Corput bound (`F ≤ X ^ 4`, `norm_sum_eC_le`) or Vinogradov's estimate
(`F ≥ X ^ 4`, hypothesis `VinogradovEstimate`).
-/

namespace Singmaster

open scoped Real
open Filter Finset

/-! ### Removing a few blocks of integers -/

/-- If the integers bad for `i ∈ s` come in blocks `B i` of length at most `D`, and every run of
integers avoiding all the blocks has sum at most `β`, then the sum over `[p, q]` is at most
`|s| (D + 1) + (|s| + 1) β`. -/
theorem norm_sum_Icc_le_of_bad {ι : Type*} (h : ℤ → ℂ) (hh : ∀ n, ‖h n‖ ≤ 1)
    (B : ι → ℤ → Prop) (D : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hD : ∀ i x y, B i x → B i y → y ≤ x + D) :
    ∀ (n : ℕ) (s : Finset ι) (p q : ℤ), s.card = n →
      (∀ p' q', p ≤ p' → q' ≤ q → (∀ m ∈ Icc p' q', ∀ i ∈ s, ¬ B i m) →
        ‖∑ m ∈ Icc p' q', h m‖ ≤ β) →
      ‖∑ m ∈ Icc p q, h m‖ ≤ n * (D + 1) + (n + 1) * β := by
  classical
  intro n
  induction n with
  | zero =>
    intro s p q hs hgood
    have hs0 : s = ∅ := Finset.card_eq_zero.1 hs
    subst hs0
    simpa using hgood p q le_rfl le_rfl (by simp)
  | succ n ih =>
    intro s p q hs hgood
    by_cases hbad : ∃ m ∈ Icc p q, ∃ i ∈ s, B i m
    · set T := (Icc p q).filter (fun m => ∃ i ∈ s, B i m) with hT
      have hTne : T.Nonempty := by
        obtain ⟨m, hm, hmi⟩ := hbad
        exact ⟨m, Finset.mem_filter.2 ⟨hm, hmi⟩⟩
      set n0 := T.min' hTne with hn0
      have hn0T : n0 ∈ T := Finset.min'_mem T hTne
      obtain ⟨hn0I, i0, hi0s, hBi0⟩ := Finset.mem_filter.1 hn0T
      have hn0I' := Finset.mem_Icc.1 hn0I
      have hmin : ∀ m ∈ Icc p q, m < n0 → ∀ i ∈ s, ¬ B i m := by
        intro m hm hlt i hi hB
        have : m ∈ T := Finset.mem_filter.2 ⟨hm, i, hi, hB⟩
        exact absurd (Finset.min'_le T m this) (not_le.2 hlt)
      -- split the sum into three pieces
      have hsplit : ∑ m ∈ Icc p q, h m =
          ∑ m ∈ Icc p (n0 - 1), h m +
            ∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m +
              ∑ m ∈ Icc (n0 + D + 1) q, h m := by
        have e1 : (Icc p q).filter (fun m => m < n0) = Icc p (n0 - 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have e2 : (Icc p q).filter (fun m => ¬ m < n0) =
            (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D) ∪ Icc (n0 + D + 1) q := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
        have e3 : Disjoint ((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D))
            (Icc (n0 + D + 1) q) := by
          rw [Finset.disjoint_left]
          intro m hm hm'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm hm'
          omega
        rw [← Finset.sum_filter_add_sum_filter_not (Icc p q) (fun m => m < n0), e1, e2,
          Finset.sum_union e3]
        ring
      have hA : ‖∑ m ∈ Icc p (n0 - 1), h m‖ ≤ β :=
        hgood p (n0 - 1) le_rfl (by omega) (fun m hm i hi => hmin m
          (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hm).1, by have := (Finset.mem_Icc.1 hm).2; omega⟩)
          (by have := (Finset.mem_Icc.1 hm).2; omega) i hi)
      have hBm : ‖∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m‖ ≤ D + 1 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 (fun m _ => hh m)).trans ?_
        have hsub : (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D) ⊆ Icc n0 (n0 + D) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact hm.2
        have := Finset.card_le_card hsub
        rw [Int.card_Icc] at this
        have h2 : ((n0 + D + 1 - n0).toNat : ℝ) = D + 1 := by
          have : (n0 + D + 1 - n0).toNat = D + 1 := by omega
          rw [this]; push_cast; ring
        calc ((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D)).card • (1 : ℝ)
            = (((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D)).card : ℝ) := by simp
          _ ≤ ((n0 + D + 1 - n0).toNat : ℝ) := by exact_mod_cast this
          _ = D + 1 := h2
      have hC : ‖∑ m ∈ Icc (n0 + D + 1) q, h m‖ ≤ n * (D + 1) + (n + 1) * β := by
        refine ih (s.erase i0) (n0 + D + 1) q (by rw [Finset.card_erase_of_mem hi0s, hs]; rfl) ?_
        intro p' q' hp' hq' hfree
        refine hgood p' q' (by omega) hq' ?_
        intro m hm i hi
        by_cases hii : i = i0
        · subst hii
          intro hB
          have := hD i n0 m hBi0 hB
          have := (Finset.mem_Icc.1 hm).1
          omega
        · exact hfree m hm i (Finset.mem_erase.2 ⟨hii, hi⟩)
      rw [hsplit]
      calc _ ≤ ‖∑ m ∈ Icc p (n0 - 1), h m‖ +
              ‖∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m‖ +
                ‖∑ m ∈ Icc (n0 + D + 1) q, h m‖ := norm_add₃_le
        _ ≤ β + (D + 1) + (n * (D + 1) + (n + 1) * β) := by gcongr
        _ = _ := by push_cast; ring
    · push Not at hbad
      have := hgood p q le_rfl le_rfl (fun m hm i hi => hbad m hm i hi)
      refine this.trans ?_
      have : (0 : ℝ) ≤ (n + 1 : ℕ) * (D + 1) := by positivity
      push_cast at this ⊢
      nlinarith

/-! ### The phase and its derivatives -/

/-- The phase `t ↦ N / t + M / t ^ j`. -/
noncomputable def phase (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ := N / t + M / t ^ j

theorem phase_eq_zpow (N M : ℝ) (j : ℕ) :
    phase N M j = fun t : ℝ => N * t ^ (-(1 : ℕ) : ℤ) + M * t ^ (-(j : ℤ)) := by
  funext t
  simp [phase, zpow_neg, div_eq_mul_inv]

theorem iteratedDeriv_zpow_neg (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ => x ^ (-(k : ℤ))) t =
      (-1) ^ r * (r.factorial * ((k - 1 + r).choose r : ℝ)) * t ^ (-(k : ℤ) - r) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  have hprod : ∏ i ∈ Finset.range r, (((-(k : ℤ) : ℤ) : ℝ) - i) =
      (-1) ^ r * ((k.ascFactorial r : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    have h1 : ∏ i ∈ Finset.range r, (-(k : ℝ) - i) =
        ∏ i ∈ Finset.range r, ((-1) * ((k : ℝ) + i)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [h1, Finset.prod_mul_distrib]
    simp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem analyticAt_zpow_neg (k : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun x : ℝ => x ^ (-(k : ℤ))) t :=
  analyticAt_id.zpow ht.ne'

theorem phase_analyticAt (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (phase N M j) t := by
  rw [phase_eq_zpow]
  exact (analyticAt_const.mul (analyticAt_zpow_neg 1 ht)).add
    (analyticAt_const.mul (analyticAt_zpow_neg j ht))

theorem phase_contDiffOn (N M : ℝ) (j : ℕ) {u v : ℝ} (hu : 0 < u) :
    ContDiffOn ℝ ⊤ (phase N M j) (Set.Ioo u v) := by
  have : AnalyticOnNhd ℝ (phase N M j) (Set.Ioo u v) := fun t ht =>
    phase_analyticAt N M j (hu.trans ht.1)
  exact this.contDiffOn isOpen_Ioo.uniqueDiffOn

theorem phase_deriv (N M : ℝ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial =
      |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j| := by
  have hcd1 : ContDiffAt ℝ r (fun x : ℝ => N * x ^ (-(1 : ℕ) : ℤ)) t :=
    (analyticAt_const.mul (analyticAt_zpow_neg 1 ht)).contDiffAt
  have hcd2 : ContDiffAt ℝ r (fun x : ℝ => M * x ^ (-(j : ℤ))) t :=
    (analyticAt_const.mul (analyticAt_zpow_neg j ht)).contDiffAt
  rw [phase_eq_zpow, iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_zpow_neg 1 le_rfl,
    iteratedDeriv_zpow_neg j hj]
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have e1 : t ^ (-((1 : ℕ) : ℤ) - r) = ((t ^ r)⁻¹) * t⁻¹ := by
    rw [show -((1 : ℕ) : ℤ) - r = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_succ]
    field_simp
  have e2 : t ^ (-(j : ℤ) - r) = ((t ^ r)⁻¹) * (t ^ j)⁻¹ := by
    rw [show -(j : ℤ) - r = -((r + j : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_add]
    field_simp
  have hc : (j - 1 + r) = r + j - 1 := by omega
  rw [e1, e2, hc]
  have hinner : N * ((-1) ^ r * (r.factorial * (((1 - 1 + r).choose r : ℕ) : ℝ)) *
        ((t ^ r)⁻¹ * t⁻¹)) +
      M * ((-1) ^ r * (r.factorial * (((r + j - 1).choose r : ℕ) : ℝ)) *
        ((t ^ r)⁻¹ * (t ^ j)⁻¹)) =
      ((-1) ^ r * r.factorial * (t ^ r)⁻¹) *
        (N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j) := by
    simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, Nat.cast_one]
    field_simp
  rw [hinner, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hr, abs_inv, abs_pow, abs_of_pos ht]
  have htr : (0 : ℝ) < t ^ r := pow_pos ht r
  field_simp

/-! ### Pointwise bounds for `t ^ r |f⁽ʳ⁾ t| / r!` -/

theorem pow_succ_sub_pow_succ_ge (p : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (p + 1) * x ^ p * (y - x) ≤ y ^ (p + 1) - x ^ (p + 1) := by
  have hs : -2 ≤ (y - x) / x := by
    have : 0 ≤ (y - x) / x := div_nonneg (by linarith) hx.le
    linarith
  have h := one_add_mul_le_pow hs (p + 1)
  have hy : y = x * (1 + (y - x) / x) := by field_simp; ring
  have h2 : y ^ (p + 1) = x ^ (p + 1) * (1 + (y - x) / x) ^ (p + 1) := by
    conv_lhs => rw [hy]
    rw [mul_pow]
  have hx1 : 0 < x ^ (p + 1) := pow_pos hx _
  have h3 : x ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * ((y - x) / x)) ≤ y ^ (p + 1) := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h hx1.le
  have h4 : x ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * ((y - x) / x)) =
      x ^ (p + 1) + (p + 1) * x ^ p * (y - x) := by
    push_cast; field_simp; ring
  linarith

theorem inv_pow_sub_inv_pow_ge (p : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ^ (p + 2) ≤ 1 / x ^ (p + 1) - 1 / y ^ (p + 1) := by
  have hy : 0 < y := hx.trans_le hxy
  have h1 := pow_succ_sub_pow_succ_ge p hx hxy
  have hxp : 0 < x ^ p := pow_pos hx p
  have hyp : 0 < y ^ (p + 1) := pow_pos hy _
  have e : 1 / x ^ (p + 1) - 1 / y ^ (p + 1) =
      (y ^ (p + 1) - x ^ (p + 1)) / (x ^ (p + 1) * y ^ (p + 1)) := by
    field_simp
  rw [e, div_le_div_iff₀ (pow_pos hy _) (by positivity)]
  have hyx : 0 ≤ y - x := by linarith
  have h2 : x ^ p * (y - x) ≤ (p + 1) * x ^ p * (y - x) := by
    have : (1 : ℝ) ≤ p + 1 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith [mul_nonneg hxp.le hyx]
  calc (y - x) * (x ^ (p + 1) * y ^ (p + 1)) = (x ^ p * (y - x)) * (x * y ^ (p + 1)) := by ring
    _ ≤ (x ^ p * (y - x)) * (y * y ^ (p + 1)) := by
        gcongr
    _ = (x ^ p * (y - x)) * y ^ (p + 2) := by ring
    _ ≤ ((p + 1) * x ^ p * (y - x)) * y ^ (p + 2) := by gcongr
    _ ≤ (y ^ (p + 1) - x ^ (p + 1)) * y ^ (p + 2) := by gcongr

/-- Upper bound: `|N / t + c M / t ^ j| ≤ c F`. -/
theorem phase_upper {N M c X t : ℝ} {j : ℕ} (hc : 1 ≤ c) (hX : 0 < X) (hXt : X ≤ t) :
    |N / t + c * M / t ^ j| ≤ c * (|N| / X + |M| / X ^ j) := by
  have ht : 0 < t := hX.trans_le hXt
  have h1 : |N / t| ≤ |N| / X := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hX hXt
  have hpow : X ^ j ≤ t ^ j := pow_le_pow_left₀ hX.le hXt j
  have h2 : |c * M / t ^ j| ≤ c * (|M| / X ^ j) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c), abs_of_pos (pow_pos ht j),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX j)
      hpow) (by linarith)
  have h3 : |N| / X ≤ c * (|N| / X) :=
    le_mul_of_one_le_left (div_nonneg (abs_nonneg _) hX.le) hc
  calc |N / t + c * M / t ^ j| ≤ |N / t| + |c * M / t ^ j| := abs_add_le _ _
    _ ≤ c * (|N| / X) + c * (|M| / X ^ j) := by linarith
    _ = _ := by ring

/-- Lower bound when the `M`-term is at most a quarter of the `N`-term. -/
theorem phase_lower_caseA {N m X t F : ℝ} {j : ℕ} (hX : 0 < X) (hXt : X ≤ t) (ht2 : t ≤ 2 * X)
    (hA : 4 * (|m| / X ^ j) ≤ |N| / X) (hF : F ≤ |N| / X + |m| / X ^ j) :
    F / 5 ≤ |N / t + m / t ^ j| := by
  have ht : 0 < t := hX.trans_le hXt
  have hpow : X ^ j ≤ t ^ j := pow_le_pow_left₀ hX.le hXt j
  have h1 : |N| / (2 * X) ≤ |N / t| := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht ht2
  have h2 : |m / t ^ j| ≤ |m| / X ^ j := by
    rw [abs_div, abs_of_pos (pow_pos ht j)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX j) hpow
  have h3 : |N / t| - |m / t ^ j| ≤ |N / t + m / t ^ j| := by
    have := abs_sub_abs_le_abs_sub (N / t) (-(m / t ^ j))
    rw [abs_neg, sub_neg_eq_add] at this
    exact this
  have e : |N| / (2 * X) = (|N| / X) / 2 := by field_simp
  linarith

/-- Two points where `|N / t + m / t ^ j|` is small (compared with `F / α`) are close. -/
theorem phase_diam_caseB {N m X F γ α : ℝ} {j : ℕ} (hj : 2 ≤ j) (hX : 0 < X) (hα : 0 < α)
    (hγ : γ ≤ F / α) (hB : |N| / X < 4 * (|m| / X ^ j)) (hF : F ≤ |N| / X + |m| / X ^ j)
    {t₁ t₂ : ℝ} (h1 : X ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * X) (htj : t₂ ^ j ≤ 2 * X ^ j)
    (hu₁ : |N / t₁ + m / t₁ ^ j| < γ) (hu₂ : |N / t₂ + m / t₂ ^ j| < γ) :
    t₂ - t₁ ≤ 40 * X / α := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 2 := ⟨j - 2, by omega⟩
  have ht₁ : 0 < t₁ := hX.trans_le h1
  have ht₂ : 0 < t₂ := ht₁.trans_le h12
  have hγ0 : 0 < γ := lt_of_le_of_lt (abs_nonneg _) hu₁
  have hFα : 0 < F / α := lt_of_lt_of_le hγ0 hγ
  have hF0 : 0 < F := by
    by_contra h
    exact absurd hFα (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hα.le))
  have hP : F < 5 * (|m| / X ^ (p + 2)) := by linarith
  have hXq : 0 < X ^ (p + 2) := pow_pos hX _
  have key : ∀ t : ℝ, 0 < t → N + m / t ^ (p + 1) = t * (N / t + m / t ^ (p + 2)) := by
    intro t ht
    field_simp
    ring
  have hb₁ : |N + m / t₁ ^ (p + 1)| < 2 * X * γ := by
    rw [key t₁ ht₁, abs_mul, abs_of_pos ht₁]
    calc t₁ * |N / t₁ + m / t₁ ^ (p + 2)| < t₁ * γ := mul_lt_mul_of_pos_left hu₁ ht₁
      _ ≤ 2 * X * γ := mul_le_mul_of_nonneg_right (by linarith) hγ0.le
  have hb₂ : |N + m / t₂ ^ (p + 1)| < 2 * X * γ := by
    rw [key t₂ ht₂, abs_mul, abs_of_pos ht₂]
    calc t₂ * |N / t₂ + m / t₂ ^ (p + 2)| < t₂ * γ := mul_lt_mul_of_pos_left hu₂ ht₂
      _ ≤ 2 * X * γ := mul_le_mul_of_nonneg_right h2 hγ0.le
  have hinv := inv_pow_sub_inv_pow_ge p (hX.trans_le h1) h12
  have hd0 : 0 ≤ t₂ - t₁ := by linarith
  have hnn : 0 ≤ 1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1) :=
    le_trans (div_nonneg hd0 (pow_pos ht₂ _).le) hinv
  have hdiff : |m| * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1)) < 4 * X * γ := by
    have e : m * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1)) =
        (N + m / t₁ ^ (p + 1)) - (N + m / t₂ ^ (p + 1)) := by ring
    have : |m * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1))| < 4 * X * γ := by
      rw [e]
      calc _ ≤ |N + m / t₁ ^ (p + 1)| + |N + m / t₂ ^ (p + 1)| := abs_sub _ _
        _ < 2 * X * γ + 2 * X * γ := add_lt_add hb₁ hb₂
        _ = 4 * X * γ := by ring
    rwa [abs_mul, abs_of_nonneg hnn] at this
  have hlow : (t₂ - t₁) / (2 * X ^ (p + 2)) ≤ (t₂ - t₁) / t₂ ^ (p + 2) := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos ht₂ _)]
    exact mul_le_mul_of_nonneg_left htj hd0
  have hm1 : |m| * ((t₂ - t₁) / (2 * X ^ (p + 2))) < 4 * X * γ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hlow.trans hinv) (abs_nonneg m)) hdiff
  have hm2 : |m| * ((t₂ - t₁) / (2 * X ^ (p + 2))) = (|m| / X ^ (p + 2)) * (t₂ - t₁) / 2 := by
    field_simp
  have hm3 : F * (t₂ - t₁) / 10 ≤ (|m| / X ^ (p + 2)) * (t₂ - t₁) / 2 := by
    have := mul_le_mul_of_nonneg_right hP.le hd0
    nlinarith
  have hm4 : F * (t₂ - t₁) / 10 < 4 * X * (F / α) := by
    calc _ < 4 * X * γ := by linarith
      _ ≤ 4 * X * (F / α) := mul_le_mul_of_nonneg_left hγ (by linarith)
  rw [le_div_iff₀ hα]
  have hm5 : F * (t₂ - t₁) / 10 * α < 4 * X * F := by
    have e : 4 * X * (F / α) = 4 * X * F / α := by ring
    rw [e, lt_div_iff₀ hα] at hm4
    exact hm4
  by_contra hcon
  have : F * (40 * X) < F * ((t₂ - t₁) * α) := mul_lt_mul_of_pos_left (not_le.1 hcon) hF0
  nlinarith

/-- The set of `t` where `|N / t + c M / t ^ j|` is below `α ^ (-e) F` has diameter `≤ 40 X / α`. -/
theorem phase_bad_diam {N M c X α : ℝ} {j e : ℕ} (hj : 2 ≤ j) (he : 1 ≤ e) (hc : 1 ≤ c)
    (hX : 0 < X) (hα : 5 ≤ α) {t₁ t₂ : ℝ} (h1 : X ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * X)
    (htj : t₂ ^ j ≤ 2 * X ^ j)
    (hu₁ : |N / t₁ + c * M / t₁ ^ j| < (α ^ e)⁻¹ * (|N| / X + |M| / X ^ j))
    (hu₂ : |N / t₂ + c * M / t₂ ^ j| < (α ^ e)⁻¹ * (|N| / X + |M| / X ^ j)) :
    t₂ - t₁ ≤ 40 * X / α := by
  set F := |N| / X + |M| / X ^ j with hFdef
  have hα0 : 0 < α := by linarith
  have hF0 : 0 ≤ F := by positivity
  have hαe : α ≤ α ^ e := by
    calc α = α ^ 1 := (pow_one α).symm
      _ ≤ α ^ e := pow_le_pow_right₀ (by linarith) he
  have hγ : (α ^ e)⁻¹ * F ≤ F / α := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hF0 hα0 hαe
  have hMm : |M| ≤ |c * M| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have hFm : F ≤ |N| / X + |c * M| / X ^ j := by
    have : |M| / X ^ j ≤ |c * M| / X ^ j := by gcongr
    linarith
  by_cases hA : 4 * (|c * M| / X ^ j) ≤ |N| / X
  · exfalso
    have hl := phase_lower_caseA (t := t₁) hX h1 (by linarith) hA hFm
    have : (α ^ e)⁻¹ * F ≤ F / 5 := by
      refine hγ.trans ?_
      exact div_le_div_of_nonneg_left hF0 (by norm_num) hα
    have h' : F / 5 ≤ |N / t₁ + c * M / t₁ ^ j| := hl
    linarith
  · push Not at hA
    exact phase_diam_caseB hj hX hα0 hγ hA hFm h1 h12 h2 htj hu₁ hu₂

/-! ### Assembling the pieces -/

theorem choose_cast_ge_one {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : (1 : ℝ) ≤ ((r + j - 1).choose r : ℝ) :=
  Nat.one_le_cast.2 (Nat.choose_pos (by omega))

/-- Removing the integers within `1` of the exceptional intervals leaves at most `R + 1` runs. -/
theorem sum_phase_le_of_pieces {N M X a b α β : ℝ} {j R : ℕ} (hj : 2 ≤ j) (hX : 0 < X)
    (hα : 5 ≤ α) (hβ : 0 ≤ β) (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hpiece : ∀ p' q' : ℤ, a ≤ p' → (q' : ℝ) ≤ b → p' ≤ q' →
      (∀ t ∈ Set.Icc (p' : ℝ) q', ∀ r ∈ Finset.Icc 1 R,
        (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
          |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j|) →
      ‖∑ n ∈ Finset.Icc p' q', eC (phase N M j n)‖ ≤ β) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      R * (⌈40 * X / α + 2⌉₊ + 1) + (R + 1) * β := by
  classical
  set B : ℕ → ℤ → Prop := fun r m => r ∈ Finset.Icc 1 R ∧ ∃ t ∈ Set.Icc a b, |t - m| < 1 ∧
    |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j| <
      (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) with hB
  have hD : ∀ (r : ℕ) (x y : ℤ), B r x → B r y →
      y ≤ x + (⌈40 * X / α + 2⌉₊ : ℕ) := by
    rintro r x y ⟨hr, t₁, ht₁, hx1, hu₁⟩ ⟨-, t₂, ht₂, hy1, hu₂⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have he : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hc := choose_cast_ge_one (by omega : 1 ≤ j) r
    have hα0 : 0 < α := by linarith
    have hd : |t₂ - t₁| ≤ 40 * X / α := by
      rcases le_total t₁ t₂ with h | h
      · rw [abs_of_nonneg (by linarith)]
        obtain ⟨a1, -, -⟩ := htX t₁ ht₁
        obtain ⟨-, b2, c2⟩ := htX t₂ ht₂
        exact phase_bad_diam hj he hc hX hα a1 h b2 c2 hu₁ hu₂
      · rw [abs_of_nonpos (by linarith)]
        obtain ⟨a1, -, -⟩ := htX t₂ ht₂
        obtain ⟨-, b2, c2⟩ := htX t₁ ht₁
        have := phase_bad_diam hj he hc hX hα a1 h b2 c2 hu₂ hu₁
        linarith
    have hceil : 40 * X / α + 2 ≤ ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h1 := abs_lt.1 hx1
    have h2 := abs_lt.1 hy1
    have h3 := abs_le.1 hd
    have : ((y : ℝ)) < x + ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 := by linarith
    have : y < x + (⌈40 * X / α + 2⌉₊ : ℕ) + 1 := by exact_mod_cast this
    omega
  have hgood : ∀ p' q' : ℤ, ⌈a⌉ ≤ p' → q' ≤ ⌊b⌋ →
      (∀ m ∈ Finset.Icc p' q', ∀ r ∈ Finset.Icc 1 R, ¬ B r m) →
      ‖∑ m ∈ Finset.Icc p' q', eC (phase N M j m)‖ ≤ β := by
    intro p' q' hp hq hfree
    by_cases hpq : p' ≤ q'
    · refine hpiece p' q' ((Int.le_ceil a).trans (by exact_mod_cast hp))
        ((by exact_mod_cast hq : (q' : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)) hpq ?_
      intro t ht r hr
      by_contra hlt
      push Not at hlt
      have hm : ⌊t⌋ ∈ Finset.Icc p' q' := by
        refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ht.1, ?_⟩
        exact (Int.floor_mono ht.2).trans_eq (Int.floor_intCast q')
      refine hfree ⌊t⌋ hm r hr ⟨hr, t, ?_, ?_, hlt⟩
      · refine ⟨ht.1.trans' ?_, ht.2.trans ?_⟩
        · exact (Int.le_ceil a).trans (by exact_mod_cast hp)
        · exact (by exact_mod_cast hq : (q' : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)
      · rw [abs_lt]
        constructor
        · linarith [Int.floor_le t]
        · linarith [Int.lt_floor_add_one t]
    · push Not at hpq
      rw [Finset.Icc_eq_empty_of_lt hpq]
      simpa using hβ
  have key := norm_sum_Icc_le_of_bad (fun n : ℤ => eC (phase N M j n)) (fun n => (norm_eC _).le)
    (fun (r : ℕ) (m : ℤ) => B r m) ⌈40 * X / α + 2⌉₊ β hβ hD
    R (Finset.Icc 1 R) ⌈a⌉ ⌊b⌋ (by simp) hgood
  exact key

theorem choose_cast_le {j r : ℕ} {L α : ℝ} (hL : 1 ≤ L) (hαL : L ≤ α)
    (hrj : ((r + j - 1 : ℕ) : ℝ) ≤ L) :
    ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
  have h1 : ((r + j - 1).choose r : ℝ) ≤ ((r + j - 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow (r + j - 1) r
  have h2 : ((r + j - 1 : ℕ) : ℝ) ^ r ≤ α ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hrj.trans hαL) r
  have h3 : α ^ r ≤ α ^ (r ^ 3) :=
    pow_le_pow_right₀ (hL.trans hαL) (Nat.le_self_pow (by norm_num) r)
  exact h1.trans (h2.trans h3)

theorem rpow_cube_eq {α : ℝ} (hα : 0 ≤ α) (r : ℕ) :
    α ^ ((r : ℝ) ^ 3) = α ^ (r ^ 3) ∧ α ^ (-((r : ℝ) ^ 3)) = (α ^ (r ^ 3))⁻¹ := by
  have h : ((r : ℝ) ^ 3) = ((r ^ 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_neg hα, Real.rpow_natCast]
  exact ⟨rfl, rfl⟩

theorem phase_cond_nat {N M X α t : ℝ} {j r : ℕ} (hj : 2 ≤ j) (hX : 0 < X)
    (hXt : X ≤ t) (hcr : ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3))
    (hlow : (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
      |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j|) :
    (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
        t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial ∧
      t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial ≤
        α ^ (r ^ 3) * (|N| / X + |M| / X ^ j) := by
  rw [phase_deriv N M (by omega : 1 ≤ j) r (hX.trans_le hXt)]
  refine ⟨hlow, ?_⟩
  refine (phase_upper (choose_cast_ge_one (by omega : 1 ≤ j) r) hX hXt).trans ?_
  exact mul_le_mul_of_nonneg_right hcr (by positivity)

/-- If `b ≤ X + X / Lp` and `j / Lp ≤ 1 / 2`, then `t ^ j ≤ 2 X ^ j` on `[X, b]`. -/
theorem htX_of {X a b Lp : ℝ} {j : ℕ} (hX : 2 ≤ X) (hLp : 1 ≤ Lp) (haX : X ≤ a)
    (hb : b ≤ X + X / Lp) (hjη : (j : ℝ) / Lp ≤ 1 / 2) :
    ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j := by
  intro t ht
  have hX0 : 0 < X := by linarith
  have hη : X / Lp ≤ X := div_le_self hX0.le hLp
  have hη' : 1 / Lp ≤ 1 := by rw [div_le_one (by linarith)]; exact hLp
  refine ⟨haX.trans ht.1, by linarith [ht.2], ?_⟩
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h1 : t ≤ X * (1 + 1 / Lp) := by
    have : X * (1 + 1 / Lp) = X + X / Lp := by ring
    linarith [ht.2]
  have h2 : 1 + 1 / Lp ≤ Real.exp (1 / Lp) := by linarith [Real.add_one_le_exp (1 / Lp)]
  have h3 : t ^ j ≤ (X * Real.exp (1 / Lp)) ^ j :=
    pow_le_pow_left₀ ht0 (h1.trans (mul_le_mul_of_nonneg_left h2 hX0.le)) j
  have h4 : (X * Real.exp (1 / Lp)) ^ j = X ^ j * Real.exp (j / Lp) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have h5 : Real.exp (j / Lp) ≤ 2 := by
    have h6 : Real.exp (j / Lp) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hjη
    have h7 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h8 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc t ^ j ≤ X ^ j * Real.exp (j / Lp) := h4 ▸ h3
    _ ≤ X ^ j * 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 * X ^ j := by ring

/-- The case `1 ≤ F ≤ X ^ 4`: runs of integers are bounded by the van der Corput estimate. -/
theorem sum_phase_le_vdc {c₀ C₀ : ℝ} (hC₀ : 0 < C₀)
    (hvdc : ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C₀ * α ^ C₀ * X * F ^ (-c₀))
    {N M X a b α : ℝ} {j : ℕ} (hj : 2 ≤ j) (hX : 2 ≤ X) (hα : 5 ≤ α) (haX : X ≤ a) (hab : a ≤ b)
    (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hF1 : 1 ≤ |N| / X + |M| / X ^ j) (hF4 : |N| / X + |M| / X ^ j ≤ X ^ 4)
    (hcr : ∀ r ∈ Finset.Icc 1 5, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3)) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      (5 : ℕ) * (⌈40 * X / α + 2⌉₊ + 1) +
        ((5 : ℕ) + 1) * (C₀ * (α ^ 125) ^ C₀ * X * (|N| / X + |M| / X ^ j) ^ (-c₀)) := by
  set F := |N| / X + |M| / X ^ j with hF
  have hX0 : 0 < X := by linarith
  have hα1 : 1 ≤ α := by linarith
  refine sum_phase_le_of_pieces hj hX0 hα ?_ htX ?_
  · have : 0 < F := by linarith
    positivity
  intro p' q' hp hq hpq hlow
  have hXp : X ≤ p' := haX.trans hp
  have hq2 : (q' : ℝ) ≤ 2 * X := hq.trans (htX b ⟨hab, le_rfl⟩).2.1
  have hu : (0 : ℝ) < p' - 1 := by linarith
  have hcd : ContDiffOn ℝ 5 (phase N M j) (Set.Ioo ((p' : ℝ) - 1) (q' + 1)) :=
    (phase_contDiffOn N M j hu).of_le le_top
  have hpq' : (p' : ℝ) ≤ q' := by exact_mod_cast hpq
  have := hvdc X (α ^ 125) F p' q' (phase N M j) hX (one_le_pow₀ hα1) hF1 hF4 hXp hpq' hq2 hcd ?_
  · simpa using this
  intro r hr t ht
  have hr' := Finset.mem_Icc.1 hr
  obtain ⟨h1, h2⟩ := phase_cond_nat hj hX0 (hXp.trans ht.1) (hcr r hr)
    (hlow t ht r hr)
  have hr3 : r ^ 3 ≤ 125 := by
    calc r ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left hr'.2 3
      _ = 125 := by norm_num
  have hle : α ^ (r ^ 3) ≤ α ^ 125 := pow_le_pow_right₀ hα1 hr3
  have hpos : 0 < α ^ (r ^ 3) := by positivity
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (by linarith)) h1,
    h2.trans (mul_le_mul_of_nonneg_right hle (by linarith))⟩

/-- The case `F ≥ X ^ 4`: runs of integers are bounded by Vinogradov's estimate. -/
theorem sum_phase_le_hV {c δ C : ℝ} (hC : 0 < C)
    (hVin : ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
          α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
            t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
      Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
        C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2))
    {N M X a b α : ℝ} {j R : ℕ} (hj : 2 ≤ j) (hX : 2 ≤ X) (hα : 5 ≤ α) (haX : X ≤ a) (hab : a ≤ b)
    (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hF : X ^ 4 ≤ |N| / X + |M| / X ^ j)
    (hR : R = 10 * ⌈Real.log (|N| / X + |M| / X ^ j) / Real.log X⌉₊ + 1)
    (hcr : ∀ r ∈ Finset.Icc 1 R, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3))
    (hδ : Real.log α * Real.log (|N| / X + |M| / X ^ j) ^ 2 / Real.log X ^ 3 < δ) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      R * (⌈40 * X / α + 2⌉₊ + 1) + (R + 1) *
        (C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log (|N| / X + |M| / X ^ j) ^ 2)) := by
  set F := |N| / X + |M| / X ^ j with hFdef
  have hX0 : 0 < X := by linarith
  have hα1 : 1 ≤ α := by linarith
  refine sum_phase_le_of_pieces hj hX0 hα (by positivity) htX ?_
  intro p' q' hp hq hpq hlow
  have hXp : X ≤ p' := haX.trans hp
  have hq2 : (q' : ℝ) ≤ 2 * X := hq.trans (htX b ⟨hab, le_rfl⟩).2.1
  have hu : (0 : ℝ) < p' - 1 := by linarith
  have hcd : ContDiffOn ℝ ⊤ (phase N M j) (Set.Ioo ((p' : ℝ) - 1) (q' + 1)) :=
    phase_contDiffOn N M j hu
  have hpq' : (p' : ℝ) ≤ q' := by exact_mod_cast hpq
  have hX1 : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ (by linarith)
  have hlogF : 0 ≤ Real.log F := Real.log_nonneg (hX1.trans hF)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ Real.log F / Real.log X := div_nonneg hlogF hlogX
  have := hVin X F α p' q' (phase N M j) hX hF hα1 hXp hpq' hq2 hcd ?_ hδ
  · simpa [eC] using this
  intro r hr1 hr t ht
  have hrR : r ∈ Finset.Icc 1 R := by
    refine Finset.mem_Icc.2 ⟨hr1, ?_⟩
    have h1 : ((⌈Real.log F / Real.log X⌉₊ : ℕ) : ℝ) = ((⌈Real.log F / Real.log X⌉ : ℤ) : ℝ) :=
      natCast_ceil_eq_intCast_ceil hx0
    have h2 : (r : ℝ) ≤ R := by
      rw [hR]
      push_cast
      linarith
    exact_mod_cast h2
  obtain ⟨h1, h2⟩ := phase_cond_nat hj hX0 (hXp.trans ht.1) (hcr r hrR) (hlow t ht r hrR)
  obtain ⟨e1, e2⟩ := rpow_cube_eq (by linarith : 0 ≤ α) r
  rw [e1, e2]
  exact ⟨h1, h2⟩

/-! ### The final estimate -/

/-- Trivial bound: the sum has at most `b - a + 1` terms of norm `1`. -/
theorem norm_sum_eC_le_length (g : ℤ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (g n)‖ ≤ b - a + 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have h2 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  rcases le_or_gt (⌈a⌉) (⌊b⌋ + 1) with h | h
  · have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h3 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast this
    rw [h3]
    push_cast
    linarith
  · have : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := by omega
    rw [this]
    simp only [Nat.cast_zero]
    linarith

theorem rpow_neg_le_two_mul {F c : ℝ} (hF : 1 ≤ F) (hc : 0 < c) (hc1 : c ≤ 1) :
    F ^ (-c) ≤ 2 * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have h1 : (1 + F) ^ c ≤ 2 * F ^ c := by
    calc (1 + F) ^ c ≤ (2 * F) ^ c :=
          Real.rpow_le_rpow (by linarith) (by linarith) hc.le
      _ = 2 ^ c * F ^ c := Real.mul_rpow (by norm_num) hF0.le
      _ ≤ 2 * F ^ c := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hF0.le _)
          calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
            _ = 2 := Real.rpow_one 2
  rw [Real.rpow_neg hF0.le, Real.rpow_neg (by linarith)]
  have hp : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) c
  have hq : 0 < F ^ c := Real.rpow_pos_of_pos hF0 c
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hq hp]
  linarith

/-- Proposition 4.2 for `X` large in terms of `ε, A, K`; the largeness conditions are the
hypotheses `hL2`, `hjL`, `hXL`, `hexp`, `hδL`. -/
theorem main_large {c₀ C₀ cV δ CV : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hCV : 0 < CV)
    (hcV : 0 < cV)
    (hvdc : ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C₀ * α ^ C₀ * X * F ^ (-c₀))
    (hVin : ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
          α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
            t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
      Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
        CV * α * X * Real.exp (-cV * Real.log X ^ 3 / Real.log F ^ 2))
    {ε A K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 1 ≤ A) (hK : 1 ≤ K)
    {X N M a b : ℝ} {j : ℕ} (hX : 2 ≤ X) (hj2 : 2 ≤ j)
    (hjK : (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)))
    (haX : X ≤ a) (hab : a ≤ b) (hbX : b ≤ X + X / Real.log X ^ (100 : ℝ))
    (hL2 : 2 ≤ Real.log X)
    (hjL : 21 * K * Real.log X ^ (1 / 2 : ℝ) + 11 ≤ Real.log X)
    (hXL : 20 * (Real.log X * Real.log X ^ A) ≤ X)
    (hexp : 2 * CV * (Real.log X * (Real.log X ^ A) ^ 9) ≤
      Real.exp (cV / (4 * K ^ 2) * Real.log X ^ (2 * ε)))
    (hδL : 32 * A * K ^ 2 * Real.log (Real.log X) < δ * Real.log X ^ (2 * ε)) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
      (220 + 12 * C₀) * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
        Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A) := by
  set L := Real.log X with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  set P := L ^ A with hP
  have hP1 : L ≤ P := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ A := Real.rpow_le_rpow_of_exponent_le hL1 hA
  have hP2 : 2 ≤ P := hL2.trans hP1
  have hP0 : 0 < P := by linarith
  set α := P ^ 8 with hα
  have hα5 : 5 ≤ α := by
    have : (2 : ℝ) ^ 8 ≤ P ^ 8 := pow_le_pow_left₀ (by norm_num) hP2 8
    norm_num at this
    linarith
  have hPα : P ≤ α := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLα : L ≤ α := hP1.trans hPα
  have hLPα : L * P ≤ α := by
    calc L * P ≤ P * P := by gcongr
      _ = P ^ 2 := (sq P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hα0 : 0 < α := by linarith
  set c := min c₀ 1 with hc
  have hc0 : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hLB : L ^ (1000 * C₀ * A) = P ^ (1000 * C₀) := by
    rw [mul_comm (1000 * C₀) A, Real.rpow_mul hL0.le]
  rw [hLB]
  have hPB : 1 ≤ P ^ (1000 * C₀) := Real.one_le_rpow (by linarith) (by positivity)
  have hjs : (j : ℝ) ≤ K * s := hjK
  have hKs : 0 ≤ K * s := by positivity
  have hjL' : (j : ℝ) ≤ L / 21 := by linarith
  have htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j := by
    have hLp : 1 ≤ L ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    refine htX_of hX hLp haX hbX ?_
    have h1 : L ≤ L ^ (100 : ℝ) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : (j : ℝ) / L ^ (100 : ℝ) ≤ (j : ℝ) / L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg j) hL0 h1
    have h3 : (j : ℝ) / L ≤ 1 / 21 := by
      rw [div_le_iff₀ hL0]; linarith
    linarith
  set F := |N| / X + |M| / X ^ j with hF
  have hF0 : 0 ≤ F := by positivity
  have hXP : 20 * L ≤ X / P := by
    rw [le_div_iff₀ hP0]; linarith
  have hXP' : 20 ≤ X / P := by linarith
  have hD : ∀ x : ℝ, 0 ≤ x → ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 ≤ 40 * X / α + 4 := by
    intro _ _
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 40 * X / α + 2)
    linarith
  have hXα : X / α ≤ X / P := div_le_div_of_nonneg_left hX0.le hP0 hPα
  by_cases hF1 : F < 1
  · -- trivial bound
    have h1 := norm_sum_eC_le_length (fun n : ℤ => N / n + M / (n : ℝ) ^ j) hab
    have h2 : b - a + 1 ≤ 2 * X := by
      have : X / L ^ (100 : ℝ) ≤ X := div_le_self hX0.le (Real.one_le_rpow hL1 (by norm_num))
      linarith
    have h3 : (1 + F) ^ (-c) ≥ 1 / 2 := by
      have h4 : (1 + F) ^ c ≤ 2 := by
        calc (1 + F) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by linarith) (by linarith) hc0.le
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
          _ = 2 := Real.rpow_one 2
      rw [Real.rpow_neg (by linarith)]
      have hp : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) c
      rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num) hp]
      exact h4
    have h5 : X / 2 ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by
      calc X / 2 = X * (1 / 2) * 1 := by ring
        _ ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by gcongr
    have h6 : 0 ≤ X / P := by positivity
    have h7 : 0 ≤ C₀ := hC₀.le
    calc _ ≤ b - a + 1 := h1
      _ ≤ 2 * X := h2
      _ ≤ 4 * (X / 2) := by linarith
      _ ≤ (220 + 12 * C₀) * (X / 2) := by gcongr; linarith
      _ ≤ (220 + 12 * C₀) * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  push Not at hF1
  have hG0 : 0 ≤ X / P := by positivity
  have hE0 : 0 ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by positivity
  have hC0 : 0 ≤ C₀ := hC₀.le
  have hlogα : Real.log α = 8 * A * Real.log L := by
    rw [hα, Real.log_pow, hP, Real.log_rpow hL0]
    push_cast
    ring
  by_cases hF4 : X ^ 4 ≤ F
  swap
  · -- van der Corput
    push Not at hF4
    have hcr : ∀ r ∈ Finset.Icc 1 5, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
      intro r hr
      refine choose_cast_le hL1 hLα ?_
      have hr5 : r ≤ 5 := (Finset.mem_Icc.1 hr).2
      have h1 : ((r + j - 1 : ℕ) : ℝ) ≤ (r : ℝ) + j := by
        have : r + j - 1 ≤ r + j := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (r : ℝ) ≤ 5 := by exact_mod_cast hr5
      linarith
    have key : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        ((5 : ℕ) : ℝ) * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) +
          (((5 : ℕ) : ℝ) + 1) * (C₀ * (α ^ 125) ^ C₀ * X * F ^ (-c₀)) :=
      sum_phase_le_vdc hC₀ hvdc hj2 hX hα5 haX hab htX hF1 hF4.le hcr
    have hα125 : (α ^ 125) ^ C₀ = P ^ (1000 * C₀) := by
      have h1 : P ^ (1000 : ℕ) = P ^ ((1000 : ℕ) : ℝ) := (Real.rpow_natCast P 1000).symm
      rw [hα, ← pow_mul, show 8 * 125 = 1000 by norm_num, h1, ← Real.rpow_mul hP0.le]
      norm_num
    have hFc : F ^ (-c₀) ≤ 2 * (1 + F) ^ (-c) :=
      (Real.rpow_le_rpow_of_exponent_le hF1 (neg_le_neg hcc₀)).trans
        (rpow_neg_le_two_mul hF1 hc0 hc1)
    have h1 : ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 ≤ 40 * (X / P) + 4 := by
      have := hD 0 le_rfl
      have h2 : 40 * X / α ≤ 40 * (X / P) := by
        have := mul_le_mul_of_nonneg_left hXα (by norm_num : (0 : ℝ) ≤ 40)
        calc 40 * X / α = 40 * (X / α) := by ring
          _ ≤ _ := this
      linarith
    have h3 : C₀ * P ^ (1000 * C₀) * X * F ^ (-c₀) ≤
        2 * C₀ * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by
      calc C₀ * P ^ (1000 * C₀) * X * F ^ (-c₀)
          = (C₀ * P ^ (1000 * C₀) * X) * F ^ (-c₀) := by ring
        _ ≤ (C₀ * P ^ (1000 * C₀) * X) * (2 * (1 + F) ^ (-c)) :=
            mul_le_mul_of_nonneg_left hFc (by positivity)
        _ = 2 * C₀ * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by ring
    rw [hα125] at key
    push_cast at key
    refine key.trans ?_
    linarith [mul_nonneg hC0 hG0]
  · -- Vinogradov
    set Q := L ^ (3 / 2 - ε) with hQdef
    set y := L ^ (2 * ε) with hydef
    set lf := Real.log F with hlf
    have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1 (by linarith)
    have hQ0 : 0 < Q := by linarith
    have hy0 : 0 < y := Real.rpow_pos_of_pos hL0 _
    have hyQ : y * Q ^ 2 = L ^ 3 := by
      have h1 : Q ^ 2 = L ^ (3 - 2 * ε) := by
        rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      rw [h1, hydef, ← Real.rpow_add hL0]
      rw [show 2 * ε + (3 - 2 * ε) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hX1 : (1 : ℝ) < X ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX 4
      norm_num at this
      linarith
    have hFpos : 0 < F := by linarith
    have hlf0 : 0 < lf := Real.log_pos (by linarith)
    have hF_le : F ≤ 2 * Real.exp (K * Q) := by
      have h1 : |N| / X ≤ |N| := div_le_self (abs_nonneg _) (by linarith)
      have h2 : |M| / X ^ j ≤ |M| :=
        div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
      linarith
    have hlf_le : lf ≤ 2 * K * Q := by
      have h1 : lf ≤ Real.log (2 * Real.exp (K * Q)) := Real.log_le_log hFpos hF_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h3 : 1 ≤ K * Q := one_le_mul_of_one_le_of_one_le hK hQ1
      linarith
    have hQs : Q ≤ L * s := by
      have h1 : Q = L ^ (1 / 2 - ε) * L := by
        rw [hQdef, show (3 / 2 - ε) = (1 / 2 - ε) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
      rw [h1, mul_comm]
      gcongr
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    set R := 10 * ⌈lf / L⌉₊ + 1 with hRdef
    have hRle : (R : ℝ) ≤ 20 * K * s + 11 := by
      have h1 : (⌈lf / L⌉₊ : ℝ) < lf / L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : lf / L ≤ 2 * K * s := by
        rw [div_le_iff₀ hL0]
        calc lf ≤ 2 * K * Q := hlf_le
          _ ≤ 2 * K * (L * s) := mul_le_mul_of_nonneg_left hQs (by positivity)
          _ = 2 * K * s * L := by ring
      rw [hRdef]
      push_cast
      linarith
    have hRL : (R : ℝ) + j ≤ L := by linarith
    have hcr : ∀ r ∈ Finset.Icc 1 R, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
      intro r hr
      refine choose_cast_le hL1 hLα ?_
      have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
      have h1 : ((r + j - 1 : ℕ) : ℝ) ≤ (r : ℝ) + j := by
        have : r + j - 1 ≤ r + j := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (r : ℝ) ≤ R := by exact_mod_cast hrR
      linarith
    have hlfsq : y * lf ^ 2 ≤ L ^ 3 * (4 * K ^ 2) := by
      have h1 : lf ^ 2 ≤ (2 * K * Q) ^ 2 := pow_le_pow_left₀ hlf0.le hlf_le 2
      calc y * lf ^ 2 ≤ y * (2 * K * Q) ^ 2 := mul_le_mul_of_nonneg_left h1 hy0.le
        _ = (y * Q ^ 2) * (4 * K ^ 2) := by ring
        _ = L ^ 3 * (4 * K ^ 2) := by rw [hyQ]
    have hδ' : Real.log α * lf ^ 2 / L ^ 3 < δ := by
      have hL3 : 0 < L ^ 3 := by positivity
      have h1 : lf ^ 2 / L ^ 3 ≤ 4 * K ^ 2 / y := by
        rw [div_le_div_iff₀ hL3 hy0]
        linarith [hlfsq]
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h2 : Real.log α * lf ^ 2 / L ^ 3 ≤ Real.log α * (4 * K ^ 2 / y) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by rw [hlogα]; positivity)
      refine lt_of_le_of_lt h2 ?_
      rw [hlogα, show 8 * A * Real.log L * (4 * K ^ 2 / y) =
        (32 * A * K ^ 2 * Real.log L) / y by ring, div_lt_iff₀ hy0]
      linarith
    have key : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        R * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) +
          (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) :=
      sum_phase_le_hV hCV hVin hj2 hX hα5 haX hab htX hF4 hRdef hcr hδ'
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hRL' : (R : ℝ) ≤ L := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    -- the exceptional blocks
    have h1 : R * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) ≤ 41 * (X / P) := by
      have h2 := hD 0 le_rfl
      have h3 : 40 * X / α ≤ 40 * (X / P) := by
        have := mul_le_mul_of_nonneg_left hXα (by norm_num : (0 : ℝ) ≤ 40)
        calc 40 * X / α = 40 * (X / α) := by ring
          _ ≤ _ := this
      have h4 : (R : ℝ) * (40 * X / α) ≤ 40 * (X / P) := by
        have h5 : L * (40 * X / α) ≤ 40 * (X / P) := by
          rw [mul_div_assoc', div_le_iff₀ hα0]
          have : X / P * α = X * (α / P) := by ring
          have h6 : (L * P) * X ≤ α * X := by gcongr
          have h7 : 40 * (X / P) * α = 40 * X * α / P := by ring
          rw [h7, le_div_iff₀ hP0]
          linarith
        calc (R : ℝ) * (40 * X / α) ≤ L * (40 * X / α) :=
              mul_le_mul_of_nonneg_right hRL' (by positivity)
          _ ≤ _ := h5
      calc (R : ℝ) * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1)
          ≤ R * (40 * X / α + 4) := mul_le_mul_of_nonneg_left h2 hR0
        _ = R * (40 * X / α) + 4 * R := by ring
        _ ≤ 40 * (X / P) + 4 * L := by linarith
        _ ≤ 41 * (X / P) := by linarith
    -- the main terms
    have h2 : (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) ≤ X / P := by
      have hEx : 0 < Real.exp (cV / (4 * K ^ 2) * y) := Real.exp_pos _
      have hq : y / (4 * K ^ 2) ≤ L ^ 3 / lf ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact hlfsq
      have hexpb : Real.exp (-cV * L ^ 3 / lf ^ 2) ≤ (Real.exp (cV / (4 * K ^ 2) * y))⁻¹ := by
        rw [← Real.exp_neg]
        refine Real.exp_le_exp.2 ?_
        have : cV * (y / (4 * K ^ 2)) ≤ cV * (L ^ 3 / lf ^ 2) :=
          mul_le_mul_of_nonneg_left hq hcV.le
        have e1 : cV / (4 * K ^ 2) * y = cV * (y / (4 * K ^ 2)) := by ring
        have e2 : -cV * L ^ 3 / lf ^ 2 = -(cV * (L ^ 3 / lf ^ 2)) := by ring
        rw [e1, e2]
        linarith
      have hR1 : (R : ℝ) + 1 ≤ 2 * L := by linarith
      have h3 : (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) ≤
          (2 * L) * (CV * α * X * (Real.exp (cV / (4 * K ^ 2) * y))⁻¹) := by
        gcongr
      refine h3.trans ?_
      have h4 : (2 * L) * (CV * α * X * (Real.exp (cV / (4 * K ^ 2) * y))⁻¹) =
          (2 * CV * L * P ^ 8 * X) / Real.exp (cV / (4 * K ^ 2) * y) := by
        rw [hα]; field_simp
      rw [h4, div_le_div_iff₀ hEx hP0]
      have h5 : 2 * CV * (L * P ^ 9) ≤ Real.exp (cV / (4 * K ^ 2) * y) := hexp
      have h6 := mul_le_mul_of_nonneg_left h5 hX0.le
      calc 2 * CV * L * P ^ 8 * X * P = X * (2 * CV * (L * P ^ 9)) := by ring
        _ ≤ X * Real.exp (cV / (4 * K ^ 2) * y) := h6
    refine le_trans key ?_
    calc _ ≤ 41 * (X / P) + X / P := add_le_add h1 h2
      _ ≤ (220 + 12 * C₀) * (X / P) := by
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * C₀ + 178) hG0
          linarith
      _ ≤ (220 + 12 * C₀) * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀) + X / P) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem eventually_large {cV δ CV : ℝ} (hCV : 0 < CV) (hcV : 0 < cV) (hδ0 : 0 < δ)
    {ε A K : ℝ} (hε0 : 0 < ε) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ∧
      21 * K * Real.log X ^ (1 / 2 : ℝ) + 11 ≤ Real.log X ∧
      20 * (Real.log X * Real.log X ^ A) ≤ X ∧
      2 * CV * (Real.log X * (Real.log X ^ A) ^ 9) ≤
        Real.exp (cV / (4 * K ^ 2) * Real.log X ^ (2 * ε)) ∧
      32 * A * K ^ 2 * Real.log (Real.log X) < δ * Real.log X ^ (2 * ε) := by
  have hK0 : 0 < K := by linarith
  have h1 : ∀ᶠ L : ℝ in atTop, 2 ≤ L := eventually_ge_atTop 2
  have h2 : ∀ᶠ L : ℝ in atTop, 21 * K * L ^ (1 / 2 : ℝ) + 11 ≤ L := by
    filter_upwards [eventually_ge_atTop ((21 * K + 11) ^ 2)] with L hL
    have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
    have hs : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    rw [hs]
    have h3 : 21 * K + 11 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hL
    have h4 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
    nlinarith
  have h3 : ∀ᶠ L : ℝ in atTop, 20 * (L * L ^ A) ≤ Real.exp L := by
    have := (isLittleO_rpow_exp_atTop (A + 1)).bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.exp_pos L).le, Real.rpow_add hL0, Real.rpow_one] at hL
    nlinarith
  have h4 : ∀ᶠ L : ℝ in atTop, 2 * CV * (L * (L ^ A) ^ 9) ≤
      Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε)) := by
    have hc1 : 0 < cV / (4 * K ^ 2) := by positivity
    set σ : ℝ := (9 * A + 1) / (2 * ε) with hσ
    have hb := (isLittleO_rpow_exp_pos_mul_atTop σ hc1).bound
      (by positivity : (0 : ℝ) < 1 / (2 * CV))
    have hy : Tendsto (fun L : ℝ => L ^ (2 * ε)) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    filter_upwards [hy.eventually hb, eventually_gt_atTop 0] with L hL hL0
    have hy0 : 0 < L ^ (2 * ε) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hL
    have e1 : (L ^ (2 * ε)) ^ σ = L * (L ^ A) ^ 9 := by
      rw [← Real.rpow_mul hL0.le]
      have : 2 * ε * σ = (9 * A + 1) := by rw [hσ]; field_simp
      rw [this, Real.rpow_add hL0, Real.rpow_one, mul_comm]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
      ring_nf
    rw [e1] at hL
    calc 2 * CV * (L * (L ^ A) ^ 9) ≤
          2 * CV * (1 / (2 * CV) * Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε))) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε)) := by field_simp
  have h5 : ∀ᶠ L : ℝ in atTop, 32 * A * K ^ 2 * Real.log L < δ * L ^ (2 * ε) := by
    have hκ : 0 < δ / (64 * A * K ^ 2) := by positivity
    have := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 2 * ε)).bound hκ
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    have hy0 : 0 < L ^ (2 * ε) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg hy0.le] at hL
    have hl := (le_abs_self _).trans hL
    have : 32 * A * K ^ 2 * Real.log L ≤
        32 * A * K ^ 2 * (δ / (64 * A * K ^ 2) * L ^ (2 * ε)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have e : 32 * A * K ^ 2 * (δ / (64 * A * K ^ 2) * L ^ (2 * ε)) = δ / 2 * L ^ (2 * ε) := by
      field_simp
      ring
    rw [e] at this
    nlinarith
  have hall := ((h1.and h2).and (h3.and (h4.and h5)))
  filter_upwards [Real.tendsto_log_atTop.eventually hall, eventually_gt_atTop 0] with X hX hX0
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hX
  rw [Real.exp_log hX0] at a3
  exact ⟨a1, a2, a3, a4, a5⟩

/-- **MRSTT Proposition 4.2** (exponential sums over integers). -/
theorem norm_sum_eC_inv_pow_le (hV : VinogradovEstimate) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
      (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
          X / Real.log X ^ A) := by
  obtain ⟨cV, hcV, δ, hδ, CV, hCV, hVin⟩ := hV
  obtain ⟨c₀, hc₀, C₀, hC₀, hvdc⟩ := norm_sum_eC_le
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, 1000 * C₀, by positivity, ?_⟩
  intro ε hε0 hε1 A hA K hK
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_large hCV hcV hδ hε0 hA hK)
  set Lm := max 1 (Real.log X₀) with hLm
  have hLm1 : 1 ≤ Lm := le_max_left _ _
  refine ⟨(220 + 12 * C₀) + (2 ^ 100 + 1) * Lm ^ A, ?_⟩
  intro X N M a b j hX hj2 hjK hN hM haX hab hbX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hT : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
      Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A := by positivity
  have hC₁ : 0 ≤ (2 ^ 100 + 1) * Lm ^ A := by positivity
  by_cases hbig : X₀ ≤ X
  · obtain ⟨hL2, hjL, hXL, hexp, hδL⟩ := hX₀ X hbig
    have := main_large hC₀ hc₀ hCV hcV hvdc hVin hε0 hε1 hA hK hX hj2 hjK hN hM haX hab hbX
      hL2 hjL hXL hexp hδL
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hT
  · push Not at hbig
    have hlog2 : 1 / 2 ≤ Real.log X := by
      have h1 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
      have := Real.log_two_gt_d9
      linarith
    have hLle : Real.log X ≤ Lm := (Real.log_le_log hX0 hbig.le).trans (le_max_right _ _)
    have h1 := norm_sum_eC_le_length (fun n : ℤ => N / n + M / (n : ℝ) ^ j) hab
    have h2 : X / Real.log X ^ (100 : ℝ) ≤ 2 ^ 100 * X := by
      have h3 : (1 / 2 : ℝ) ^ 100 ≤ Real.log X ^ (100 : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) hlog2 100
      rw [div_le_iff₀ (by positivity)]
      calc X = 2 ^ 100 * X * (1 / 2) ^ 100 := by
            rw [show (2 : ℝ) ^ 100 * X * (1 / 2) ^ 100 = X * (2 * (1 / 2)) ^ 100 by ring]
            norm_num
        _ ≤ 2 ^ 100 * X * Real.log X ^ (100 : ℝ) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : b - a + 1 ≤ (2 ^ 100 + 1) * X := by linarith
    have h5 : Real.log X ^ A ≤ Lm ^ A := Real.rpow_le_rpow hL0.le hLle (by linarith)
    have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL0 A
    have h6 : X / Real.log X ^ A ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
        Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A := by
      have : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
          Real.log X ^ (1000 * C₀ * A) := by positivity
      linarith
    have h7 : (2 ^ 100 + 1) * X ≤ (2 ^ 100 + 1) * Lm ^ A * (X / Real.log X ^ A) := by
      have : X = Real.log X ^ A * (X / Real.log X ^ A) := by field_simp
      calc (2 ^ 100 + 1) * X = (2 ^ 100 + 1) * (Real.log X ^ A * (X / Real.log X ^ A)) := by
            rw [← this]
        _ ≤ (2 ^ 100 + 1) * (Lm ^ A * (X / Real.log X ^ A)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ b - a + 1 := h1
      _ ≤ (2 ^ 100 + 1) * Lm ^ A * (X / Real.log X ^ A) := h4.trans h7
      _ ≤ (2 ^ 100 + 1) * Lm ^ A * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
          Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_left h6 hC₁
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hT
        linarith
end Singmaster
