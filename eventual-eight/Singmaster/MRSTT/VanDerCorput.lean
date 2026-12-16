-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-!
# Van der Corput exponential-sum bound

The exponential-sum estimate that Matomäki–Radziwiłł–Shao–Tao–Teräväinen use in Proposition 4.2
when `F < X ^ 4` (they cite the Weyl–van der Corput inequality, Iwaniec–Kowalski, Thm 8.4):
if `t ^ r |f⁽ʳ⁾(t)| / r! ≍ F` for `1 ≤ r ≤ 5` and `t ∈ [a, b] ⊆ [X, 2X]`, and `F ≤ X ^ 4`, then
`∑_{a ≤ n ≤ b} e(f n) ≪ X F ^ (-c)` (`norm_sum_eC_le`).

The proof is the classical one.
* `kusmin_landau`: the first derivative test (Kusmin–Landau) for phases with increasing increments.
* `vdc_two`: the second derivative test, from Kusmin–Landau on the level sets of `⌊g'⌋`.
* `weyl_sq`: Weyl differencing, `|∑ a_n|² ≤ (1 + N/H)(N + 2 ∑_{h < H} |∑ a_{n+h} conj a_n|)`.
* `vdc_step`: the `(k+1)`-th derivative test from the `k`-th by one differencing step,
  with exponents `(a, b, d) ↦ (a / (2 (1 + a)), b / 2, d / 2)`; `VdC k a b d` is the statement
  `|∑ e(g n)| ≤ C β (N λ ^ a + N ^ (1 - b) λ ^ (-d))` when `λ ≤ g⁽ᵏ⁾ ≤ β λ` (`Chain`).
* `norm_sum_eC_le_of_vdc`: the derivative tests `k = 2, 3, 4, 5` cover `1 ≤ F ≤ X ^ 4`.
-/

namespace Singmaster

open scoped Real

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  have : (2 * π * Complex.I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eC, this, Complex.norm_exp_ofReal_mul_I]

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  rw [eC, eC, eC, ← Complex.exp_add]; push_cast; ring_nf

theorem eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by
  rw [eC, eC, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

theorem eC_sub (x y : ℝ) : eC (x - y) = eC x * (starRingEnd ℂ) (eC y) := by
  rw [sub_eq_add_neg, eC_add, eC_neg]

theorem eC_intCast (m : ℤ) : eC m = 1 := by
  rw [eC]
  have : (2 * π * Complex.I * ((m : ℝ) : ℂ) : ℂ) = (m : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem eC_sub_intCast (x : ℝ) (m : ℤ) : eC (x - m) = eC x := by
  rw [sub_eq_add_neg, eC_add, ← Int.cast_neg, eC_intCast, mul_one]

/-- `Chain k g s l β`: `g` has `k` successive derivatives on `s`, the last one lies in
`[l, β l]` on `s`. -/
def Chain : ℕ → (ℝ → ℝ) → Set ℝ → ℝ → ℝ → Prop
  | 0, g, s, l, β => ∀ t ∈ s, l ≤ g t ∧ g t ≤ β * l
  | k + 1, g, s, l, β => ∃ g' : ℝ → ℝ, (∀ t ∈ s, HasDerivAt g (g' t) t) ∧ Chain k g' s l β

theorem Chain.mono : ∀ {k : ℕ} {g : ℝ → ℝ} {s s' : Set ℝ} {l β : ℝ}, s' ⊆ s →
    Chain k g s l β → Chain k g s' l β
  | 0, _, _, _, _, _, hs, h => fun t ht => h t (hs ht)
  | _ + 1, _, _, _, _, _, hs, ⟨g', hd, h⟩ => ⟨g', fun t ht => hd t (hs ht), Chain.mono hs h⟩

theorem chain_of_family (k : ℕ) (u : ℕ → ℝ → ℝ) (s : Set ℝ) (l β : ℝ)
    (hd : ∀ r < k, ∀ t ∈ s, HasDerivAt (u r) (u (r + 1) t) t)
    (ht : ∀ t ∈ s, l ≤ u k t ∧ u k t ≤ β * l) : Chain k (u 0) s l β := by
  induction k generalizing u with
  | zero => exact ht
  | succ k ih =>
    exact ⟨u 1, fun t htt => hd 0 (Nat.succ_pos k) t htt,
      ih (fun r => u (r + 1)) (fun r hr t htt => hd (r + 1) (by omega) t htt) ht⟩

/-- The statement of the `k`-th derivative test with exponents `(a, b, d)`:
`|∑ e(g n)| ≤ C β (N l^a + N^(1-b) l^(-d))`. -/
def VdC (k : ℕ) (a b d : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (N l β : ℝ) (p q : ℤ) (g : ℝ → ℝ), 1 ≤ N → 0 < l → 1 ≤ β →
    ((Finset.Icc p q).card : ℝ) ≤ N → Chain k g (Set.Icc (p : ℝ) q) l β →
    ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ≤ C * β * (N * l ^ a + N ^ (1 - b) * l ^ (-d))

/-- Auxiliary coefficient `1 / (1 - e(θ)) = 1/2 + (i/2) cot (π θ)`. -/
noncomputable def kl_c (θ : ℝ) : ℂ := ⟨1 / 2, Real.cos (π * θ) / Real.sin (π * θ) / 2⟩

theorem kl_eC_re (θ : ℝ) : (eC θ).re = Real.cos (2 * π * θ) := by
  have : (2 * π * Complex.I * θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eC, this, Complex.exp_ofReal_mul_I_re]

theorem kl_eC_im (θ : ℝ) : (eC θ).im = Real.sin (2 * π * θ) := by
  have : (2 * π * Complex.I * θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eC, this, Complex.exp_ofReal_mul_I_im]

theorem kl_sin_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < Real.sin (π * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem kl_c_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : kl_c θ * (1 - eC θ) = 1 := by
  have hs := kl_sin_pos h0 h1
  have hsc := Real.sin_sq_add_cos_sq (π * θ)
  have e2 : 2 * π * θ = 2 * (π * θ) := by ring
  apply Complex.ext
  · simp only [kl_c, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, kl_eC_re, kl_eC_im, Complex.one_re, e2, Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    ring
  · simp only [kl_c, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, kl_eC_re, kl_eC_im, e2, Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    linear_combination (-2 * Real.cos (π * θ)) * hsc

theorem kl_sin_ge {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ 1 - δ) :
    2 * δ ≤ Real.sin (π * θ) := by
  have key : ∀ t : ℝ, δ ≤ t → t ≤ 1 / 2 → 2 * δ ≤ Real.sin (π * t) := by
    intro t ht1 ht2
    have hp := Real.pi_pos
    have h := Real.mul_le_sin (x := π * t) (by nlinarith) (by nlinarith)
    have : 2 / π * (π * t) = 2 * t := by field_simp
    linarith
  rcases le_total θ (1 / 2) with h | h
  · exact key θ h1 h
  · have := key (1 - θ) (by linarith) (by linarith)
    have e : π * (1 - θ) = π - π * θ := by ring
    rwa [e, Real.sin_pi_sub] at this

theorem kl_im_abs_le {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ 1 - δ) :
    |(kl_c θ).im| ≤ 1 / (4 * δ) := by
  have hs := kl_sin_ge hδ h1 h2
  have hs0 : 0 < Real.sin (π * θ) := by linarith
  simp only [kl_c]
  rw [abs_div, abs_div, abs_of_pos hs0, abs_two]
  have hc := Real.abs_cos_le_one (π * θ)
  have : |Real.cos (π * θ)| / Real.sin (π * θ) ≤ 1 / (2 * δ) := by
    calc |Real.cos (π * θ)| / Real.sin (π * θ) ≤ 1 / Real.sin (π * θ) :=
          div_le_div_of_nonneg_right hc hs0.le
      _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by linarith) hs
  calc |Real.cos (π * θ)| / Real.sin (π * θ) / 2 ≤ 1 / (2 * δ) / 2 := by gcongr
    _ = 1 / (4 * δ) := by field_simp; ring

theorem kl_norm_le {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ 1 - δ) :
    ‖kl_c θ‖ ≤ 1 / 2 + 1 / (4 * δ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have := kl_im_abs_le hδ h1 h2
  have hre : |(kl_c θ).re| = 1 / 2 := by
    simp only [kl_c]; rw [abs_of_pos (by norm_num)]
  linarith

theorem kl_im_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (kl_c b).im ≤ (kl_c a).im := by
  have hsa := kl_sin_pos ha (by linarith)
  have hsb := kl_sin_pos (by linarith) hb
  have h : Real.sin (π * b - π * a) ≥ 0 := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [Real.sin_sub] at h
  simp only [kl_c]
  have : Real.cos (π * b) / Real.sin (π * b) ≤ Real.cos (π * a) / Real.sin (π * a) := by
    rw [div_le_div_iff₀ hsb hsa]
    nlinarith
  linarith

theorem kl_tele (x : ℤ → ℝ) (u v : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hΔ : ∀ n : ℤ, u ≤ n → n < v → δ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 1 - δ)
    (hmono : ∀ n : ℤ, u ≤ n → n + 1 < v → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ∀ m : ℤ, u ≤ m → m < v →
      ‖(∑ n ∈ Finset.Icc u m, eC (x n) + kl_c (x (m + 1) - x m) * eC (x (m + 1))) -
        (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1)))‖ ≤
      (kl_c (x (u + 1) - x u)).im - (kl_c (x (m + 1) - x m)).im := by
  intro m hum0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = u + k := ⟨(m - u).toNat, by omega⟩
  subst hk
  clear hum0
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hmv
    have e : u + ((k + 1 : ℕ) : ℤ) = (u + k) + 1 := by push_cast; ring
    rw [e] at hmv ⊢
    generalize hmdef : u + (k : ℤ) = m at ih hmv ⊢
    have hum : u ≤ m := by omega
    have ih := ih (by omega)
    have hm := hΔ m hum (by omega)
    have hm1 := hΔ (m + 1) (by omega) hmv
    have hmo := hmono m hum hmv
    have h2 : m + 1 + 1 = m + 2 := by ring
    rw [h2] at hm1 ⊢
    set d0 := x (m + 1) - x m with hd0
    set d1 := x (m + 2) - x (m + 1) with hd1
    have hmul := kl_c_mul (θ := d1) (by linarith) (by linarith)
    have hE : eC (x (m + 2)) = eC (x (m + 1)) * eC d1 := by
      rw [← eC_add]; congr 1; rw [hd1]; ring
    have hsum : ∑ n ∈ Finset.Icc u (m + 1), eC (x n) =
        ∑ n ∈ Finset.Icc u m, eC (x n) + eC (x (m + 1)) := by
      have : Finset.Icc u (m + 1) = insert (m + 1) (Finset.Icc u m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    have hdiff : (∑ n ∈ Finset.Icc u (m + 1), eC (x n) + kl_c d1 * eC (x (m + 2))) -
        (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1))) =
        ((∑ n ∈ Finset.Icc u m, eC (x n) + kl_c d0 * eC (x (m + 1))) -
          (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1)))) +
        eC (x (m + 1)) * (kl_c d1 - kl_c d0) := by
      rw [hsum, hE]
      have : kl_c d1 * (eC (x (m + 1)) * eC d1) = kl_c d1 * eC (x (m + 1)) -
          eC (x (m + 1)) := by
        linear_combination (-eC (x (m + 1))) * hmul
      rw [this]; ring
    rw [hdiff]
    have hn : ‖eC (x (m + 1)) * (kl_c d1 - kl_c d0)‖ = (kl_c d0).im - (kl_c d1).im := by
      rw [norm_mul, norm_eC, one_mul]
      have hre : (kl_c d1 - kl_c d0).re = 0 := by simp [kl_c]
      have him : (kl_c d1 - kl_c d0).im = (kl_c d1).im - (kl_c d0).im := rfl
      have hle := kl_im_anti (a := d0) (b := d1) (by linarith) hmo (by linarith)
      have : kl_c d1 - kl_c d0 = ((kl_c d1).im - (kl_c d0).im : ℝ) * Complex.I := by
        apply Complex.ext <;> simp [hre, him]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    calc _ ≤ ‖(∑ n ∈ Finset.Icc u m, eC (x n) + kl_c d0 * eC (x (m + 1))) -
          (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1)))‖ +
          ‖eC (x (m + 1)) * (kl_c d1 - kl_c d0)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hn]; linarith

/-- Kusmin–Landau: phases with increments in `[δ, 1-δ]` increasing in `n`. -/
theorem kusmin_landau (x : ℤ → ℝ) (u v : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hΔ : ∀ n : ℤ, u ≤ n → n < v → δ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 1 - δ)
    (hmono : ∀ n : ℤ, u ≤ n → n + 1 < v → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ‖∑ n ∈ Finset.Icc u v, eC (x n)‖ ≤ 4 / δ := by
  have hinv : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h4 : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
  have h4' : 4 / δ = 4 * (1 / δ) := by ring
  rcases lt_or_ge u v with huv | huv
  · have key := kl_tele x u v hδ hΔ hmono (v - 1) (by omega) (by omega)
    have e1 : v - 1 + 1 = v := by ring
    rw [e1] at key
    have hu := hΔ u le_rfl huv
    have hv := hΔ (v - 1) (by omega) (by omega)
    rw [e1] at hv
    set cu := kl_c (x (u + 1) - x u) with hcu
    set cv := kl_c (x v - x (v - 1)) with hcv
    have hnu := kl_norm_le hδ hu.1 hu.2
    have hnv := kl_norm_le hδ hv.1 hv.2
    have hiu := kl_im_abs_le hδ hu.1 hu.2
    have hiv := kl_im_abs_le hδ hv.1 hv.2
    have hsplit : ∑ n ∈ Finset.Icc u v, eC (x n) =
        ((∑ n ∈ Finset.Icc u (v - 1), eC (x n) + cv * eC (x v)) -
          (eC (x u) + cu * eC (x (u + 1)))) + (eC (x u) + cu * eC (x (u + 1))) +
        (eC (x v) - cv * eC (x v)) := by
      have : Finset.Icc u v = insert v (Finset.Icc u (v - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]; ring
    have hAu : ‖eC (x u) + cu * eC (x (u + 1))‖ ≤ 1 + (1 / 2 + 1 / (4 * δ)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_eC, norm_mul, norm_eC, mul_one]; linarith
    have hEv : ‖eC (x v) - cv * eC (x v)‖ ≤ 1 + (1 / 2 + 1 / (4 * δ)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_eC, norm_mul, norm_eC, mul_one]; linarith
    have himd : cu.im - cv.im ≤ 2 * (1 / (4 * δ)) := by
      have a1 := (abs_le.mp hiu).2
      have a2 := (abs_le.mp hiv).1
      linarith
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hEv).trans ?_)
    have := key.trans himd
    rw [h4, h4'] at *
    linarith
  · rcases eq_or_lt_of_le huv with h | h
    · subst h
      simp only [Finset.Icc_self, Finset.sum_singleton, norm_eC]
      linarith
    · have : Finset.Icc u v = ∅ := by
        ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this]; simp only [Finset.sum_empty, norm_zero]
      linarith

/-- Indicator-truncated exponential `n ↦ e(x n) 1_{[p,q]}(n)`. -/
noncomputable def weyl_b (x : ℤ → ℝ) (p q n : ℤ) : ℂ :=
  if n ∈ Finset.Icc p q then eC (x n) else 0

/-- Window sums `∑_{r<H} b(m + r)`. -/
noncomputable def weyl_B (x : ℤ → ℝ) (p q : ℤ) (H : ℕ) (m : ℤ) : ℂ :=
  ∑ r ∈ Finset.range H, weyl_b x p q (m + r)

/-- The differenced sum with shift `h`. -/
noncomputable def weyl_C (x : ℤ → ℝ) (p q : ℤ) (h : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc p (q - (h : ℤ)), eC (x (n + (h : ℤ)) - x n)

theorem weyl_shift_sum (F : ℤ → ℂ) (s : Finset ℤ) (a b c : ℤ)
    (hs : s ⊆ Finset.Icc (a + c) (b + c)) (hF : ∀ j, j ∉ s → F j = 0) :
    ∑ m ∈ Finset.Icc a b, F (m + c) = ∑ j ∈ s, F j := by
  have h1 : ∑ m ∈ Finset.Icc a b, F (m + c) = ∑ j ∈ Finset.Icc (a + c) (b + c), F j := by
    rw [← Finset.map_add_right_Icc, Finset.sum_map]
    rfl
  rw [h1]
  exact (Finset.sum_subset hs (fun j _ hj => hF j hj)).symm

theorem weyl_S (x : ℤ → ℝ) (p q : ℤ) (H r : ℕ) (hr : r < H) :
    ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + r) =
      ∑ n ∈ Finset.Icc p q, eC (x n) := by
  have key := weyl_shift_sum (weyl_b x p q) (Finset.Icc p q) (p - H + 1) q r
    (by intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega)
    (by intro j hj; simp only [weyl_b, hj, ↓reduceIte])
  rw [key]
  exact Finset.sum_congr rfl fun j hj => by simp only [weyl_b, hj, ↓reduceIte]

theorem weyl_D (x : ℤ → ℝ) (p q : ℤ) (H r h : ℕ) (hr : r + h < H) :
    ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + ((r + h : ℕ) : ℤ)) *
        (starRingEnd ℂ) (weyl_b x p q (m + (r : ℤ))) = weyl_C x p q h := by
  have key := weyl_shift_sum
    (fun j => weyl_b x p q (j + h) * (starRingEnd ℂ) (weyl_b x p q j))
    (Finset.Icc p (q - h)) (p - H + 1) q r
    (by intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega)
    (by
      intro j hj
      unfold weyl_b
      by_cases hjI : j ∈ Finset.Icc p q
      · have : j + h ∉ Finset.Icc p q := by
          simp only [Finset.mem_Icc] at hjI hj ⊢; omega
        simp only [this, ↓reduceIte, zero_mul]
      · simp only [hjI, ↓reduceIte, map_zero, mul_zero])
  beta_reduce at key
  have e1 : ∀ m : ℤ, m + ((r + h : ℕ) : ℤ) = (m + r) + h := by intro m; push_cast; ring
  simp only [e1]
  rw [key, weyl_C]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have h1 : j ∈ Finset.Icc p q := by simp only [Finset.mem_Icc]; omega
  have h2 : j + h ∈ Finset.Icc p q := by simp only [Finset.mem_Icc]; omega
  simp only [weyl_b, h1, h2, ↓reduceIte, eC_sub]

theorem weyl_Dnorm (x : ℤ → ℝ) (p q : ℤ) (H r r' : ℕ) (hr : r < H) (hr' : r' < H) :
    ‖∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + r) *
        (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ =
      ‖weyl_C x p q (if r' ≤ r then r - r' else r' - r)‖ := by
  by_cases h : r' ≤ r
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [h, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [weyl_D x p q H r' d hr]
  · simp only [h, ↓reduceIte]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [Nat.add_sub_cancel_left]
    have hc : ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + r) *
        (starRingEnd ℂ) (weyl_b x p q (m + ((r + d : ℕ) : ℤ))) =
        (starRingEnd ℂ) (∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + ((r + d : ℕ) : ℤ)) *
            (starRingEnd ℂ) (weyl_b x p q (m + (r : ℤ)))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [hc, weyl_D x p q H r d hr', Complex.norm_conj]

theorem weyl_row (g : ℕ → ℝ) (hg : ∀ h, 0 ≤ g h) (H r : ℕ) (hr : r < H) :
    ∑ r' ∈ Finset.range H, (if r' ≤ r then g (r - r') else g (r' - r)) ≤
      g 0 + 2 * ∑ h ∈ Finset.Ico 1 H, g h := by
  rw [Finset.sum_ite]
  have hrange : ∑ h ∈ Finset.range H, g h = g 0 + ∑ h ∈ Finset.Ico 1 H, g h := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h1 : ∑ r' ∈ (Finset.range H).filter (· ≤ r), g (r - r') ≤
      g 0 + ∑ h ∈ Finset.Ico 1 H, g h := by
    have hinj : Set.InjOn (fun r' => r - r') ((Finset.range H).filter (· ≤ r) : Finset ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    rw [← hrange, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
    intro i hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  have h2 : ∑ r' ∈ (Finset.range H).filter (fun r' => ¬ r' ≤ r), g (r' - r) ≤
      ∑ h ∈ Finset.Ico 1 H, g h := by
    have hinj : Set.InjOn (fun r' => r' - r)
        ((Finset.range H).filter (fun r' => ¬ r' ≤ r) : Finset ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
    intro i hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  linarith

set_option maxHeartbeats 800000 in
/-- Weyl–van der Corput differencing inequality. -/
theorem weyl_sq (x : ℤ → ℝ) (p q : ℤ) (N : ℝ) (H : ℕ) (hH : 1 ≤ H)
    (hN : ((Finset.Icc p q).card : ℝ) ≤ N) :
    ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 ≤
      (1 + N / H) * (N + 2 * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Icc p (q - (h : ℤ)), eC (x (n + (h : ℤ)) - x n)‖) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hSB : (H : ℂ) * ∑ n ∈ Finset.Icc p q, eC (x n) =
      ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_B x p q H m := by
    unfold weyl_B
    rw [Finset.sum_comm,
      Finset.sum_congr rfl (fun r hr => weyl_S x p q H r (Finset.mem_range.1 hr))]
    simp
  -- Cauchy–Schwarz
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 ≤
      ((Finset.Icc (p - H + 1) q).card : ℝ) *
        ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ≤
        ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ := by
      have := congrArg norm hSB
      rw [norm_mul, Complex.norm_natCast] at this
      rw [this]
      exact norm_sum_le _ _
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖) ^ 2 := by ring
      _ ≤ (∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖) ^ 2 := by
        gcongr
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  -- Expansion of the sum of squares
  have hT : (((∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 : ℝ)) : ℂ) =
      ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H, ∑ m ∈ Finset.Icc (p - H + 1) q,
        weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r')) := by
    push_cast
    have hm : ∀ m : ℤ, ((‖weyl_B x p q H m‖ : ℝ) : ℂ) ^ 2 =
        ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r')) := by
      intro m
      rw [← Complex.mul_conj']
      simp only [weyl_B, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl (fun m _ => hm m), Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  have hTle : ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 ≤
      H * (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖) := by
    have hnn : 0 ≤ ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => by positivity
    have h1 : ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 =
        ‖∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H, ∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ := by
      rw [← hT, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [h1]
    calc _ ≤ ∑ r ∈ Finset.range H, ‖∑ r' ∈ Finset.range H, ∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H, ‖∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ :=
        Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ = ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H,
          (if r' ≤ r then ‖weyl_C x p q (r - r')‖ else ‖weyl_C x p q (r' - r)‖) := by
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => ?_
        rw [weyl_Dnorm x p q H r r' (Finset.mem_range.1 hr) (Finset.mem_range.1 hr')]
        split_ifs <;> rfl
      _ ≤ ∑ _r ∈ Finset.range H,
          (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖) :=
        Finset.sum_le_sum fun r hr =>
          weyl_row (fun h => ‖weyl_C x p q h‖) (fun h => norm_nonneg _) H r
            (Finset.mem_range.1 hr)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hC0 : ‖weyl_C x p q 0‖ ≤ N := by
    have : ‖weyl_C x p q 0‖ = ((Finset.Icc p q).card : ℝ) := by
      have h0 : weyl_C x p q 0 = ((Finset.Icc p q).card : ℂ) := by
        have : eC 0 = 1 := by simpa using eC_intCast 0
        simp [weyl_C, this]
      rw [h0, Complex.norm_natCast]
    rw [this]; exact hN
  have hK : ((Finset.Icc (p - H + 1) q).card : ℝ) ≤ N + H := by
    have hk : (Finset.Icc (p - H + 1) q).card ≤ (Finset.Icc p q).card + H := by
      simp only [Int.card_Icc]; omega
    have : ((Finset.Icc (p - H + 1) q).card : ℝ) ≤ (Finset.Icc p q).card + H := by
      exact_mod_cast hk
    linarith
  have hSig : 0 ≤ ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖ :=
    Finset.sum_nonneg fun h _ => norm_nonneg _
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have hA : 0 ≤ ‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hSig)
  have hmain : (H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 ≤
      (N + H) * (N + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖) := by
    have h2 : (H : ℝ) * ((H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2) ≤
        (H : ℝ) * (((Finset.Icc (p - H + 1) q).card : ℝ) *
          (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖)) := by
      calc _ = (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 := by ring
        _ ≤ _ := hCS
        _ ≤ ((Finset.Icc (p - H + 1) q).card : ℝ) *
            (H * (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖)) := by
          exact mul_le_mul_of_nonneg_left hTle (Nat.cast_nonneg _)
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_left h2 hHpos
    refine h3.trans ?_
    exact mul_le_mul hK (add_le_add hC0 le_rfl) hA (add_nonneg hN0 hHpos.le)
  have hfin : 1 + N / H = (N + H) / H := by field_simp; ring
  rw [hfin, div_mul_eq_mul_div, le_div_iff₀ hHpos]
  unfold weyl_C at hmain
  rw [mul_comm _ (H : ℝ)]
  exact hmain

theorem base_mvt (f f' : ℝ → ℝ) (a b m M : ℝ) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Set.Icc a b, m ≤ f' t ∧ f' t ≤ M) :
    m * (b - a) ≤ f b - f a ∧ f b - f a ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    have hpos : 0 < b - a := sub_pos.2 hlt
    have hcm := h c (Set.Ioo_subset_Icc_self hc)
    rw [eq_div_iff hpos.ne'] at hc'
    constructor <;> nlinarith [hcm.1, hcm.2]

theorem base_fiber_bound (S : Finset ℤ) (F : ℤ → ℂ) (key : ℤ → ℤ) (a b : ℤ) (c : ℝ)
    (hmaps : ∀ n ∈ S, key n ∈ Finset.Icc a b)
    (hc : ∀ m : ℤ, ‖∑ n ∈ S with key n = m, F n‖ ≤ c) :
    ‖∑ n ∈ S, F n‖ ≤ ((Finset.Icc a b).card : ℝ) * c := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _m ∈ Finset.Icc a b, c := Finset.sum_le_sum fun m _ => hc m
    _ = _ := by simp

theorem base_card_Icc (a b : ℤ) (h : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
  rw [Int.card_Icc]
  have h1 : (((b + 1 - a).toNat : ℕ) : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  have h2 := congrArg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  linarith

theorem base_good_fiber (G Y : ℤ → ℝ) (p q : ℤ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → Y s ≤ Y t)
    (hG : ∀ n : ℤ, p ≤ n → n + 1 ≤ q → Y n ≤ G (n + 1) - G n ∧ G (n + 1) - G n ≤ Y (n + 1))
    (m : ℤ) :
    ‖∑ n ∈ ((Finset.Icc p q).filter (fun n => ¬ |Y n - round (Y n)| < δ)).filter
      (fun n => ⌊Y n⌋ = m), eC (G n)‖ ≤ 4 / δ := by
  obtain ⟨F, hF⟩ : ∃ F, F = ((Finset.Icc p q).filter
      (fun n => ¬ |Y n - round (Y n)| < δ)).filter (fun n => ⌊Y n⌋ = m) := ⟨_, rfl⟩
  rw [← hF]
  have hmem : ∀ n, n ∈ F →
      (p ≤ n ∧ n ≤ q) ∧ ⌊Y n⌋ = m ∧ δ ≤ Y n - m ∧ Y n - m ≤ 1 - δ := by
    intro n hn
    rw [hF] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
    obtain ⟨⟨hpq, hδn⟩, hfl⟩ := hn
    have h1 := hδn.trans (round_le (Y n) m)
    have h2 := hδn.trans (round_le (Y n) (m + 1))
    have f1 : (m : ℝ) ≤ Y n := by rw [← hfl]; exact Int.floor_le _
    have f2 : Y n < m + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
    rw [abs_of_nonneg (by linarith)] at h1
    rw [abs_of_neg (by push_cast; linarith)] at h2
    push_cast at h2
    exact ⟨hpq, hfl, by linarith, by linarith⟩
  by_cases hne : F.Nonempty
  · obtain ⟨u, hu, hule⟩ : ∃ u ∈ F, ∀ n ∈ F, u ≤ n :=
      ⟨F.min' hne, Finset.min'_mem F hne, fun n hn => Finset.min'_le F n hn⟩
    obtain ⟨v, hv, hvle⟩ : ∃ v ∈ F, ∀ n ∈ F, n ≤ v :=
      ⟨F.max' hne, Finset.max'_mem F hne, fun n hn => Finset.le_max' F n hn⟩
    obtain ⟨hup, hfu, hu1, hu2⟩ := hmem _ hu
    obtain ⟨hvp, hfv, hv1, hv2⟩ := hmem _ hv
    have hconv : ∀ n, u ≤ n → n ≤ v → n ∈ F := by
      intro n h1 h2
      have hYu := hY _ _ hup.1 h1 (h2.trans hvp.2)
      have hYv := hY _ _ (hup.1.trans h1) h2 hvp.2
      have hfn : ⌊Y n⌋ = m := by
        have a1 := Int.floor_mono hYu
        have a2 := Int.floor_mono hYv
        omega
      have hall : ∀ k : ℤ, δ ≤ |Y n - k| := by
        intro k
        rcases le_or_gt k m with hk | hk
        · have : (k : ℝ) ≤ m := by exact_mod_cast hk
          rw [abs_of_nonneg (by linarith)]; linarith
        · have h3 : m + 1 ≤ k := hk
          have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h3
          rw [abs_of_nonpos (by linarith)]; linarith
      rw [hF]
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
      exact ⟨⟨⟨hup.1.trans h1, h2.trans hvp.2⟩, hall _⟩, hfn⟩
    have hFeq : F = Finset.Icc u v := by
      ext n
      constructor
      · intro hn; exact Finset.mem_Icc.2 ⟨hule n hn, hvle n hn⟩
      · intro hn; exact hconv n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2
    rw [hFeq]
    have hKL := kusmin_landau (fun n : ℤ => G n - ((m * n : ℤ) : ℝ)) u v hδ hδ2 ?_ ?_
    · have hs : ∑ n ∈ Finset.Icc u v, eC (G n - ((m * n : ℤ) : ℝ)) =
          ∑ n ∈ Finset.Icc u v, eC (G n) :=
        Finset.sum_congr rfl fun n _ => eC_sub_intCast _ _
      rwa [hs] at hKL
    · intro n h1 h2
      have hn := hconv n h1 h2.le
      have hn1 := hconv (n + 1) (by omega) (by omega)
      obtain ⟨⟨hpn, hnq⟩, _, hn_a, _⟩ := hmem n hn
      obtain ⟨⟨_, hn1q⟩, _, _, hn1_b⟩ := hmem (n + 1) hn1
      have := hG n hpn hn1q
      push_cast
      constructor <;> linarith [this.1, this.2]
    · intro n h1 h2
      have hn := hconv n h1 (by omega)
      have hn1 := hconv (n + 1) (by omega) (by omega)
      have hn2 := hconv (n + 2) (by omega) (by omega)
      obtain ⟨⟨hpn, hnq⟩, _⟩ := hmem n hn
      obtain ⟨⟨hpn1, hn1q⟩, _⟩ := hmem (n + 1) hn1
      obtain ⟨⟨_, hn2q⟩, _⟩ := hmem (n + 2) hn2
      have e1 := hG n hpn hn1q
      have e2 := hG (n + 1) hpn1 (by omega)
      have e : n + 1 + 1 = n + 2 := by ring
      rw [e] at e2
      push_cast
      linarith [e1.1, e1.2, e2.1, e2.2]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.sum_empty, norm_zero]
    positivity

theorem base_bad_fiber (Y : ℤ → ℝ) (p q : ℤ) (l δ : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → l * (t - s) ≤ Y t - Y s) (m : ℤ) :
    ((((Finset.Icc p q).filter (fun n => |Y n - round (Y n)| < δ)).filter
      (fun n => round (Y n) = m)).card : ℝ) ≤ 2 * δ / l + 1 := by
  obtain ⟨B, hB⟩ : ∃ B, B = ((Finset.Icc p q).filter
      (fun n => |Y n - round (Y n)| < δ)).filter (fun n => round (Y n) = m) := ⟨_, rfl⟩
  rw [← hB]
  have hmem : ∀ n, n ∈ B → (p ≤ n ∧ n ≤ q) ∧ |Y n - m| < δ := by
    intro n hn
    rw [hB] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hpq, hlt⟩, hm⟩ := hn
    rw [hm] at hlt
    exact ⟨hpq, hlt⟩
  by_cases hne : B.Nonempty
  · obtain ⟨u, hu, hule⟩ : ∃ u ∈ B, ∀ n ∈ B, u ≤ n :=
      ⟨B.min' hne, Finset.min'_mem B hne, fun n hn => Finset.min'_le B n hn⟩
    obtain ⟨v, hv, hvle⟩ : ∃ v ∈ B, ∀ n ∈ B, n ≤ v :=
      ⟨B.max' hne, Finset.max'_mem B hne, fun n hn => Finset.le_max' B n hn⟩
    have huv : u ≤ v := hule v hv
    have hsub : B ⊆ Finset.Icc u v := fun n hn =>
      Finset.mem_Icc.2 ⟨hule n hn, hvle n hn⟩
    have hcard : (B.card : ℝ) ≤ (v : ℝ) + 1 - u := by
      rw [← base_card_Icc u v huv]
      exact_mod_cast Finset.card_le_card hsub
    obtain ⟨⟨hpu, huq⟩, hYu⟩ := hmem u hu
    obtain ⟨⟨hpv, hvq⟩, hYv⟩ := hmem v hv
    have h1 := hY u v hpu huv hvq
    rw [abs_lt] at hYu hYv
    have h2 : ((v : ℝ) - u) < 2 * δ / l := by
      rw [lt_div_iff₀ hl]
      linarith [hYu.1, hYu.2, hYv.1, hYv.2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem base_core (G Y : ℤ → ℝ) (p q : ℤ) (l β N δ : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hβ : 1 ≤ β) (hN0 : 0 ≤ N) (hN : (q : ℝ) - p ≤ N)
    (hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q →
      l * (t - s) ≤ Y t - Y s ∧ Y t - Y s ≤ β * l * (t - s))
    (hG : ∀ n : ℤ, p ≤ n → n + 1 ≤ q →
      Y n ≤ G (n + 1) - G n ∧ G (n + 1) - G n ≤ Y (n + 1)) :
    ‖∑ n ∈ Finset.Icc p q, eC (G n)‖ ≤ (β * l * N + 2) * (4 / δ + 2 * δ / l + 1) := by
  have hβl : 0 ≤ β * l := mul_nonneg (by linarith) hl.le
  have hT : 0 ≤ β * l * N + 2 := by
    have : 0 ≤ β * l * N := mul_nonneg hβl hN0
    linarith
  have hF : 0 ≤ 4 / δ + 2 * δ / l + 1 := by positivity
  rcases lt_or_ge q p with hpq | hpq
  · rw [Finset.Icc_eq_empty (not_le.2 hpq)]
    simp only [Finset.sum_empty, norm_zero]
    exact mul_nonneg hT hF
  have hmono : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → Y s ≤ Y t := by
    intro s t h1 h2 h3
    have h4 := (hY s t h1 h2 h3).1
    have h5 : (s : ℝ) ≤ t := by exact_mod_cast h2
    nlinarith [mul_nonneg hl.le (sub_nonneg.2 h5)]
  have hYb : Y q - Y p ≤ β * l * N := by
    have h1 := (hY p q le_rfl hpq le_rfl).2
    nlinarith [mul_le_mul_of_nonneg_left hN hβl]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc p q)
    (fun n => |Y n - round (Y n)| < δ) (fun n => eC (G n))]
  have hgood : ‖∑ n ∈ (Finset.Icc p q).filter (fun n => ¬ |Y n - round (Y n)| < δ),
      eC (G n)‖ ≤ (β * l * N + 2) * (4 / δ) := by
    refine (base_fiber_bound _ _ (fun n => ⌊Y n⌋) ⌊Y p⌋ ⌊Y q⌋ (4 / δ) ?_
      (base_good_fiber G Y p q δ hδ hδ2 hmono hG)).trans ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Int.floor_mono (hmono _ _ le_rfl hn.1.1 hn.1.2),
        Int.floor_mono (hmono _ _ hn.1.1 hn.1.2 le_rfl)⟩
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : ⌊Y p⌋ ≤ ⌊Y q⌋ := Int.floor_mono (hmono _ _ le_rfl hpq le_rfl)
      rw [base_card_Icc _ _ hle]
      have := Int.floor_le (Y q)
      have := Int.sub_one_lt_floor (Y p)
      linarith
  have hbad : ‖∑ n ∈ (Finset.Icc p q).filter (fun n => |Y n - round (Y n)| < δ),
      eC (G n)‖ ≤ (β * l * N + 2) * (2 * δ / l + 1) := by
    have hrmono : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → round (Y s) ≤ round (Y t) := by
      intro s t h1 h2 h3
      rw [round_eq, round_eq]
      exact Int.floor_mono (by linarith [hmono s t h1 h2 h3])
    refine (base_fiber_bound _ _ (fun n => round (Y n)) (round (Y p)) (round (Y q))
      (2 * δ / l + 1) ?_ (fun m => ?_)).trans ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hrmono _ _ le_rfl hn.1.1 hn.1.2, hrmono _ _ hn.1.1 hn.1.2 le_rfl⟩
    · refine (norm_sum_le _ _).trans ?_
      simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact base_bad_fiber Y p q l δ hl hδ (fun s t h1 h2 h3 => (hY s t h1 h2 h3).1) m
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : round (Y p) ≤ round (Y q) := hrmono _ _ le_rfl hpq le_rfl
      rw [base_card_Icc _ _ hle]
      have := round_le_add_half (Y q)
      have := sub_half_lt_round (Y p)
      linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hbad hgood
    _ = _ := by ring

/-- Second-derivative test. -/
theorem vdc_two : VdC 2 (1 / 2) 1 (1 / 2) := by
  refine ⟨14, by norm_num, ?_⟩
  intro N l β p q g hN hl hβ hcard hch
  obtain ⟨g1, hd1, g2, hd2, hg2⟩ := hch
  have hsq : (1 : ℝ) - 1 = 0 := sub_self _
  rw [hsq, Real.rpow_zero, one_mul, Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow]
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = √l := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ Real.sqrt_pos.2 hl
  have hδl : δ ^ 2 = l := by rw [hδdef]; exact Real.sq_sqrt hl.le
  rw [← hδdef]
  have hcardS : ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard
  have hNδ : 0 ≤ N * δ := mul_nonneg (by linarith) hδ.le
  have hδinv : 0 < 1 / δ := by positivity
  have hδinv' : 0 < δ⁻¹ := by positivity
  rcases le_or_gt (1 / 16) l with hl16 | hl16
  · have hδ4 : 1 / 4 ≤ δ := by nlinarith
    have h1 : N ≤ 4 * (N * δ) := by nlinarith
    have h2 : N * δ + δ⁻¹ ≤ β * (N * δ + δ⁻¹) :=
      le_mul_of_one_le_left (by positivity) hβ
    linarith
  · have hδ4 : δ ≤ 1 / 4 := by nlinarith
    have hq : (q : ℝ) - p + 1 ≤ N := by
      refine le_trans ?_ hcard
      rcases le_or_gt p q with h | h
      · rw [base_card_Icc _ _ h]; linarith
      · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
        rw [Finset.Icc_eq_empty (not_le.2 h)]
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith
    have hYr : ∀ s t : ℝ, s ∈ Set.Icc (p : ℝ) q → t ∈ Set.Icc (p : ℝ) q → s ≤ t →
        l * (t - s) ≤ g1 t - g1 s ∧ g1 t - g1 s ≤ β * l * (t - s) := by
      intro s t hs ht hst
      have hsub : Set.Icc s t ⊆ Set.Icc (p : ℝ) q := fun x hx =>
        ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
      exact base_mvt g1 g2 s t l (β * l) hst (fun x hx => hd2 x (hsub hx))
        (fun x hx => hg2 x (hsub hx))
    have hmonoR : ∀ s t : ℝ, s ∈ Set.Icc (p : ℝ) q → t ∈ Set.Icc (p : ℝ) q → s ≤ t →
        g1 s ≤ g1 t := by
      intro s t hs ht hst
      have := (hYr s t hs ht hst).1
      nlinarith [mul_nonneg hl.le (sub_nonneg.2 hst)]
    have hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q →
        l * ((t : ℝ) - s) ≤ g1 t - g1 s ∧ g1 t - g1 s ≤ β * l * ((t : ℝ) - s) := by
      intro s t h1 h2 h3
      exact hYr s t ⟨by exact_mod_cast h1, by exact_mod_cast h2.trans h3⟩
        ⟨by exact_mod_cast h1.trans h2, by exact_mod_cast h3⟩ (by exact_mod_cast h2)
    have hG : ∀ n : ℤ, p ≤ n → n + 1 ≤ q →
        g1 (n : ℝ) ≤ g (((n + 1 : ℤ)) : ℝ) - g n ∧
          g (((n + 1 : ℤ)) : ℝ) - g n ≤ g1 (((n + 1 : ℤ)) : ℝ) := by
      intro n h1 h2
      have hn : (n : ℝ) ∈ Set.Icc (p : ℝ) q :=
        ⟨by exact_mod_cast h1, by exact_mod_cast (by omega : n ≤ q)⟩
      have hn1 : ((n + 1 : ℤ) : ℝ) ∈ Set.Icc (p : ℝ) q :=
        ⟨by exact_mod_cast (by omega : p ≤ n + 1), by exact_mod_cast h2⟩
      have hle : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ⊆ Set.Icc (p : ℝ) q := fun x hx =>
        ⟨hn.1.trans hx.1, hx.2.trans hn1.2⟩
      have res := base_mvt g g1 n ((n + 1 : ℤ) : ℝ) (g1 n) (g1 ((n + 1 : ℤ) : ℝ)) hle
        (fun x hx => hd1 x (hsub hx))
        (fun x hx => ⟨hmonoR _ _ hn (hsub hx) hx.1, hmonoR _ _ (hsub hx) hn1 hx.2⟩)
      have hc : (((n + 1 : ℤ) : ℝ)) - n = 1 := by push_cast; ring
      rw [hc, mul_one, mul_one] at res
      exact res
    have core := base_core (fun n : ℤ => g (n : ℝ)) (fun n : ℤ => g1 (n : ℝ)) p q l β N δ
      hl hδ (by linarith) hβ (by linarith) (by linarith) hY hG
    refine core.trans ?_
    have hel : 2 * δ / l = 2 / δ := by rw [← hδl]; field_simp
    have hone : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have hF : 4 / δ + 2 * δ / l + 1 ≤ 7 / δ := by
      rw [hel]
      have : 4 / δ + 2 / δ = 6 / δ := by ring
      have h7 : 7 / δ = 6 / δ + 1 / δ := by ring
      linarith
    have hT : 0 ≤ β * l * N + 2 := by
      have : 0 ≤ β * l * N := mul_nonneg (mul_nonneg (by linarith) hl.le) (by linarith)
      linarith
    have h3 : (β * l * N + 2) * (7 / δ) = 7 * (β * N * δ) + 14 * (1 / δ) := by
      rw [← hδl]; field_simp; ring
    have h4 : 0 ≤ β * N * δ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hδ.le
    have h5 : 1 / δ ≤ β * (1 / δ) := le_mul_of_one_le_left hδinv.le hβ
    calc _ ≤ (β * l * N + 2) * (7 / δ) := mul_le_mul_of_nonneg_left hF hT
      _ = 7 * (β * N * δ) + 14 * (1 / δ) := h3
      _ ≤ _ := by
        rw [one_div]
        rw [one_div] at h5
        nlinarith

/-- Differencing lowers the order of the derivative chain by one. -/
theorem chain_diff : ∀ (k : ℕ) (g : ℝ → ℝ) (p q l β h : ℝ), 0 < h →
    Chain (k + 1) g (Set.Icc p q) l β →
    Chain k (fun t => g (t + h) - g t) (Set.Icc p (q - h)) (h * l) β
  | 0, g, p, q, l, β, h, hh, ⟨g1, hd, hb⟩ => by
    intro t ht
    have hsub : Set.Icc t (t + h) ⊆ Set.Icc p q := fun s hs =>
      ⟨ht.1.trans hs.1, hs.2.trans (by linarith [ht.2])⟩
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g1 (by linarith : t < t + h)
      (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hsub ⟨hs.1.le, hs.2.le⟩))
    have hcm : c ∈ Set.Icc p q := hsub ⟨hc.1.le, hc.2.le⟩
    have heq : g (t + h) - g t = g1 c * h := by
      rw [hc', show t + h - t = h by ring]
      exact (div_mul_cancel₀ _ hh.ne').symm
    obtain ⟨hb1, hb2⟩ := hb c hcm
    simp only [heq]
    constructor <;> nlinarith
  | k + 1, g, p, q, l, β, h, hh, ⟨g1, hd, hc⟩ =>
    ⟨fun t => g1 (t + h) - g1 t, fun t ht =>
      ((hd (t + h) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const t h).sub
        (hd t ⟨ht.1, by linarith [ht.2]⟩),
      chain_diff k g1 p q l β h hh hc⟩

theorem step_sq_rpow {y : ℝ} (hy : 0 ≤ y) (r : ℝ) : (y ^ r) ^ 2 = y ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_comm]; norm_num

theorem step_norm_sum_le (p q : ℤ) (N : ℝ) (g : ℝ → ℝ)
    (hcard : ((Finset.Icc p q).card : ℝ) ≤ N) :
    ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ≤ N :=
  calc _ ≤ ∑ n ∈ Finset.Icc p q, ‖eC (g (n : ℝ))‖ := norm_sum_le _ _
    _ = ((Finset.Icc p q).card : ℝ) := by simp [norm_eC]
    _ ≤ N := hcard

/-- The choice of the shift length in the Weyl step. -/
theorem step_choose {N l a : ℝ} (hN : 1 ≤ N) (hl : 0 < l) (hl1 : l < 1) (ha : 0 < a)
    (ha1 : a ≤ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ (H : ℝ) ≤ 2 * N ∧ N ^ 2 / H ≤ N ^ 2 * l ^ (a / (1 + a)) + N ∧
      ((H : ℝ) * l) ^ a ≤ 2 * l ^ (a / (1 + a)) := by
  have hN0 : 0 < N := by linarith
  have hl0 : 0 ≤ l := hl.le
  set x : ℝ := l ^ (-(a / (1 + a))) with hx
  have hxpos : 0 < x := by positivity
  have hx1 : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1.le
    (by have : 0 < a / (1 + a) := by positivity
        linarith)
  set m : ℝ := min x N with hm
  have hm1 : 1 ≤ m := le_min hx1 hN
  have hmpos : 0 < m := by linarith
  set H : ℕ := ⌈m⌉₊ with hHdef
  have hmH : m ≤ H := Nat.le_ceil m
  have hHm : (H : ℝ) < m + 1 := Nat.ceil_lt_add_one hmpos.le
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := hm1.trans hmH
    exact_mod_cast this
  have hHx : (H : ℝ) ≤ 2 * x := by linarith [min_le_left x N]
  have hHN : (H : ℝ) ≤ 2 * N := by linarith [min_le_right x N]
  set u : ℝ := l ^ (a / (1 + a)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hxu : x = u⁻¹ := by rw [hx, hu, Real.rpow_neg hl0]
  refine ⟨H, hH1, hHN, ?_, ?_⟩
  · have h1 : N ^ 2 / H ≤ N ^ 2 / m :=
      div_le_div_of_nonneg_left (by positivity) hmpos hmH
    refine h1.trans ?_
    rcases min_choice x N with h | h
    · rw [hm, h, hxu, div_inv_eq_mul]; linarith
    · rw [hm, h, pow_two, mul_div_assoc, div_self hN0.ne', mul_one]
      have : 0 ≤ N * N * u := by positivity
      linarith
  · have hxl : (x * l) ^ a = u := by
      have h1 : x * l = l ^ (1 / (1 + a)) := by
        have : x * l = l ^ (-(a / (1 + a)) + 1) := by
          rw [Real.rpow_add hl, Real.rpow_one]
        rw [this]
        congr 1
        field_simp
        ring
      rw [h1, ← Real.rpow_mul hl0, hu]
      congr 1
      field_simp
    have h1 : (H : ℝ) * l ≤ 2 * (x * l) :=
      calc (H : ℝ) * l ≤ (2 * x) * l := mul_le_mul_of_nonneg_right hHx hl0
        _ = 2 * (x * l) := by ring
    calc ((H : ℝ) * l) ^ a ≤ (2 * (x * l)) ^ a :=
          Real.rpow_le_rpow (by positivity) h1 ha.le
      _ = 2 ^ a * u := by rw [Real.mul_rpow (by norm_num) (by positivity), hxl]
      _ ≤ 2 * u := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 2 := Real.rpow_one 2

/-- The arithmetic of the Weyl step. -/
theorem step_ineq {s N l β C₀ a b d a' b' d' : ℝ} {H : ℕ} (hC₀ : 1 ≤ C₀)
    (hβ : 1 ≤ β) (hN : 1 ≤ N) (hl : 0 < l) (hl1 : l < 1) (ha : 0 < a)
    (hb1 : b ≤ 1) (hd : 0 < d) (ha' : a' = a / (2 * (1 + a))) (hb' : b' = b / 2)
    (hd' : d' = d / 2) (hH1 : 1 ≤ H) (hHN : (H : ℝ) ≤ 2 * N)
    (hNH : N ^ 2 / H ≤ N ^ 2 * l ^ (a / (1 + a)) + N)
    (hHl : ((H : ℝ) * l) ^ a ≤ 2 * l ^ (a / (1 + a)))
    (hS : s ^ 2 ≤ (1 + N / H) * (N + 2 * (H * (C₀ * β *
      (N * ((H : ℝ) * l) ^ a + N ^ (1 - b) * l ^ (-d)))))) :
    s ≤ 13 * C₀ * β * (N * l ^ a' + N ^ (1 - b') * l ^ (-d')) := by
  have hN0 : 0 < N := by linarith
  have hl0 : 0 ≤ l := hl.le
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hCB1 : 1 ≤ C₀ * β := by nlinarith
  set u : ℝ := l ^ (a / (1 + a)) with hu
  have hu0 : 0 ≤ u := by positivity
  set Y : ℝ := N * ((H : ℝ) * l) ^ a + N ^ (1 - b) * l ^ (-d) with hY
  have hNN : N * N ^ (1 - b) = N ^ (2 - b) := by
    rw [← Real.rpow_one_add' hN0.le (by linarith)]
    congr 1; ring
  set V : ℝ := N ^ (2 - b) * l ^ (-d) with hVdef
  have hl_d : 1 ≤ l ^ (-d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1.le (by linarith)
  have hNV : N ≤ V := by
    have h1 : N ≤ N ^ (2 - b) := by
      calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
        _ ≤ N ^ (2 - b) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    calc N ≤ N ^ (2 - b) * 1 := by rw [mul_one]; exact h1
      _ ≤ V := mul_le_mul_of_nonneg_left hl_d (by positivity)
  have hV0 : 0 ≤ V := by positivity
  have hYnn : 0 ≤ Y := by positivity
  have hNY : N * Y ≤ 2 * (N ^ 2 * u) + V := by
    have h1 : N * Y = N * (N * ((H : ℝ) * l) ^ a) + N * N ^ (1 - b) * l ^ (-d) := by
      rw [hY]; ring
    rw [h1, hNN, ← hVdef]
    have h2 : N * (N * ((H : ℝ) * l) ^ a) ≤ N * (N * (2 * u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHl hN0.le) hN0.le
    have h3 : N * (N * (2 * u)) = 2 * (N ^ 2 * u) := by ring
    linarith
  have hT0 : 0 ≤ C₀ * β * Y := by positivity
  have hmain : s ^ 2 ≤ 13 * (C₀ * β) * (N ^ 2 * u + V) := by
    have e1 : (1 + N / H) * (N + 2 * (H * (C₀ * β * Y))) =
        N + N ^ 2 / H + 2 * H * (C₀ * β * Y) + 2 * N * (C₀ * β * Y) := by
      field_simp
      ring
    have h2 : 2 * (H : ℝ) * (C₀ * β * Y) + 2 * N * (C₀ * β * Y) ≤ 6 * N * (C₀ * β * Y) := by
      have := mul_nonneg (by linarith : 0 ≤ 4 * N - 2 * (H : ℝ)) hT0
      linarith
    have h3 : N * (C₀ * β * Y) ≤ (C₀ * β) * (2 * (N ^ 2 * u) + V) := by
      have : N * (C₀ * β * Y) = (C₀ * β) * (N * Y) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hNY (by positivity)
    have hW1 : 0 ≤ N ^ 2 * u := by positivity
    have h4 := mul_nonneg (sub_nonneg.2 hCB1) hW1
    have h5 := mul_nonneg (sub_nonneg.2 hCB1) hV0
    linarith
  have ha'0 : 0 < a' := by rw [ha']; positivity
  have hA2 : (N * l ^ a') ^ 2 = N ^ 2 * u := by
    rw [mul_pow, step_sq_rpow hl0, hu]
    congr 2
    rw [ha']; field_simp
  have hB2 : (N ^ (1 - b') * l ^ (-d')) ^ 2 = V := by
    rw [mul_pow, step_sq_rpow hN0.le, step_sq_rpow hl0, hVdef]
    congr 2
    · rw [hb']; ring
    · rw [hd']; ring
  rw [← hA2, ← hB2] at hmain
  have hA : 0 ≤ N * l ^ a' := by positivity
  have hB : 0 ≤ N ^ (1 - b') * l ^ (-d') := by positivity
  set A := N * l ^ a'
  set B := N ^ (1 - b') * l ^ (-d')
  have hK : 1 ≤ 13 * (C₀ * β) := by linarith
  have hfin : s ^ 2 ≤ (13 * (C₀ * β) * (A + B)) ^ 2 := by
    refine hmain.trans ?_
    have h1 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have h2 : 13 * (C₀ * β) * (A + B) ^ 2 ≤ (13 * (C₀ * β)) ^ 2 * (A + B) ^ 2 := by
      have h0 : 0 ≤ (A + B) ^ 2 := by positivity
      have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 13 * (C₀ * β)) (sub_nonneg.2 hK)) h0
      linarith
    calc 13 * (C₀ * β) * (A ^ 2 + B ^ 2) ≤ 13 * (C₀ * β) * (A + B) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ (13 * (C₀ * β)) ^ 2 * (A + B) ^ 2 := h2
      _ = _ := by ring
  have hR : 0 ≤ 13 * (C₀ * β) * (A + B) := by positivity
  have := abs_le_of_sq_le_sq' hfin hR
  calc _ ≤ 13 * (C₀ * β) * (A + B) := this.2
    _ = _ := by ring

/-- One Weyl differencing step: the `(k+1)`-th derivative test from the `k`-th. -/
theorem vdc_step {k : ℕ} {a b d a' b' d' : ℝ} (h : VdC k a b d) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (hd : 0 < d)
    (ha' : a' = a / (2 * (1 + a))) (hb' : b' = b / 2) (hd' : d' = d / 2) :
    VdC (k + 1) a' b' d' := by
  obtain ⟨C₀, hC₀, hV⟩ := h
  refine ⟨13 * C₀, by linarith, ?_⟩
  intro N l β p q g hN hl hβ hcard hchain
  have hN0 : 0 < N := by linarith
  have hS0 := step_norm_sum_le p q N g hcard
  have hl0 : 0 ≤ l := hl.le
  have ha'0 : 0 < a' := by rw [ha']; positivity
  by_cases hl1 : 1 ≤ l
  · have hA : 0 ≤ N * l ^ a' := by positivity
    have hB : 0 ≤ N ^ (1 - b') * l ^ (-d') := by positivity
    have : N ≤ N * l ^ a' := by
      have := Real.one_le_rpow hl1 ha'0.le
      nlinarith
    have h1 : N * l ^ a' ≤ 13 * C₀ * β * (N * l ^ a' + N ^ (1 - b') * l ^ (-d')) := by
      have : 1 ≤ 13 * C₀ * β := by nlinarith
      nlinarith
    linarith
  replace hl1 := not_le.1 hl1
  obtain ⟨H, hH1, hHN, hNH, hHl⟩ := step_choose hN hl hl1 ha ha1
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  -- Weyl differencing
  have hW := weyl_sq (fun n : ℤ => g (n : ℝ)) p q N H hH1 hcard
  set Y : ℝ := N * ((H : ℝ) * l) ^ a + N ^ (1 - b) * l ^ (-d) with hY
  have hterm : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Icc p (q - (h : ℤ)),
        eC ((fun n : ℤ => g (n : ℝ)) (n + (h : ℤ)) - (fun n : ℤ => g (n : ℝ)) n)‖ ≤
        C₀ * β * Y := by
    intro h hh
    obtain ⟨hh1, hhH⟩ := Finset.mem_Ico.1 hh
    have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hhH' : (h : ℝ) ≤ H := by exact_mod_cast hhH.le
    have hhpos : (0 : ℝ) < h := by linarith
    have hcast : ((q - (h : ℤ) : ℤ) : ℝ) = (q : ℝ) - (h : ℝ) := by push_cast; ring
    have hch := chain_diff k g p q l β h hhpos hchain
    rw [← hcast] at hch
    have hcard' : ((Finset.Icc p (q - (h : ℤ))).card : ℝ) ≤ N := by
      refine le_trans ?_ hcard
      exact_mod_cast Finset.card_le_card (Finset.Icc_subset_Icc_right (by omega))
    have hVh := hV N (h * l) β p (q - (h : ℤ)) (fun t => g (t + h) - g t) hN
      (by positivity) hβ hcard' hch
    have hsum : ∑ n ∈ Finset.Icc p (q - (h : ℤ)),
        eC ((fun n : ℤ => g (n : ℝ)) (n + (h : ℤ)) - (fun n : ℤ => g (n : ℝ)) n) =
        ∑ n ∈ Finset.Icc p (q - (h : ℤ)), eC ((fun t => g (t + h) - g t) (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp
    rw [hsum]
    refine hVh.trans ?_
    have h1 : (h * l) ^ a ≤ ((H : ℝ) * l) ^ a := by
      rw [Real.mul_rpow hhpos.le hl0, Real.mul_rpow hHpos.le hl0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hhpos.le hhH' ha.le)
        (by positivity)
    have h2 : (h * l) ^ (-d) ≤ l ^ (-d) := by
      rw [Real.mul_rpow hhpos.le hl0]
      have : (h : ℝ) ^ (-d) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hhr (by linarith)
      have h3 : 0 ≤ l ^ (-d) := by positivity
      nlinarith
    have hCb : 0 ≤ C₀ * β := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hCb
    have hNb : 0 ≤ N ^ (1 - b) := by positivity
    rw [hY]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hN0.le)
      (mul_le_mul_of_nonneg_left h2 hNb)
  have hsumle : 2 * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Icc p (q - (h : ℤ)),
          eC ((fun n : ℤ => g (n : ℝ)) (n + (h : ℤ)) - (fun n : ℤ => g (n : ℝ)) n)‖ ≤
      2 * (H * (C₀ * β * Y)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hS2 : ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ^ 2 ≤
      (1 + N / H) * (N + 2 * (H * (C₀ * β * Y))) :=
    hW.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsumle N) (by positivity))
  exact step_ineq hC₀ hβ hN hl hl1 ha hb1 hd ha' hb' hd' hH1 hHN hNH
    hHl hS2

theorem vdc_three : VdC 3 (1 / 6) (1 / 2) (1 / 4) :=
  vdc_step vdc_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem vdc_four : VdC 4 (1 / 14) (1 / 4) (1 / 8) :=
  vdc_step vdc_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem vdc_five : VdC 5 (1 / 30) (1 / 8) (1 / 16) :=
  vdc_step vdc_four (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem asm_sign_chain (k : ℕ) (hk : k ≤ 5) (f : ℝ → ℝ) (a b l β : ℝ) (hl : 0 < l)
    (hf : ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)))
    (hlo : ∀ t ∈ Set.Icc a b, l ≤ |iteratedDeriv k f t|)
    (hup : ∀ t ∈ Set.Icc a b, |iteratedDeriv k f t| ≤ β * l) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Chain k (fun t => s * f t) (Set.Icc a b) l β := by
  have hopen : IsOpen (Set.Ioo (a - 1) (b + 1)) := isOpen_Ioo
  have hsub : Set.Icc a b ⊆ Set.Ioo (a - 1) (b + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdiff : ∀ r < 5, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv r f) t := by
    intro r hr t ht
    have h1 := hf.differentiableOn_iteratedDerivWithin (m := r) (by exact_mod_cast hr)
      hopen.uniqueDiffOn
    have h2 : DifferentiableOn ℝ (iteratedDeriv r f) (Set.Ioo (a - 1) (b + 1)) :=
      h1.congr (fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm)
    exact h2.differentiableAt (hopen.mem_nhds (hsub ht))
  have hcont : ContinuousOn (iteratedDeriv k f) (Set.Icc a b) := by
    have h1 := hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk)
      hopen.uniqueDiffOn
    have h2 : ContinuousOn (iteratedDeriv k f) (Set.Ioo (a - 1) (b + 1)) :=
      h1.congr (fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm)
    exact h2.mono hsub
  have hne : ∀ t ∈ Set.Icc a b, iteratedDeriv k f t ≠ 0 := by
    intro t ht h0
    have := hlo t ht
    rw [h0, abs_zero] at this
    linarith
  have hsign : (∀ t ∈ Set.Icc a b, 0 < iteratedDeriv k f t) ∨
      (∀ t ∈ Set.Icc a b, iteratedDeriv k f t < 0) := by
    by_cases hpos : ∀ t ∈ Set.Icc a b, 0 < iteratedDeriv k f t
    · exact Or.inl hpos
    · right
      push Not at hpos
      obtain ⟨t0, ht0, h0⟩ := hpos
      have h0' : iteratedDeriv k f t0 < 0 := lt_of_le_of_ne h0 (hne t0 ht0)
      intro t1 ht1
      by_contra hcon
      push Not at hcon
      have h1' : 0 < iteratedDeriv k f t1 := lt_of_le_of_ne hcon (Ne.symm (hne t1 ht1))
      obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value ht0 ht1 hcont
        ⟨h0'.le, h1'.le⟩
      exact hne x hx hx0
  have key : ∀ s : ℝ, (∀ t ∈ Set.Icc a b, l ≤ s * iteratedDeriv k f t ∧
      s * iteratedDeriv k f t ≤ β * l) → Chain k (fun t => s * f t) (Set.Icc a b) l β := by
    intro s hs
    have hch := chain_of_family k (fun r t => s * iteratedDeriv r f t) (Set.Icc a b) l β
      (by
        intro r hr t ht
        have h := (hdiff r (by omega) t ht).hasDerivAt.const_mul s
        rw [← iteratedDeriv_succ] at h
        exact h) hs
    have e : (fun t => s * f t) = (fun t => s * iteratedDeriv 0 f t) := by
      funext t; simp [iteratedDeriv_zero]
    rw [e]
    exact hch
  rcases hsign with hp | hn
  · refine ⟨1, Or.inl rfl, key 1 fun t ht => ?_⟩
    have := hlo t ht
    have := hup t ht
    rw [abs_of_pos (hp t ht)] at *
    constructor <;> linarith
  · refine ⟨-1, Or.inr rfl, key (-1) fun t ht => ?_⟩
    have := hlo t ht
    have := hup t ht
    rw [abs_of_neg (hn t ht)] at *
    constructor <;> linarith

theorem asm_real_bound (k : ℕ) (hk5 : k ≤ 5) (a' b' d' c : ℝ)
    (ha0 : 0 < a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b') (hd0 : 0 < d') (hd1 : d' ≤ 1)
    (X α F C₀ : ℝ) (hX : 2 ≤ X) (hα : 1 ≤ α) (hF : 1 ≤ F) (hC : 1 ≤ C₀)
    (h1 : F ^ (a' + c) ≤ (X ^ k) ^ a')
    (h2 : X ^ ((k : ℝ) * d' - b') ≤ F ^ (d' - c)) :
    C₀ * (2 ^ k * α ^ 2) * (2 * X * ((k.factorial : ℝ) * F / (2 ^ k * α * X ^ k)) ^ a' +
      (2 * X) ^ (1 - b') * ((k.factorial : ℝ) * F / (2 ^ k * α * X ^ k)) ^ (-d')) ≤
      C₀ * 32 * 304 * α ^ 3 * X * F ^ (-c) := by
  have hX0 : 0 < X := by linarith
  have hα0 : 0 < α := by linarith
  have hF0 : 0 < F := by linarith
  have hY : 0 < X ^ k := pow_pos hX0 k
  have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfac2 : (k.factorial : ℝ) ≤ 120 := by
    have : k.factorial ≤ 120 := calc k.factorial ≤ Nat.factorial 5 := Nat.factorial_le hk5
      _ = 120 := rfl
    exact_mod_cast this
  have hp1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hp2 : (2 : ℝ) ^ k ≤ 32 := calc (2 : ℝ) ^ k ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hk5
    _ = 32 := by norm_num
  set Y : ℝ := X ^ k with hYdef
  set lam : ℝ := (k.factorial : ℝ) * F / (2 ^ k * α * Y) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam_le : lam ≤ 120 * (F / Y) := by
    rw [hlam, div_le_iff₀ (by positivity)]
    have : 120 * (F / Y) * (2 ^ k * α * Y) = 120 * F * (2 ^ k * α) := by field_simp
    rw [this]
    have h3 : (1 : ℝ) ≤ 2 ^ k * α := by nlinarith
    nlinarith [mul_pos hF0 hF0, mul_le_mul hfac2 h3 zero_le_one (by norm_num : (0:ℝ) ≤ 120)]
  have hlam_inv : lam⁻¹ ≤ 32 * α * Y / F := by
    rw [hlam, inv_div, div_le_div_iff₀ (by positivity) hF0]
    have h4 : 2 ^ k * α * Y * F ≤ 32 * α * Y * F := by
      have : (0 : ℝ) ≤ α * Y * F := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hfac1 (by positivity : (0 : ℝ) ≤ 32 * α * Y * F)]
  -- term 1
  have hG : F ^ (-c) = (F ^ c)⁻¹ := Real.rpow_neg hF0.le c
  have hFc : 0 < F ^ c := Real.rpow_pos_of_pos hF0 c
  have hYa : 0 < Y ^ a' := Real.rpow_pos_of_pos hY a'
  have hT1a : (F / Y) ^ a' ≤ F ^ (-c) := by
    rw [Real.div_rpow hF0.le hY.le, hG, div_le_iff₀ hYa, ← div_eq_inv_mul, le_div_iff₀ hFc,
      ← Real.rpow_add hF0]
    exact h1
  have hT1 : lam ^ a' ≤ 120 * F ^ (-c) := by
    calc lam ^ a' ≤ (120 * (F / Y)) ^ a' := Real.rpow_le_rpow hlam0.le hlam_le ha0.le
      _ = 120 ^ a' * (F / Y) ^ a' := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 120 * F ^ (-c) := by
        have : (120 : ℝ) ^ a' ≤ 120 := by
          calc (120 : ℝ) ^ a' ≤ 120 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 120 := Real.rpow_one _
        exact mul_le_mul this hT1a (by positivity) (by norm_num)
  -- term 2
  have hT2a : lam ^ (-d') ≤ 32 * α * X ^ ((k : ℝ) * d') / F ^ d' := by
    have e1 : lam ^ (-d') = (lam⁻¹) ^ d' := by
      rw [Real.rpow_neg hlam0.le, Real.inv_rpow hlam0.le]
    have e2 : Y ^ d' = X ^ ((k : ℝ) * d') := by
      rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    calc lam ^ (-d') = (lam⁻¹) ^ d' := e1
      _ ≤ (32 * α * Y / F) ^ d' := Real.rpow_le_rpow (by positivity) hlam_inv hd0.le
      _ = (32 * α) ^ d' * Y ^ d' / F ^ d' := by
        rw [Real.div_rpow (by positivity) hF0.le, Real.mul_rpow (by positivity) hY.le]
      _ = 32 ^ d' * α ^ d' * X ^ ((k : ℝ) * d') / F ^ d' := by
        rw [Real.mul_rpow (by norm_num) hα0.le, e2]
      _ ≤ 32 * α * X ^ ((k : ℝ) * d') / F ^ d' := by
        have a1 : (32 : ℝ) ^ d' ≤ 32 := by
          calc (32 : ℝ) ^ d' ≤ 32 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
            _ = 32 := Real.rpow_one _
        have a2 : α ^ d' ≤ α := by
          calc α ^ d' ≤ α ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hα hd1
            _ = α := Real.rpow_one _
        have hFd : 0 < F ^ d' := Real.rpow_pos_of_pos hF0 d'
        have hXk : 0 < X ^ ((k : ℝ) * d') := Real.rpow_pos_of_pos hX0 _
        apply div_le_div_of_nonneg_right _ hFd.le
        apply mul_le_mul_of_nonneg_right _ hXk.le
        exact mul_le_mul a1 a2 (by positivity) (by norm_num)
  have hT2 : (2 * X) ^ (1 - b') * lam ^ (-d') ≤ 64 * α * X * F ^ (-c) := by
    have hFd : 0 < F ^ d' := Real.rpow_pos_of_pos hF0 d'
    have b1 : (2 * X) ^ (1 - b') ≤ 2 * X ^ (1 - b') := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      have : (2 : ℝ) ^ (1 - b') ≤ 2 := by
        calc (2 : ℝ) ^ (1 - b') ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one _
      exact mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos hX0 _).le
    have b2 : X ^ (1 - b') * X ^ ((k : ℝ) * d') ≤ X * F ^ d' * F ^ (-c) := by
      have e : X ^ (1 - b') * X ^ ((k : ℝ) * d') = X * X ^ ((k : ℝ) * d' - b') := by
        calc X ^ (1 - b') * X ^ ((k : ℝ) * d') = X ^ (1 : ℝ) * X ^ ((k : ℝ) * d' - b') := by
              rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
          _ = X * X ^ ((k : ℝ) * d' - b') := by rw [Real.rpow_one]
      have e2 : F ^ (d' - c) = F ^ d' * F ^ (-c) := by
        rw [sub_eq_add_neg, Real.rpow_add hF0]
      rw [e, mul_assoc, ← e2]
      exact mul_le_mul_of_nonneg_left h2 hX0.le
    calc (2 * X) ^ (1 - b') * lam ^ (-d')
        ≤ (2 * X ^ (1 - b')) * (32 * α * X ^ ((k : ℝ) * d') / F ^ d') :=
          mul_le_mul b1 hT2a (Real.rpow_nonneg hlam0.le _) (by positivity)
      _ = 64 * α * (X ^ (1 - b') * X ^ ((k : ℝ) * d')) / F ^ d' := by ring
      _ ≤ 64 * α * (X * F ^ d' * F ^ (-c)) / F ^ d' := by gcongr
      _ = 64 * α * X * F ^ (-c) := by field_simp
  have hG0 : 0 < F ^ (-c) := Real.rpow_pos_of_pos hF0 _
  have hsum : 2 * X * lam ^ a' + (2 * X) ^ (1 - b') * lam ^ (-d') ≤ 304 * α * X * F ^ (-c) := by
    have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ 2 * X)
    nlinarith [mul_nonneg (sub_nonneg.2 hα) (mul_pos hX0 hG0).le]
  calc C₀ * (2 ^ k * α ^ 2) * (2 * X * lam ^ a' + (2 * X) ^ (1 - b') * lam ^ (-d'))
      ≤ C₀ * (32 * α ^ 2) * (304 * α * X * F ^ (-c)) := by
        apply mul_le_mul _ hsum (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right hp2 (by positivity)
    _ = C₀ * 32 * 304 * α ^ 3 * X * F ^ (-c) := by ring

theorem asm_generic (k : ℕ) (hk5 : k ≤ 5) (a' b' d' c : ℝ)
    (ha0 : 0 < a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b') (hd0 : 0 < d') (hd1 : d' ≤ 1)
    (hV : VdC k a' b' d') :
    ∃ K > (0 : ℝ), ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → 1 ≤ α → 1 ≤ F → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
    (∀ t ∈ Set.Icc a b, α⁻¹ * F ≤ t ^ k * |iteratedDeriv k f t| / k.factorial ∧
        t ^ k * |iteratedDeriv k f t| / k.factorial ≤ α * F) →
    F ^ (a' + c) ≤ (X ^ k) ^ a' → X ^ ((k : ℝ) * d' - b') ≤ F ^ (d' - c) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ K * α ^ 3 * X * F ^ (-c) := by
  obtain ⟨C₀, hC, hbound⟩ := hV
  refine ⟨C₀ * 32 * 304, by positivity, ?_⟩
  intro X α F a b f hX hα hF haX hab hbX hf hd h1 h2
  have hX0 : 0 < X := by linarith
  have hα0 : 0 < α := by linarith
  have hF0 : 0 < F := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hp1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hXk : 0 < X ^ k := pow_pos hX0 k
  have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  set lam : ℝ := (k.factorial : ℝ) * F / (2 ^ k * α * X ^ k) with hlam
  set β : ℝ := 2 ^ k * α ^ 2 with hβ
  have hlam0 : 0 < lam := by positivity
  have hβ1 : 1 ≤ β := by
    rw [hβ]; nlinarith
  have hlo : ∀ t ∈ Set.Icc a b, lam ≤ |iteratedDeriv k f t| := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htk : 0 < t ^ k := pow_pos ht0 k
    have htk2 : t ^ k ≤ 2 ^ k * X ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ ht0.le (by linarith [ht.2]) k
    have h := (le_div_iff₀ hfac0).1 (hd t ht).1
    have e : lam * (2 ^ k * X ^ k) = α⁻¹ * F * k.factorial := by
      rw [hlam]; field_simp
    have : lam * t ^ k ≤ |iteratedDeriv k f t| * t ^ k := by
      calc lam * t ^ k ≤ lam * (2 ^ k * X ^ k) := mul_le_mul_of_nonneg_left htk2 hlam0.le
        _ = α⁻¹ * F * k.factorial := e
        _ ≤ t ^ k * |iteratedDeriv k f t| := h
        _ = _ := mul_comm _ _
    exact le_of_mul_le_mul_right this htk
  have hup : ∀ t ∈ Set.Icc a b, |iteratedDeriv k f t| ≤ β * lam := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htk2 : X ^ k ≤ t ^ k := pow_le_pow_left₀ hX0.le (by linarith [ht.1]) k
    have h := (div_le_iff₀ hfac0).1 (hd t ht).2
    have e : X ^ k * (β * lam) = α * F * k.factorial := by
      rw [hlam, hβ]; field_simp
    have : X ^ k * |iteratedDeriv k f t| ≤ X ^ k * (β * lam) := by
      calc X ^ k * |iteratedDeriv k f t| ≤ t ^ k * |iteratedDeriv k f t| :=
            mul_le_mul_of_nonneg_right htk2 (abs_nonneg _)
        _ ≤ α * F * k.factorial := h
        _ = _ := e.symm
    exact le_of_mul_le_mul_left this hXk
  obtain ⟨s, hs, hch⟩ := asm_sign_chain k hk5 f a b lam β hlam0 hf hlo hup
  have hcard : (((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℕ) : ℝ) ≤ 2 * X := by
    rw [Int.card_Icc]
    have hz : ((⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ)) ≤ 2 * X := by
      have := Int.floor_le b
      have := Int.le_ceil a
      linarith
    rcases le_total 0 (⌊b⌋ + 1 - ⌈a⌉) with h | h
    · have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      have h' : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ)) := by
        rw [← Int.cast_natCast]; push_cast at this ⊢; linarith
      rw [h']; exact hz
    · rw [Int.toNat_of_nonpos h]; simp; linarith
  have hmain := hbound (2 * X) lam β ⌈a⌉ ⌊b⌋ (fun t => s * f t) (by linarith) hlam0 hβ1 hcard
    (hch.mono (by
      intro t ht
      exact ⟨le_trans (Int.le_ceil a) ht.1, le_trans ht.2 (Int.floor_le b)⟩))
  have hreal := asm_real_bound k hk5 a' b' d' c ha0 ha1 hb0 hd0 hd1 X α F C₀ hX hα hF hC h1 h2
  have hnorm : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ =
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (s * f n)‖ := by
    rcases hs with rfl | rfl
    · simp
    · simp only [neg_mul, one_mul, eC_neg, ← map_sum]
      rw [Complex.norm_conj]
  rw [hnorm]
  exact hmain.trans hreal

theorem asm_conds (X F lo hi a' d' b' c : ℝ) (k : ℕ) (hX : 1 ≤ X) (hF0 : 0 ≤ F)
    (hlo : X ^ lo ≤ F) (hhi : F ≤ X ^ hi) (hp : 0 ≤ a' + c) (hq : 0 ≤ d' - c)
    (e1 : hi * (a' + c) ≤ k * a') (e2 : (k : ℝ) * d' - b' ≤ lo * (d' - c)) :
    F ^ (a' + c) ≤ (X ^ k) ^ a' ∧ X ^ ((k : ℝ) * d' - b') ≤ F ^ (d' - c) := by
  have hX0 : 0 ≤ X := by linarith
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
    calc F ^ (a' + c) ≤ (X ^ hi) ^ (a' + c) := Real.rpow_le_rpow hF0 hhi hp
      _ = X ^ (hi * (a' + c)) := (Real.rpow_mul hX0 _ _).symm
      _ ≤ X ^ ((k : ℝ) * a') := Real.rpow_le_rpow_of_exponent_le hX e1
  · calc X ^ ((k : ℝ) * d' - b') ≤ X ^ (lo * (d' - c)) :=
          Real.rpow_le_rpow_of_exponent_le hX e2
      _ = (X ^ lo) ^ (d' - c) := Real.rpow_mul hX0 _ _
      _ ≤ F ^ (d' - c) := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) hlo hq

theorem asm_finish (K C α X F c : ℝ) (hK : K ≤ C) (hC : 3 ≤ C) (hα : 1 ≤ α) (hX : 0 ≤ X)
    (hF : 0 ≤ F) : K * α ^ 3 * X * F ^ (-c) ≤ C * α ^ C * X * F ^ (-c) := by
  have h1 : α ^ 3 ≤ α ^ C := by
    have : α ^ (3 : ℝ) ≤ α ^ C := Real.rpow_le_rpow_of_exponent_le hα hC
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h0 : 0 ≤ α ^ 3 := by positivity
  have hG : 0 ≤ X * F ^ (-c) := mul_nonneg hX (Real.rpow_nonneg hF _)
  have h2 : K * α ^ 3 ≤ C * α ^ C := mul_le_mul hK h1 h0 (by linarith)
  calc K * α ^ 3 * X * F ^ (-c) = (K * α ^ 3) * (X * F ^ (-c)) := by ring
    _ ≤ (C * α ^ C) * (X * F ^ (-c)) := mul_le_mul_of_nonneg_right h2 hG
    _ = C * α ^ C * X * F ^ (-c) := by ring

theorem norm_sum_eC_le_of_vdc (h2 : VdC 2 (1 / 2) 1 (1 / 2)) (h3 : VdC 3 (1 / 6) (1 / 2) (1 / 4))
    (h4 : VdC 4 (1 / 14) (1 / 4) (1 / 8)) (h5 : VdC 5 (1 / 30) (1 / 8) (1 / 16)) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C * α ^ C * X * F ^ (-c) := by
  obtain ⟨K2, hK2, H2⟩ := asm_generic 2 (by norm_num) (1 / 2) 1 (1 / 2) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  obtain ⟨K3, hK3, H3⟩ := asm_generic 3 (by norm_num) (1 / 6) (1 / 2) (1 / 4) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
  obtain ⟨K4, hK4, H4⟩ := asm_generic 4 (by norm_num) (1 / 14) (1 / 4) (1 / 8) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4
  obtain ⟨K5, hK5, H5⟩ := asm_generic 5 (by norm_num) (1 / 30) (1 / 8) (1 / 16) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5
  refine ⟨1 / 120, by norm_num, K2 + K3 + K4 + K5 + 3, by positivity, ?_⟩
  intro X α F a b f hX hα hF hFX haX hab hbX hf hd
  have hX1 : 1 ≤ X := by linarith
  have hF0 : 0 ≤ F := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hF4 : F ≤ X ^ (4 : ℝ) := by
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hd' : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ t ∈ Set.Icc a b,
      α⁻¹ * F ≤ t ^ k * |iteratedDeriv k f t| / k.factorial ∧
        t ^ k * |iteratedDeriv k f t| / k.factorial ≤ α * F := fun k h1 h5 t ht =>
    hd k (Finset.mem_Icc.2 ⟨h1, h5⟩) t ht
  by_cases c1 : F ≤ X ^ (3 / 2 : ℝ)
  · obtain ⟨g1, g2⟩ := asm_conds X F 0 (3 / 2) (1 / 2) (1 / 2) 1 (1 / 120) 2 hX1 hF0
      (by simpa using hF) c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H2 X α F a b f hX hα hF haX hab hbX hf (hd' 2 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0
  by_cases c2 : F ≤ X ^ (5 / 2 : ℝ)
  · obtain ⟨g1, g2⟩ := asm_conds X F (3 / 2) (5 / 2) (1 / 6) (1 / 4) (1 / 2) (1 / 120) 3 hX1 hF0
      (le_of_not_ge c1) c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H3 X α F a b f hX hα hF haX hab hbX hf (hd' 3 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0
  by_cases c3 : F ≤ X ^ (7 / 2 : ℝ)
  · obtain ⟨g1, g2⟩ := asm_conds X F (5 / 2) (7 / 2) (1 / 14) (1 / 8) (1 / 4) (1 / 120) 4 hX1 hF0
      (le_of_not_ge c2) c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H4 X α F a b f hX hα hF haX hab hbX hf (hd' 4 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0
  · obtain ⟨g1, g2⟩ := asm_conds X F (7 / 2) 4 (1 / 30) (1 / 16) (1 / 8) (1 / 120) 5 hX1 hF0
      (le_of_not_ge c3) hF4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H5 X α F a b f hX hα hF haX hab hbX hf (hd' 5 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0

/-- Exponential sums with phase `f` whose derivatives satisfy `t^r |f^{(r)}(t)| / r! ≍ F` for
`1 ≤ r ≤ 5`, `t ∈ [a, b] ⊆ [X, 2X]`, and `F ≤ X^4`, save a power of `F`. -/
theorem norm_sum_eC_le : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C * α ^ C * X * F ^ (-c) :=
  norm_sum_eC_le_of_vdc vdc_two vdc_three vdc_four vdc_five

end Singmaster
