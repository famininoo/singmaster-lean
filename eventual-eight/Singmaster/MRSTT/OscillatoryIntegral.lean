-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.VanDerCorput
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Oscillatory integrals with phase `A / t + B / t ^ (k+1)`

Tools shared by the integral bounds of Section 3 (`Singmaster.MRSTT.Distance.Oscillatory`) and of
the proof of Proposition 1.12 (`Singmaster.MRSTT.PrimeSums.Oscillatory`), over intervals
`[a, b] ⊆ [P, 2P]`:

* the derivative `-h / t ^ 2` of the phase, `h(t) = A + (k+1) B / t ^ k` (`hasDerivAt_oscF`);
* the first derivative test with a weight, by integration by parts (`osc_U`; compare
  Iwaniec–Kowalski, Lemma 8.9);
* a lower bound for the increments of a function whose derivative has constant sign
  (`mul_sub_le_abs_sub`);
* cutting out the stationary region where `h` is small (`osc_cut`).
-/

namespace Singmaster

open Set intervalIntegral MeasureTheory
open scoped Real

/-! ### The phase `A / t + B / t ^ (k+1)` and its derivative `-h / t ^ 2` -/

/-- `h(t) = A + (k+1) B / t ^ k`, so that the derivative of the phase is `-h / t ^ 2`. -/
noncomputable def oscH (k : ℕ) (A B t : ℝ) : ℝ := A + (k + 1) * B / t ^ k

/-- the derivative of `oscH`. -/
noncomputable def oscH' (k : ℕ) (B t : ℝ) : ℝ := -((k + 1) * k * B) / t ^ (k + 1)

lemma continuous_eC : Continuous eC := by
  unfold eC
  fun_prop

lemma hasDerivAt_inv_pow (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s ^ m) (-(m : ℝ) / t ^ (m + 1)) t := by
  have h := (hasDerivAt_pow m t).inv (pow_ne_zero m ht)
  simp only [one_div]
  convert h using 1
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

lemma hasDerivAt_oscF (k : ℕ) (A B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => A / s + B / s ^ (k + 1)) (-(oscH k A B t) / t ^ 2) t := by
  have h1 := (hasDerivAt_inv_pow 1 ht).const_mul A
  have h2 := (hasDerivAt_inv_pow (k + 1) ht).const_mul B
  have h := h1.add h2
  convert h using 1
  · ext s; simp [div_eq_mul_inv]
  · unfold oscH
    rcases k with _ | k
    · simp; field_simp; ring
    · field_simp
      push_cast
      ring

lemma hasDerivAt_oscH (k : ℕ) (A B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (oscH k A B) (oscH' k B t) t := by
  have h := ((hasDerivAt_inv_pow k ht).const_mul ((k + 1) * B)).const_add A
  convert h using 1
  · ext s; simp [oscH, div_eq_mul_inv]
  · unfold oscH'
    field_simp

lemma eC_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => eC (f s)) (2 * π * Complex.I * f' * eC (f t)) t := by
  have h1 := (h.ofReal_comp.const_mul (2 * π * Complex.I)).cexp
  exact h1.congr_deriv (by simp only [eC]; ring)

/-- First derivative test with a weight: if `|h| ≥ T` on `[a, b] ⊆ [P, 2P]`, then
`‖∫_a^b e(A / t + B / t ^ (k+1))‖ ≤ 8 P ^ 2 / T`. -/
lemma osc_U {P a b : ℝ} (hP : 1 ≤ P) (haP : P ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * P)
    (k : ℕ) (A B T : ℝ) (hT : 0 < T) (hh : ∀ t ∈ Icc a b, T ≤ |oscH k A B t|) :
    ‖∫ t in a..b, eC (A / t + B / t ^ (k + 1))‖ ≤ 8 * P ^ 2 / T := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => by linarith [ht.1]
  have hne : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (hpos t ht).ne'
  have hh0 : ∀ t ∈ Icc a b, oscH k A B t ≠ 0 := fun t ht h0 => by
    have := hh t ht
    rw [h0, abs_zero] at this
    linarith
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  let F : ℝ → ℝ := fun s => A / s + B / s ^ (k + 1)
  let v : ℝ → ℝ := fun s => (oscH k A B s)⁻¹
  let v' : ℝ → ℝ := fun s => -(oscH' k B s) / (oscH k A B s) ^ 2
  let w : ℝ → ℝ := fun s => s ^ 2 * v s
  let w' : ℝ → ℝ := fun s => 2 * s * v s + s ^ 2 * v' s
  have hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t := fun t ht =>
    (hasDerivAt_oscH k A B (hne t ht)).inv (hh0 t ht)
  have hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t := by
    intro t ht
    have := (hasDerivAt_pow 2 t).mul (hv t ht)
    convert this using 1
    simp only [w']
    push_cast
    ring
  have hFd : ∀ t ∈ Icc a b, HasDerivAt F (-(oscH k A B t) / t ^ 2) t := fun t ht =>
    hasDerivAt_oscF k A B (hne t ht)
  -- continuity
  have hcF : ContinuousOn F (Icc a b) := fun t ht => (hFd t ht).continuousAt.continuousWithinAt
  have hch : ContinuousOn (oscH k A B) (Icc a b) := fun t ht =>
    (hasDerivAt_oscH k A B (hne t ht)).continuousAt.continuousWithinAt
  have hch' : ContinuousOn (oscH' k B) (Icc a b) := by
    unfold oscH'
    fun_prop (disch := exact fun t ht => pow_ne_zero _ (hne t ht))
  have hcv : ContinuousOn v (Icc a b) := hch.inv₀ hh0
  have hcv' : ContinuousOn v' (Icc a b) :=
    hch'.neg.div (hch.pow 2) (fun t ht => pow_ne_zero _ (hh0 t ht))
  have hcw : ContinuousOn w (Icc a b) := by
    change ContinuousOn (fun s => s ^ 2 * v s) _
    exact ContinuousOn.mul (f := fun s : ℝ => s ^ 2) (g := v) (continuousOn_id.pow 2) hcv
  have hcw' : ContinuousOn w' (Icc a b) := by
    have h1 : ContinuousOn (fun s : ℝ => 2 * s * v s) (Icc a b) :=
      ContinuousOn.mul (f := fun s : ℝ => 2 * s) (g := v) (continuousOn_id.const_mul 2) hcv
    have h2 : ContinuousOn (fun s : ℝ => s ^ 2 * v' s) (Icc a b) :=
      ContinuousOn.mul (f := fun s : ℝ => s ^ 2) (g := v') (continuousOn_id.pow 2) hcv'
    exact h1.add h2
  have hcE : ContinuousOn (fun t => eC (F t)) (Icc a b) := continuous_eC.comp_continuousOn hcF
  have hint1 : IntervalIntegrable (fun t => eC (F t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcE.integrableOn_Icc
  have hint2 : IntervalIntegrable (fun t => ((w' t : ℝ) : ℂ) * eC (F t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (Complex.continuous_ofReal.comp_continuousOn hcw').mul hcE |>.integrableOn_Icc
  -- the antiderivative
  have hG : ∀ t ∈ uIcc a b, HasDerivAt (fun s => ((w s : ℝ) : ℂ) * eC (F s))
      ((((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) t := by
    intro t ht
    rw [hu] at ht
    have h1 := (hw t ht).ofReal_comp.mul (eC_hasDerivAt (hFd t ht))
    convert h1 using 1
    have hwF : (w t : ℝ) * (-(oscH k A B t) / t ^ 2) = -1 := by
      have := hh0 t ht
      have := hne t ht
      simp only [w, v]
      field_simp
    have hwF' : ((w t : ℝ) : ℂ) * (((-(oscH k A B t) / t ^ 2 : ℝ)) : ℂ) = -1 := by
      exact_mod_cast hwF
    linear_combination (-(2 * π * Complex.I * eC (F t))) * hwF'
  have hint3 : IntervalIntegrable
      (fun t => (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) volume a b := by
    have : (fun t => (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) =
        fun t => ((w' t : ℝ) : ℂ) * eC (F t) - (2 * π * Complex.I) * eC (F t) := by
      ext t; ring
    rw [this]
    exact hint2.sub (hint1.const_mul _)
  have hftc := integral_eq_sub_of_hasDerivAt hG hint3
  have hsplit : ∫ t in a..b, (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t) =
      (∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)) -
        (2 * π * Complex.I) * ∫ t in a..b, eC (F t) := by
    have : (fun t => (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) =
        fun t => ((w' t : ℝ) : ℂ) * eC (F t) - (2 * π * Complex.I) * eC (F t) := by
      ext t; ring
    rw [this, integral_sub hint2 (hint1.const_mul _), intervalIntegral.integral_const_mul]
  -- bounds
  have hvb : ∀ t ∈ Icc a b, |v t| ≤ T⁻¹ := fun t ht => by
    simp only [v]
    rw [abs_inv]
    exact inv_anti₀ hT (hh t ht)
  have htb : ∀ t ∈ Icc a b, t ≤ 2 * P := fun t ht => ht.2.trans hb
  have hwb : ∀ t ∈ Icc a b, |w t| ≤ 4 * P ^ 2 * T⁻¹ := by
    intro t ht
    simp only [w]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have h0 : t ^ 2 ≤ 4 * P ^ 2 := by nlinarith [htb t ht, (hpos t ht).le]
    calc t ^ 2 * |v t| ≤ (4 * P ^ 2) * T⁻¹ :=
          mul_le_mul h0 (hvb t ht) (abs_nonneg _) (by positivity)
      _ = _ := rfl
  -- the sign of `v'`
  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ Icc a b, |v' t| = σ * v' t := by
    have hv'eq : ∀ t ∈ Icc a b, v' t = ((k + 1) * k * B) *
        (1 / (t ^ (k + 1) * (oscH k A B t) ^ 2)) := by
      intro t ht
      have := hne t ht
      have := hh0 t ht
      simp only [v', oscH']
      field_simp
    have hpp : ∀ t ∈ Icc a b, 0 ≤ 1 / (t ^ (k + 1) * (oscH k A B t) ^ 2) := fun t ht => by
      have := (hpos t ht).le
      positivity
    by_cases hB : 0 ≤ B
    · refine ⟨1, by simp, fun t ht => ?_⟩
      rw [one_mul, abs_of_nonneg]
      rw [hv'eq t ht]
      exact mul_nonneg (by positivity) (hpp t ht)
    · refine ⟨-1, by simp, fun t ht => ?_⟩
      rw [neg_one_mul, abs_of_nonpos]
      rw [hv'eq t ht]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 hB).le) (hpp t ht)
  have hint_abs : IntervalIntegrable (fun t => |v' t|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcv'.abs.integrableOn_Icc
  have hint_v' : IntervalIntegrable v' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcv'.integrableOn_Icc
  have hvv : ∫ t in a..b, v' t = v b - v a :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hv t (hu ▸ ht)) hint_v'
  have hvab : |v b - v a| ≤ 2 * T⁻¹ := by
    have h1 := hvb b ⟨hab, le_rfl⟩
    have h2 := hvb a ⟨le_rfl, hab⟩
    calc |v b - v a| ≤ |v b| + |v a| := abs_sub _ _
      _ ≤ 2 * T⁻¹ := by linarith
  have hiabs : ∫ t in a..b, |v' t| ≤ 2 * T⁻¹ := by
    have : ∫ t in a..b, |v' t| = σ * ∫ t in a..b, v' t := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr (fun t ht => hσv t (hu ▸ ht))
    rw [this, hvv]
    calc σ * (v b - v a) ≤ |σ * (v b - v a)| := le_abs_self _
      _ = |v b - v a| := by rw [abs_mul, hσ, one_mul]
      _ ≤ _ := hvab
  -- bound on ∫ w' e(F)
  have hJ : ‖∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)‖ ≤ 12 * P ^ 2 * T⁻¹ := by
    have hg : IntervalIntegrable (fun t => 4 * P * T⁻¹ + 4 * P ^ 2 * |v' t|) volume a b :=
      (intervalIntegrable_const).add (hint_abs.const_mul _)
    refine (norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall ?_) hg).trans ?_
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, norm_eC, mul_one, Real.norm_eq_abs]
      have hv1 := hvb t ht'
      have hv2 := hσv t ht'
      have ht0 := (hpos t ht').le
      have ht2 := htb t ht'
      have h3 : t ^ 2 ≤ 4 * P ^ 2 := by nlinarith
      calc |w' t| ≤ |2 * t * v t| + |t ^ 2 * v' t| := abs_add_le _ _
        _ = 2 * t * |v t| + t ^ 2 * |v' t| := by
          rw [abs_mul (2 * t), abs_mul (t ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t),
            abs_of_nonneg (sq_nonneg t)]
        _ ≤ 4 * P * T⁻¹ + 4 * P ^ 2 * |v' t| := by
          have e1 : 2 * t * |v t| ≤ 4 * P * T⁻¹ :=
            mul_le_mul (by linarith) hv1 (abs_nonneg _) (by positivity)
          have e2 : t ^ 2 * |v' t| ≤ 4 * P ^ 2 * |v' t| :=
            mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          linarith
    · rw [integral_add (intervalIntegrable_const) (hint_abs.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      have hba : b - a ≤ P := by linarith
      have hTi : 0 < T⁻¹ := inv_pos.2 hT
      have e1 : (b - a) * (4 * P * T⁻¹) ≤ P * (4 * P * T⁻¹) :=
        mul_le_mul_of_nonneg_right hba (by positivity)
      have e2 : 4 * P ^ 2 * ∫ t in a..b, |v' t| ≤ 4 * P ^ 2 * (2 * T⁻¹) :=
        mul_le_mul_of_nonneg_left hiabs (by positivity)
      nlinarith
  -- conclude
  have hE : (2 * π * Complex.I) * ∫ t in a..b, eC (F t) =
      (∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)) -
        ((((w b : ℝ) : ℂ) * eC (F b)) - (((w a : ℝ) : ℂ) * eC (F a))) := by
    rw [← hftc, hsplit]; ring
  have hnorm : 2 * π * ‖∫ t in a..b, eC (F t)‖ ≤ 20 * (P ^ 2 * T⁻¹) := by
    have h1 : ‖(2 * π * Complex.I) * ∫ t in a..b, eC (F t)‖ =
        2 * π * ‖∫ t in a..b, eC (F t)‖ := by
      rw [norm_mul]
      congr 1
      rw [norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos]
    rw [← h1, hE]
    have hGb : ‖((w b : ℝ) : ℂ) * eC (F b)‖ ≤ 4 * P ^ 2 * T⁻¹ := by
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hwb b ⟨hab, le_rfl⟩
    have hGa : ‖((w a : ℝ) : ℂ) * eC (F a)‖ ≤ 4 * P ^ 2 * T⁻¹ := by
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hwb a ⟨le_rfl, hab⟩
    calc _ ≤ ‖∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)‖ +
          ‖((w b : ℝ) : ℂ) * eC (F b) - ((w a : ℝ) : ℂ) * eC (F a)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := norm_sub_le (((w b : ℝ) : ℂ) * eC (F b)) (((w a : ℝ) : ℂ) * eC (F a))
        nlinarith
  have hX : 0 ≤ P ^ 2 * T⁻¹ := by positivity
  have hpi : 3 < π := Real.pi_gt_three
  have hnn := norm_nonneg (∫ t in a..b, eC (F t))
  rw [div_eq_mul_inv]
  nlinarith

/-! ### Lower bound for increments of a function with derivative of one sign -/

lemma mul_sub_le_abs_sub {g g' : ℝ → ℝ} {a b μ : ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hs : (∀ t ∈ Icc a b, μ ≤ g' t) ∨ (∀ t ∈ Icc a b, g' t ≤ -μ)) {s t : ℝ}
    (hs' : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : t ≤ s) :
    μ * (s - t) ≤ |g s - g t| := by
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  rcases hs with hs | hs
  · have hmono : MonotoneOn (fun x => g x - μ * x) (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun x => g' x - μ * 1)
        ?_ ?_ ?_
      · intro x hx
        exact ((hg x hx).sub (hasDerivAt_id x |>.const_mul μ)).continuousAt.continuousWithinAt
      · intro x hx
        rw [hint] at hx
        exact ((hg x (Ioo_subset_Icc_self hx)).sub
          ((hasDerivAt_id x).const_mul μ)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have := hs x (Ioo_subset_Icc_self hx)
        simp only [mul_one]; linarith
    have := hmono ht hs' hst
    simp only at this
    have h2 := le_abs_self (g s - g t)
    nlinarith
  · have hmono : MonotoneOn (fun x => -g x - μ * x) (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (f' := fun x => -g' x - μ * 1) ?_ ?_ ?_
      · intro x hx
        exact ((hg x hx).neg.sub (hasDerivAt_id x |>.const_mul μ)).continuousAt.continuousWithinAt
      · intro x hx
        rw [hint] at hx
        exact ((hg x (Ioo_subset_Icc_self hx)).neg.sub
          ((hasDerivAt_id x).const_mul μ)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have := hs x (Ioo_subset_Icc_self hx)
        simp only [mul_one]; linarith
    have := hmono ht hs' hst
    simp only at this
    have h2 := neg_le_abs (g s - g t)
    nlinarith

/-! ### Numerical facts about the interval -/

lemma osc_one_lt {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) : 1 < P :=
  (Real.log_pos_iff hP0.le).1 (by linarith)

lemma osc_pow_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {k : ℕ}
    (hk : (k : ℝ) ≤ Real.log P ^ (99 : ℝ)) {t : ℝ} (ht0 : P ≤ t)
    (ht : t ≤ P + P / Real.log P ^ (100 : ℝ)) : t ^ k ≤ 2 * P ^ k := by
  have hL0 : 0 < Real.log P := by linarith
  have h99 : 0 < Real.log P ^ (99 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hD : Real.log P ^ (100 : ℝ) = Real.log P ^ (99 : ℝ) * Real.log P := by
    rw [← Real.rpow_add_one hL0.ne']; norm_num
  have hx : (k : ℝ) * (1 / Real.log P ^ (100 : ℝ)) ≤ 1 / 4 := by
    rw [hD, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hx0 : 0 ≤ 1 / Real.log P ^ (100 : ℝ) := by positivity
  have h1 : t ≤ P * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
    have : P * (1 + 1 / Real.log P ^ (100 : ℝ)) = P + P / Real.log P ^ (100 : ℝ) := by ring
    linarith
  have h2 : t ^ k ≤ (P * (1 + 1 / Real.log P ^ (100 : ℝ))) ^ k :=
    pow_le_pow_left₀ (by linarith) h1 k
  have h3 : (1 + 1 / Real.log P ^ (100 : ℝ)) ^ k ≤ 2 := by
    calc (1 + 1 / Real.log P ^ (100 : ℝ)) ^ k
        ≤ (Real.exp (1 / Real.log P ^ (100 : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / Real.log P ^ (100 : ℝ))]) k
      _ = Real.exp ((k : ℝ) * (1 / Real.log P ^ (100 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 hx
      _ ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
        linarith [show (1 : ℝ) / (1 - 1 / 4) ≤ 2 by norm_num]
  calc t ^ k ≤ (P * (1 + 1 / Real.log P ^ (100 : ℝ))) ^ k := h2
    _ = P ^ k * (1 + 1 / Real.log P ^ (100 : ℝ)) ^ k := mul_pow _ _ _
    _ ≤ P ^ k * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * P ^ k := mul_comm _ _

/-! ### The integrand is continuous -/

lemma osc_integrable (k : ℕ) (A B : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t => eC (A / t + B / t ^ (k + 1))) volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  have hF : ContinuousOn (fun t : ℝ => A / t + B / t ^ (k + 1)) (uIcc x y) := by
    intro t ht
    have : 0 < t := lt_of_lt_of_le (lt_min hx hy) ht.1
    exact (hasDerivAt_oscF k A B this.ne').continuousAt.continuousWithinAt
  exact continuous_eC.comp_continuousOn hF

/-! ### Cutting out the stationary region -/

/-- If `|h'| ≥ μ` with a fixed sign, the set where `|h| < T` has length `≤ 4 T / μ`; the rest is
handled by `osc_U`. -/
lemma osc_cut {P a b : ℝ} (hP : 1 ≤ P) (haP : P ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * P)
    (k : ℕ) (A B T μ : ℝ) (hT : 0 < T) (hμ : 0 < μ)
    (hsign : (∀ t ∈ Icc a b, μ ≤ oscH' k B t) ∨ (∀ t ∈ Icc a b, oscH' k B t ≤ -μ)) :
    ‖∫ t in a..b, eC (A / t + B / t ^ (k + 1))‖ ≤ 16 * P ^ 2 / T + 4 * T / μ := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => by linarith [ht.1]
  have hX : 0 ≤ 8 * P ^ 2 / T := by positivity
  have hY : 0 ≤ 4 * T / μ := by positivity
  by_cases hex : ∃ c ∈ Icc a b, |oscH k A B c| < T
  · obtain ⟨c, hc, hcT⟩ := hex
    have hd : ∀ t ∈ Icc a b, HasDerivAt (oscH k A B) (oscH' k B t) t := fun t ht =>
      hasDerivAt_oscH k A B (hpos t ht).ne'
    set r := 2 * T / μ with hr
    have hr0 : 0 < r := by positivity
    have hμr : μ * r = 2 * T := by rw [hr]; field_simp
    have hlow : ∀ t ∈ Icc a b, t ≤ c - r → T ≤ |oscH k A B t| := by
      intro t ht htc
      have h1 := mul_sub_le_abs_sub hd hsign hc ht (by linarith : t ≤ c)
      have h2 : μ * r ≤ μ * (c - t) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      have h3 := abs_sub (oscH k A B c) (oscH k A B t)
      linarith
    have hhigh : ∀ t ∈ Icc a b, c + r ≤ t → T ≤ |oscH k A B t| := by
      intro t ht htc
      have h1 := mul_sub_le_abs_sub hd hsign ht hc (by linarith : c ≤ t)
      have h2 : μ * r ≤ μ * (t - c) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      have h3 := abs_sub (oscH k A B t) (oscH k A B c)
      linarith
    obtain ⟨α, haα, hαc, hcα, hL⟩ : ∃ α, a ≤ α ∧ α ≤ c ∧ c - r ≤ α ∧
        ‖∫ t in a..α, eC (A / t + B / t ^ (k + 1))‖ ≤ 8 * P ^ 2 / T := by
      by_cases hca : c - r ≤ a
      · exact ⟨a, le_rfl, hc.1, hca, by simp [hX]⟩
      · rw [not_le] at hca
        refine ⟨c - r, hca.le, by linarith, le_rfl, ?_⟩
        refine osc_U hP haP hca.le (by linarith [hc.2]) k A B T hT (fun t ht => hlow t ?_ ht.2)
        exact ⟨ht.1, by linarith [ht.2, hc.2]⟩
    obtain ⟨β, hcβ, hβb, hβc, hR⟩ : ∃ β, c ≤ β ∧ β ≤ b ∧ β ≤ c + r ∧
        ‖∫ t in β..b, eC (A / t + B / t ^ (k + 1))‖ ≤ 8 * P ^ 2 / T := by
      by_cases hcb : b ≤ c + r
      · exact ⟨b, hc.2, le_rfl, hcb, by simp [hX]⟩
      · rw [not_le] at hcb
        refine ⟨c + r, by linarith, hcb.le, le_rfl, ?_⟩
        refine osc_U hP (by linarith [hc.1]) hcb.le hb k A B T hT (fun t ht => hhigh t ?_ ht.1)
        exact ⟨by linarith [ht.1, hc.1], ht.2⟩
    have hmid : ‖∫ t in α..β, eC (A / t + B / t ^ (k + 1))‖ ≤ 4 * T / μ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => eC (A / t + B / t ^ (k + 1))) (a := α) (b := β) (C := 1)
        (fun x _ => (norm_eC _).le)
      rw [abs_of_nonneg (by linarith)] at this
      have e : 4 * T / μ = 2 * r := by rw [hr]; ring
      rw [e]
      linarith
    have hαI : α ∈ Icc a b := ⟨haα, hαc.trans hc.2⟩
    have hβI : β ∈ Icc a b := ⟨hc.1.trans hcβ, hβb⟩
    have hii : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        IntervalIntegrable (fun t => eC (A / t + B / t ^ (k + 1))) volume x y :=
      fun x hx y hy => osc_integrable k A B (hpos x hx) (hpos y hy)
    have hsplit : ∫ t in a..b, eC (A / t + B / t ^ (k + 1)) =
        ((∫ t in a..α, eC (A / t + B / t ^ (k + 1))) +
          ∫ t in α..β, eC (A / t + B / t ^ (k + 1))) +
          ∫ t in β..b, eC (A / t + B / t ^ (k + 1)) := by
      rw [integral_add_adjacent_intervals (hii a ⟨le_rfl, hab⟩ α hαI) (hii α hαI β hβI),
        integral_add_adjacent_intervals
          ((hii a ⟨le_rfl, hab⟩ α hαI).trans (hii α hαI β hβI)) (hii β hβI b ⟨hab, le_rfl⟩)]
    rw [hsplit]
    calc _ ≤ ‖(∫ t in a..α, eC (A / t + B / t ^ (k + 1))) +
          ∫ t in α..β, eC (A / t + B / t ^ (k + 1))‖ +
          ‖∫ t in β..b, eC (A / t + B / t ^ (k + 1))‖ := norm_add_le _ _
      _ ≤ (‖∫ t in a..α, eC (A / t + B / t ^ (k + 1))‖ +
          ‖∫ t in α..β, eC (A / t + B / t ^ (k + 1))‖) +
          ‖∫ t in β..b, eC (A / t + B / t ^ (k + 1))‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ 16 * P ^ 2 / T + 4 * T / μ := by
        have : 16 * P ^ 2 / T = 8 * P ^ 2 / T + 8 * P ^ 2 / T := by ring
        linarith
  · push Not at hex
    have := osc_U hP haP hab hb k A B T hT (fun t ht => hex t ht)
    have e : 16 * P ^ 2 / T = 8 * P ^ 2 / T + 8 * P ^ 2 / T := by ring
    linarith

end Singmaster
