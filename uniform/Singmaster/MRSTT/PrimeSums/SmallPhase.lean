-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs
import Singmaster.MRSTT.PNT

/-!
# The Λ-weighted sum for small phase

MRSTT, proof of Proposition 1.12 (i), case `F ≤ log^{CA} P`: summation by parts against `ψ` and
the prime number theorem with classical error term.
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta Real

/-- The derivative of the phase `N / t + M / t ^ j`. -/
noncomputable def small_dphase (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  -(N / t ^ 2) - M * (j * t ^ (j - 1)) / (t ^ j) ^ 2

theorem small_hasDerivAt_phase (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phaseF N M j) (small_dphase N M j t) t := by
  have h1 : HasDerivAt (fun t : ℝ => N * t⁻¹) (N * (-(t ^ 2)⁻¹)) t := by
    simpa using (hasDerivAt_inv ht.ne').const_mul N
  have h2 : HasDerivAt (fun t : ℝ => M * (t ^ j)⁻¹)
      (M * (-(↑j * t ^ (j - 1)) / (t ^ j) ^ 2)) t :=
    ((hasDerivAt_pow j t).inv (pow_ne_zero _ ht.ne')).const_mul M
  convert h1.add h2 using 1
  · ext s; simp [phaseF, div_eq_mul_inv]
  · simp only [small_dphase]; ring

theorem small_hasDerivAt_eC (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => eC (phaseF N M j s))
      (2 * π * Complex.I * (small_dphase N M j t : ℂ) * eC (phaseF N M j t)) t := by
  have h := ((small_hasDerivAt_phase N M j ht).ofReal_comp.const_mul
    (2 * π * Complex.I)).cexp
  have h' : HasDerivAt (fun s : ℝ => eC (phaseF N M j s)) _ t := h
  refine h'.congr_deriv ?_
  have : eC (phaseF N M j t) = Complex.exp (2 * π * Complex.I * (phaseF N M j t : ℂ)) := rfl
  rw [this]; ring

theorem small_abs_dphase_le (N M : ℝ) {j : ℕ} (hj : 1 ≤ j) {P t : ℝ} (hP : 0 < P) (ht : P ≤ t) :
    |small_dphase N M j t| ≤ j * sizeF P N M j / P := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have ht0 : 0 < t := hP.trans_le ht
  have e : small_dphase N M (i + 1) t = -(N / t ^ 2) - M * (i + 1) / t ^ (i + 2) := by
    have h3 : (t ^ (i + 1)) ^ 2 = t ^ i * t ^ (i + 2) := by ring
    simp only [small_dphase, Nat.add_sub_cancel]
    rw [h3, show M * (((i + 1 : ℕ) : ℝ) * t ^ i) = t ^ i * (M * (i + 1)) by push_cast; ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ht0.ne')]
  rw [e]
  have h1 : |N| / t ^ 2 ≤ (i + 1 : ℝ) * (|N| / P) / P := by
    have : |N| / t ^ 2 ≤ |N| / P ^ 2 := by gcongr
    refine this.trans ?_
    have h5 : |N| / P ^ 2 = (|N| / P) / P := by field_simp
    rw [h5]
    refine div_le_div_of_nonneg_right ?_ hP.le
    exact le_mul_of_one_le_left (by positivity) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have h2 : |M| * (i + 1) / t ^ (i + 2) ≤ (i + 1 : ℝ) * (|M| / P ^ (i + 1)) / P := by
    have : |M| * (i + 1) / t ^ (i + 2) ≤ |M| * (i + 1) / P ^ (i + 2) := by gcongr
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : (((i + 1 : ℕ) : ℝ)) = (i + 1 : ℝ) := by push_cast; ring
  calc |-(N / t ^ 2) - M * (i + 1) / t ^ (i + 2)|
      ≤ |-(N / t ^ 2)| + |M * (i + 1) / t ^ (i + 2)| := abs_sub _ _
    _ = |N| / t ^ 2 + |M| * (i + 1) / t ^ (i + 2) := by
        rw [abs_neg, abs_div, abs_div, abs_mul, abs_of_pos (pow_pos ht0 2),
          abs_of_pos (pow_pos ht0 (i + 2)), abs_of_pos (by positivity : (0 : ℝ) < i + 1)]
    _ ≤ (i + 1 : ℝ) * (|N| / P) / P + (i + 1 : ℝ) * (|M| / P ^ (i + 1)) / P := add_le_add h1 h2
    _ = ((i + 1 : ℕ) : ℝ) * sizeF P N M (i + 1) / P := by
        rw [sizeF, h3]; ring

/-- The derivative of `t ↦ e(phase t)`. -/
noncomputable def small_dG (N M : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  2 * π * Complex.I * (small_dphase N M j t : ℂ) * eC (phaseF N M j t)

theorem small_continuousOn_dG (N M : ℝ) (j : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (small_dG N M j) (Set.Icc a b) := by
  have h1 : ContinuousOn (small_dphase N M j) (Set.Icc a b) := by
    unfold small_dphase
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_).neg
      exact pow_ne_zero _ (ha.trans_le ht.1).ne'
    · have hf : ContinuousOn (fun t : ℝ => M * (j * t ^ (j - 1))) (Set.Icc a b) := by fun_prop
      have hg : ContinuousOn (fun t : ℝ => (t ^ j) ^ 2) (Set.Icc a b) := by fun_prop
      refine hf.div hg fun t ht => ?_
      change (t ^ j) ^ 2 ≠ 0
      exact pow_ne_zero _ (pow_ne_zero _ (ha.trans_le ht.1).ne')
  have h2 : ContinuousOn (fun t => eC (phaseF N M j t)) (Set.Icc a b) := by
    have : ContinuousOn (phaseF N M j) (Set.Icc a b) := by
      unfold phaseF
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
      · exact continuousOn_const.div (continuousOn_id.pow j) fun t ht =>
          pow_ne_zero _ (ha.trans_le ht.1).ne'
    unfold eC
    fun_prop
  unfold small_dG
  exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1)).mul h2

theorem small_diff (N M : ℝ) (j : ℕ) {P b : ℝ} (hP : 0 < P) (hb : P ≤ b) :
    ∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, eC (phaseF N M j k) * ((Λ k : ℝ) : ℂ) -
      ∫ t in P..b, eC (phaseF N M j t) =
    eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ) -
      eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ) -
      ∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ) := by
  set G : ℝ → ℂ := fun t => eC (phaseF N M j t) with hG
  have hd : ∀ t ∈ Set.Icc P b, HasDerivAt G (small_dG N M j t) t := fun t ht =>
    small_hasDerivAt_eC N M j (hP.trans_le ht.1)
  have hcont := small_continuousOn_dG N M j (b := b) hP
  have hint : MeasureTheory.IntegrableOn (deriv G) (Set.Icc P b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => ((Λ k : ℝ) : ℂ)) hP.le hb
    (fun t ht => (hd t ht).differentiableAt) hint
  have hψ : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, ((Λ k : ℝ) : ℂ) = ((Chebyshev.psi t : ℝ) : ℂ) := by
    intro t
    rw [Chebyshev.psi_eq_sum_Icc]
    push_cast
    rfl
  simp only [hψ] at hA
  have hI : ∫ t in Set.Ioc P b, deriv G t * ((Chebyshev.psi t : ℝ) : ℂ) =
      ∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hb]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hd t (Set.Ioc_subset_Icc_self ht)).deriv]
  rw [hI] at hA
  have hcu : ContinuousOn (small_dG N M j) (Set.uIcc P b) := by
    rwa [Set.uIcc_of_le hb]
  have hψint : IntervalIntegrable (fun t : ℝ => ((Chebyshev.psi t : ℝ) : ℂ))
      MeasureTheory.volume P b := by
    have : IntervalIntegrable Chebyshev.psi MeasureTheory.volume P b :=
      Chebyshev.psi_mono.intervalIntegrable
    rw [intervalIntegrable_iff] at this ⊢
    exact this.ofReal
  have hi1 : IntervalIntegrable (fun t : ℝ => small_dG N M j t * ((Chebyshev.psi t : ℝ) : ℂ))
      MeasureTheory.volume P b := hψint.continuousOn_mul hcu
  have hid : ContinuousOn (fun t : ℝ => (t : ℂ)) (Set.uIcc P b) := by fun_prop
  have hi2 : IntervalIntegrable (fun t : ℝ => small_dG N M j t * (t : ℂ))
      MeasureTheory.volume P b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hcu.mul hid
  -- integration by parts for the main term
  have hH : ∀ t ∈ Set.uIcc P b, HasDerivAt (fun s : ℝ => (s : ℂ) * G s)
      (1 * G t + (t : ℂ) * small_dG N M j t) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact (hasDerivAt_id' t).ofReal_comp.mul (hd t ht)
  have hGc : ContinuousOn G (Set.uIcc P b) := by
    rw [Set.uIcc_of_le hb]
    intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  have hi3 : IntervalIntegrable (fun t : ℝ => 1 * G t + (t : ℂ) * small_dG N M j t)
      MeasureTheory.volume P b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_const.mul hGc).add (hid.mul hcu)
  have hP1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hi3
  rw [intervalIntegral.integral_add (hGc.intervalIntegrable.const_mul 1)
    (hid.intervalIntegrable.mul_continuousOn hcu)] at hP1
  have hsub : ∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ) =
      (∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t : ℝ) : ℂ)) -
        ∫ t in P..b, (t : ℂ) * small_dG N M j t := by
    rw [← intervalIntegral.integral_sub hi1 (by simpa only [mul_comm] using hi2)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring
  rw [hsub]
  simp only [one_mul] at hP1
  have hGint : intervalIntegral G P b MeasureTheory.volume = ∫ t in P..b, G t := rfl
  rw [hGint]
  push_cast
  linear_combination hA - hP1

theorem small_norm_dG (N M : ℝ) (j : ℕ) (t : ℝ) :
    ‖small_dG N M j t‖ = 2 * π * |small_dphase N M j t| := by
  unfold small_dG
  rw [norm_mul, norm_eC, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  simp [abs_of_pos Real.pi_pos]

theorem small_norm_Icc_sub_Ioc (f : ℕ → ℂ) (P : ℝ) (B : ℕ) :
    ‖∑ n ∈ Finset.Icc ⌈P⌉₊ B, f n - ∑ n ∈ Finset.Ioc ⌊P⌋₊ B, f n‖ ≤ ‖f ⌊P⌋₊‖ := by
  have hsub : Finset.Ioc ⌊P⌋₊ B ⊆ Finset.Icc ⌈P⌉₊ B := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_Icc]
    refine ⟨?_, hk.2⟩
    have := Nat.ceil_le_floor_add_one P
    omega
  have hs := Finset.sum_sdiff hsub (f := f)
  have : ∑ n ∈ Finset.Icc ⌈P⌉₊ B, f n - ∑ n ∈ Finset.Ioc ⌊P⌋₊ B, f n =
      ∑ n ∈ Finset.Icc ⌈P⌉₊ B \ Finset.Ioc ⌊P⌋₊ B, f n := by
    rw [← hs]; ring
  rw [this]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc ⌈P⌉₊ B \ Finset.Ioc ⌊P⌋₊ B, ‖f n‖ ≤ ∑ n ∈ {⌊P⌋₊}, ‖f n‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc] at hk
        rw [Finset.mem_singleton]
        have := Nat.floor_le_ceil P
        omega
    _ = ‖f ⌊P⌋₊‖ := Finset.sum_singleton _ _

theorem smallF (T A : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∃ C P₁ : ℝ, 0 ≤ C ∧ ∀ (P N M : ℝ) (j : ℕ), P₁ ≤ P → 1 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) → sizeF P N M j ≤ Real.log P ^ T →
      ‖winSum P N M j Λ - phaseInt P N M j‖ ≤ C * P / Real.log P ^ A := by
  obtain ⟨Cψ, hCψ⟩ := abs_psi_sub_self_le (A := A + T) (by linarith)
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (A + 1) one_pos).bound one_pos)
  refine ⟨1 + 4 * |Cψ| + 4 * π * |Cψ|, max 3 P₀, by positivity, fun P N M j hP hj hjl hF => ?_⟩
  have hP3 : 3 ≤ P := (le_max_left _ _).trans hP
  have hP0 : 0 < P := by linarith
  set ℓ := Real.log P with hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le hP0]
    exact Real.exp_one_lt_d9.le.trans (by norm_num; linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hlogP : ℓ ^ (A + 1) ≤ P := by
    have := hP₀ P ((le_max_right _ _).trans hP)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hℓ0.le _), one_mul, Real.rpow_one,
      Real.norm_of_nonneg hP0.le] at this
  have hLdef : winLen P = P / ℓ ^ (100 : ℝ) := rfl
  have hℓ100 : 1 ≤ ℓ ^ (100 : ℝ) := Real.one_le_rpow hℓ1 (by norm_num)
  have hL0 : 0 ≤ winLen P := winLen_nonneg (by linarith)
  have hLP : winLen P ≤ P := by
    rw [hLdef]; exact div_le_self hP0.le hℓ100
  set b := P + winLen P with hbdef
  have hPb : P ≤ b := by linarith
  have hb2 : b ≤ 2 * P := by linarith
  -- PNT bound on the window
  have hψ : ∀ x ∈ Set.Icc P b, |Chebyshev.psi x - x| ≤ 2 * |Cψ| * P / ℓ ^ (A + T) := by
    intro x hx
    have hx2 : 2 ≤ x := by linarith [hx.1]
    have h1 := hCψ x hx2
    have hlx : ℓ ≤ Real.log x := Real.log_le_log hP0 hx.1
    have hlA : ℓ ^ (A + T) ≤ Real.log x ^ (A + T) := Real.rpow_le_rpow hℓ0.le hlx (by linarith)
    have hlA0 : 0 < ℓ ^ (A + T) := Real.rpow_pos_of_pos hℓ0 _
    calc |Chebyshev.psi x - x| ≤ Cψ * x / Real.log x ^ (A + T) := h1
      _ ≤ |Cψ| * x / Real.log x ^ (A + T) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
            (Real.rpow_nonneg (by linarith [hx.1, Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]) _)
      _ ≤ |Cψ| * x / ℓ ^ (A + T) := by
          apply div_le_div_of_nonneg_left (by positivity) hlA0 hlA
      _ ≤ 2 * |Cψ| * P / ℓ ^ (A + T) := by
          exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg Cψ, hx.2, hb2]) hlA0.le
  have hℓA0 : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 _
  have hℓT0 : 0 < ℓ ^ T := Real.rpow_pos_of_pos hℓ0 _
  have hℓ100' : 0 < ℓ ^ (100 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hsplit : ℓ ^ (A + T) = ℓ ^ A * ℓ ^ T := Real.rpow_add hℓ0 _ _
  have hℓA : ℓ ^ A ≤ ℓ ^ (A + T) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hF0 : 0 ≤ sizeF P N M j := by unfold sizeF; positivity
  set B := 2 * |Cψ| * P / ℓ ^ (A + T) with hBdef
  have hB : B ≤ 2 * |Cψ| * P / ℓ ^ A :=
    div_le_div_of_nonneg_left (by positivity) hℓA0 hℓA
  have hB0 : 0 ≤ B := by positivity
  have hbd1 : ‖eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ)‖ ≤ B := by
    rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hψ b ⟨hPb, le_rfl⟩
  have hbd2 : ‖eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ)‖ ≤ B := by
    rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hψ P ⟨le_rfl, hPb⟩
  have hint : ‖∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ)‖ ≤
      (2 * π * (j * sizeF P N M j / P) * B) * |b - P| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
    rw [Set.uIoc_of_le hPb] at ht
    rw [norm_mul, small_norm_dG, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (small_abs_dphase_le N M hj hP0 ht.1.le) (by positivity)) (hψ t ⟨ht.1.le, ht.2⟩)
      (abs_nonneg _) (by positivity)
  have hjF : (j : ℝ) * sizeF P N M j ≤ ℓ ^ (100 : ℝ) * ℓ ^ T := by
    have h1 : (j : ℝ) ≤ ℓ ^ (100 : ℝ) :=
      hjl.trans (Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num))
    exact mul_le_mul h1 hF hF0 hℓ100'.le
  have hint2 : (2 * π * (j * sizeF P N M j / P) * B) * |b - P| ≤
      4 * π * |Cψ| * P / ℓ ^ A := by
    have hbP : |b - P| = P / ℓ ^ (100 : ℝ) := by
      rw [abs_of_nonneg (by linarith), hbdef, add_sub_cancel_left, hLdef]
    rw [hbP, hBdef]
    have e : 2 * π * (↑j * sizeF P N M j / P) * (2 * |Cψ| * P / ℓ ^ (A + T)) *
        (P / ℓ ^ (100 : ℝ)) =
        4 * π * |Cψ| * ((j : ℝ) * sizeF P N M j) * P / (ℓ ^ (100 : ℝ) * ℓ ^ (A + T)) := by
      field_simp
      ring
    rw [e, hsplit]
    calc 4 * π * |Cψ| * ((j : ℝ) * sizeF P N M j) * P / (ℓ ^ (100 : ℝ) * (ℓ ^ A * ℓ ^ T))
        ≤ 4 * π * |Cψ| * (ℓ ^ (100 : ℝ) * ℓ ^ T) * P / (ℓ ^ (100 : ℝ) * (ℓ ^ A * ℓ ^ T)) := by
          gcongr
      _ = 4 * π * |Cψ| * P / ℓ ^ A := by field_simp
  have hD := small_diff N M j hP0 hPb
  have hDn : ‖∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, eC (phaseF N M j k) * ((Λ k : ℝ) : ℂ) -
      ∫ t in P..b, eC (phaseF N M j t)‖ ≤ 4 * |Cψ| * P / ℓ ^ A + 4 * π * |Cψ| * P / ℓ ^ A := by
    rw [hD]
    have := norm_sub_le (eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ) -
      eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ))
      (∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ))
    have h2 := norm_sub_le (eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ))
      (eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ))
    have e : 4 * |Cψ| * P / ℓ ^ A = 2 * |Cψ| * P / ℓ ^ A + 2 * |Cψ| * P / ℓ ^ A := by ring
    rw [e]
    linarith
  have hws : winSum P N M j Λ =
      ∑ n ∈ Finset.Icc ⌈P⌉₊ ⌊b⌋₊, eC (phaseF N M j n) * ((Λ n : ℝ) : ℂ) := by
    unfold winSum intWindow
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hend := small_norm_Icc_sub_Ioc (fun n : ℕ => eC (phaseF N M j n) * ((Λ n : ℝ) : ℂ)) P ⌊b⌋₊
  have hend2 : ‖eC (phaseF N M j (⌊P⌋₊ : ℕ)) * ((Λ ⌊P⌋₊ : ℝ) : ℂ)‖ ≤ P / ℓ ^ A := by
    rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
    have h1 : Λ ⌊P⌋₊ ≤ ℓ := by
      refine vonMangoldt_le_log.trans ?_
      refine Real.log_le_log ?_ (Nat.floor_le hP0.le)
      exact_mod_cast Nat.floor_pos.2 (by linarith)
    refine h1.trans ?_
    rw [le_div_iff₀ hℓA0]
    calc ℓ * ℓ ^ A = ℓ ^ (A + 1) := by
          rw [Real.rpow_add hℓ0, Real.rpow_one]; ring
      _ ≤ P := hlogP
  have htot := norm_sub_le_norm_sub_add_norm_sub (winSum P N M j Λ)
    (∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, eC (phaseF N M j k) * ((Λ k : ℝ) : ℂ))
    (phaseInt P N M j)
  have hpi : phaseInt P N M j = ∫ t in P..b, eC (phaseF N M j t) := rfl
  rw [← hws] at hend
  rw [hpi] at htot
  have hfin : (1 + 4 * |Cψ| + 4 * π * |Cψ|) * P / ℓ ^ A =
      P / ℓ ^ A + 4 * |Cψ| * P / ℓ ^ A + 4 * π * |Cψ| * P / ℓ ^ A := by ring
  rw [hfin, hpi]
  linarith

end Singmaster
