-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.OscillatoryIntegral

/-!
# Oscillatory integral bounds for the averages of MRSTT (3.7)

Over `I = [P, P + P / log^100 P]` we bound the averages of `e(M / t ^ j)` and
`e(A / t + M / t ^ j)` (the first derivative test with a weight of
`Singmaster.MRSTT.OscillatoryIntegral`) and show that `e(K / t)` has average close to `1` for
small `K`.
-/

namespace Singmaster

open Set intervalIntegral MeasureTheory
open scoped Real

/-- Average of `g` over `I = [P, P + P / log^100 P]`, in the exact shape of
`PrimeEquidistribution`. -/
noncomputable def Iavg (P : ℝ) (g : ℝ → ℂ) : ℂ :=
  ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), g t

/-! ### Averages over the interval -/

private lemma norm_Iavg_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) (g : ℝ → ℂ) {C : ℝ}
    (h : ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), g t‖ ≤ C) :
    ‖Iavg P g‖ ≤ C * Real.log P ^ (100 : ℝ) / P := by
  have hL0 : 0 < Real.log P := by linarith
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  unfold Iavg
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_div]
  calc Real.log P ^ (100 : ℝ) / P * ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), g t‖
      ≤ Real.log P ^ (100 : ℝ) / P * C := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-! ### The three bounds -/

/-- single frequency: `|M| ≥ P^j log^1000 P`. -/
theorem norm_Iavg_pow_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {j : ℕ} (hj : 1 ≤ j)
    (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) :
    ‖Iavg P (fun t => eC (M / t ^ j))‖ ≤ 16 / Real.log P ^ (900 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hP1 := osc_one_lt hP0 hP
  have hL0 : 0 < Real.log P := by linarith
  have hk : (k : ℝ) ≤ Real.log P ^ (99 : ℝ) := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact this.trans hjL
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hE : 0 < Real.log P ^ (1000 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE9 : 0 < Real.log P ^ (900 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1000 : Real.log P ^ (1000 : ℝ) = Real.log P ^ (900 : ℝ) * Real.log P ^ (100 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hδ : 0 ≤ P / Real.log P ^ (100 : ℝ) := by positivity
  have hδP : P / Real.log P ^ (100 : ℝ) ≤ P := div_le_self hP0.le hD1
  have hTpos : 0 < P * Real.log P ^ (1000 : ℝ) / 2 := by positivity
  refine (norm_Iavg_le hP0 hP _ (C := 8 * P ^ 2 / (P * Real.log P ^ (1000 : ℝ) / 2)) ?_).trans ?_
  · have := osc_U hP1.le le_rfl (by linarith : P ≤ P + P / Real.log P ^ (100 : ℝ))
      (by linarith) k 0 M _ hTpos ?_
    · simpa only [zero_div, zero_add] using this
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hp := osc_pow_le hP0 hP hk ht.1 ht.2
      have htk : 0 < t ^ k := pow_pos ht0 k
      unfold oscH
      rw [zero_add, abs_div, abs_mul, abs_of_pos htk, le_div_iff₀ htk]
      have h1 : (k + 1 : ℝ) = |((k : ℝ) + 1)| := by rw [abs_of_nonneg (by positivity)]
      rw [← h1]
      have h2 : |M| ≤ ((k : ℝ) + 1) * |M| := by
        nlinarith [abs_nonneg M, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h3 : P ^ (k + 1) * Real.log P ^ (1000 : ℝ) ≤ |M| := hM
      have h4 : P * Real.log P ^ (1000 : ℝ) / 2 * t ^ k ≤
          P * Real.log P ^ (1000 : ℝ) / 2 * (2 * P ^ k) :=
        mul_le_mul_of_nonneg_left hp hTpos.le
      have h5 : P * Real.log P ^ (1000 : ℝ) / 2 * (2 * P ^ k) =
          P ^ (k + 1) * Real.log P ^ (1000 : ℝ) := by ring
      linarith
  · have : 8 * P ^ 2 / (P * Real.log P ^ (1000 : ℝ) / 2) * Real.log P ^ (100 : ℝ) / P =
        16 / Real.log P ^ (900 : ℝ) := by
      rw [h1000]; field_simp; ring
    rw [this]

/-- two frequencies, `j ≥ 2`: any `A`, and `|M| ≥ P^j log^1000 P`. -/
theorem norm_Iavg_two_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {j : ℕ} (hj : 2 ≤ j)
    (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) (A : ℝ) {M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) :
    ‖Iavg P (fun t => eC (A / t + M / t ^ j))‖ ≤ 40 / Real.log P ^ (400 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hP1 := osc_one_lt hP0 hP
  have hL0 : 0 < Real.log P := by linarith
  have hjL' : ((k + 1 : ℕ) : ℝ) ≤ Real.log P ^ (99 : ℝ) := hjL
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hE : 0 < Real.log P ^ (1000 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE5 : 0 < Real.log P ^ (500 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE4 : 0 < Real.log P ^ (400 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1000 : Real.log P ^ (1000 : ℝ) = Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h500 : Real.log P ^ (500 : ℝ) = Real.log P ^ (400 : ℝ) * Real.log P ^ (100 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hδ : 0 ≤ P / Real.log P ^ (100 : ℝ) := by positivity
  have hδP : P / Real.log P ^ (100 : ℝ) ≤ P := div_le_self hP0.le hD1
  have hμ : 0 < Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ) := by positivity
  have hT : 0 < P * Real.log P ^ (500 : ℝ) := by positivity
  refine (norm_Iavg_le hP0 hP _ (C := 16 * P ^ 2 / (P * Real.log P ^ (500 : ℝ)) +
    4 * (P * Real.log P ^ (500 : ℝ)) /
      (Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ))) ?_).trans ?_
  · refine osc_cut hP1.le le_rfl (by linarith) (by linarith) k A M _ _ hT hμ ?_
    -- sign of the derivative
    have key : ∀ t ∈ Icc P (P + P / Real.log P ^ (100 : ℝ)),
        Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ) * t ^ (k + 1) ≤
          ((k : ℝ) + 1) * k * |M| := by
      intro t ht
      have hp := osc_pow_le hP0 hP hjL' ht.1 ht.2
      have h2 : (2 : ℝ) ≤ ((k : ℝ) + 1) * k := by nlinarith
      rw [← h1000]
      have h3 : Real.log P ^ (1000 : ℝ) * t ^ (k + 1) ≤
          Real.log P ^ (1000 : ℝ) * (2 * P ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hp hE.le
      nlinarith [abs_nonneg M, pow_pos hP0 (k + 1)]
    rcases le_or_gt 0 M with hM0 | hM0
    · right
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have := key t ht
      rw [abs_of_nonneg hM0] at this
      unfold oscH'
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (pow_pos ht0 _)]
      linarith
    · left
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have := key t ht
      rw [abs_of_neg hM0] at this
      unfold oscH'
      have e : -(((k : ℝ) + 1) * k * M) / t ^ (k + 1) = (((k : ℝ) + 1) * k * -M) / t ^ (k + 1) := by
        ring
      rw [e, le_div_iff₀ (pow_pos ht0 _)]
      linarith
  · have : (16 * P ^ 2 / (P * Real.log P ^ (500 : ℝ)) +
        4 * (P * Real.log P ^ (500 : ℝ)) / (Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ))) *
          Real.log P ^ (100 : ℝ) / P = 20 / Real.log P ^ (400 : ℝ) := by
      rw [h500]; field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) hE4.le

/-- a small frequency leaves the average near `1`. -/
theorem norm_Iavg_sub_one_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) (K : ℝ) :
    ‖Iavg P (fun t => eC (K / t)) - 1‖ ≤ 7 * |K| / P := by
  have hL0 : 0 < Real.log P := by linarith
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hδ : 0 < P / Real.log P ^ (100 : ℝ) := by positivity
  have hcont : ∀ x ∈ Icc P (P + P / Real.log P ^ (100 : ℝ)), 0 < x := fun x hx => by
    linarith [hx.1]
  have hint : IntervalIntegrable (fun t => eC (K / t)) volume P
      (P + P / Real.log P ^ (100 : ℝ)) := by
    have := osc_integrable 0 K 0 (x := P) (y := P + P / Real.log P ^ (100 : ℝ)) hP0
      (by linarith)
    simpa using this
  have h1 : Iavg P (fun t => eC (K / t)) - 1 =
      ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ *
        ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), (eC (K / t) - 1) := by
    unfold Iavg
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    have hne : ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [add_sub_cancel_left, mul_sub]
    rw [Complex.real_smul, mul_one]
    field_simp
  rw [h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => eC (K / t) - 1) (a := P) (b := P + P / Real.log P ^ (100 : ℝ))
    (C := 7 * |K| / P) (by
      intro x hx
      have hx' : P < x := by rw [uIoc_of_le (by linarith)] at hx; exact hx.1
      have hx0 : 0 < x := by linarith
      have h2 : ‖eC (K / x) - 1‖ ≤ 2 * π * |K / x| := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * (K / x))
        have e : eC (K / x) = Complex.exp (Complex.I * ((2 * π * (K / x) : ℝ) : ℂ)) := by
          rw [eC]; push_cast; ring_nf
        rw [e]
        refine this.trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h3 : |K / x| ≤ |K| / P := by
        rw [abs_div, abs_of_pos hx0]
        exact div_le_div_of_nonneg_left (abs_nonneg K) hP0 hx'.le
      have h4 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
      calc ‖eC (K / x) - 1‖ ≤ 2 * π * |K / x| := h2
        _ ≤ 7 * (|K| / P) := by
          apply mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
        _ = 7 * |K| / P := by ring)
  have hb' : ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), (eC (K / t) - 1)‖ ≤
      7 * |K| / P * (P / Real.log P ^ (100 : ℝ)) := by
    have e : P + P / Real.log P ^ (100 : ℝ) - P = P / Real.log P ^ (100 : ℝ) := by ring
    rw [e, abs_of_pos hδ] at hb
    exact hb
  calc (P / Real.log P ^ (100 : ℝ))⁻¹ *
        ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), (eC (K / t) - 1)‖
      ≤ (P / Real.log P ^ (100 : ℝ))⁻¹ * (7 * |K| / P * (P / Real.log P ^ (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = 7 * |K| / P := by field_simp

end Singmaster
