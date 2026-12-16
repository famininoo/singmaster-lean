-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs
import Singmaster.MRSTT.OscillatoryIntegral

/-!
# The oscillatory integral for large phase

MRSTT, proof of Proposition 1.12 (i): if `F = |N| / P + |M| / P ^ j` is large, the integral
`∫_P^{P + L} e(N / t + M / t ^ j) dt` is `≪ P log^{-A} P`.

The first derivative test with a weight and the cutting out of the stationary region
(`Singmaster.MRSTT.OscillatoryIntegral`) are applied to the phase `N / t + M / t ^ (k+1)`, whose
derivative is `-h / t ^ 2`, `h = N + (k+1) M / t ^ k`.
-/

namespace Singmaster

open Set intervalIntegral MeasureTheory
open scoped Real

/-! ### The estimate -/

private lemma osc_core {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {k : ℕ} (hk1 : 1 ≤ k)
    (hjL : ((k + 1 : ℕ) : ℝ) ≤ Real.log P ^ (99 : ℝ)) (N M s : ℝ) (hs1 : 1 ≤ s)
    (hF : s ^ 2 ≤ |N| / P + |M| / P ^ (k + 1)) :
    ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), eC (N / t + M / t ^ (k + 1))‖ ≤ 36 * P / s := by
  have hP1 := osc_one_lt hP0 hP
  have hL0 : 0 < Real.log P := by linarith
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hX0 : 0 ≤ P / Real.log P ^ (100 : ℝ) := by positivity
  have hXP : P / Real.log P ^ (100 : ℝ) ≤ P := div_le_self hP0.le hD1
  have hs0 : 0 < s := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hPk : 0 < P ^ k := pow_pos hP0 k
  set v : ℝ := |M| / P ^ k with hv
  have hv0 : 0 ≤ v := by positivity
  have hMv : |M| = v * P ^ k := by rw [hv]; field_simp
  have hFP : (|N| / P + |M| / P ^ (k + 1)) * P = |N| + v := by
    rw [hv]; field_simp; ring
  have hFP' : s ^ 2 * P ≤ |N| + v := by
    rw [← hFP]; exact mul_le_mul_of_nonneg_right hF hP0.le
  have hss : s ≤ s ^ 2 := by nlinarith
  by_cases hcase : 2 * ((k : ℝ) + 1) * v ≤ |N|
  · -- the phase is large through `N`
    have h4v : 4 * v ≤ |N| := by nlinarith
    have hN : 4 * P * s ≤ 5 * |N| := by nlinarith
    have hNpos : 0 < |N| := by nlinarith
    have hT : 0 < |N| / 2 := by positivity
    have hU := osc_U (a := P) (b := P + P / Real.log P ^ (100 : ℝ)) hP1.le le_rfl
      (by linarith) (by linarith) k N M (|N| / 2) hT (by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have htk : P ^ k ≤ t ^ k := pow_le_pow_left₀ hP0.le ht.1 k
      have htk0 : 0 < t ^ k := pow_pos ht0 k
      have h1 : |((k : ℝ) + 1) * M / t ^ k| ≤ ((k : ℝ) + 1) * v := by
        rw [abs_div, abs_mul, abs_of_pos htk0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1),
          hv, mul_div_assoc']
        refine div_le_div_of_nonneg_left (by positivity) hPk htk
      have h2 : |N| - |((k : ℝ) + 1) * M / t ^ k| ≤ |oscH k N M t| := by
        unfold oscH
        have := abs_sub_abs_le_abs_sub N (-(((k : ℝ) + 1) * M / t ^ k))
        rw [sub_neg_eq_add, abs_neg] at this
        exact this
      linarith)
    refine hU.trans ?_
    rw [div_le_div_iff₀ hT hs0]
    nlinarith [mul_pos hP0 hs0, mul_pos hP0 hNpos]
  · -- the phase is large through `M`
    push Not at hcase
    have hFP2 : (2 / 5 : ℝ) * (s ^ 2 * P) ≤ ((k : ℝ) + 1) * k * v := by
      have h1 : (2 : ℝ) * (2 * k + 3) ≤ 5 * (((k : ℝ) + 1) * k) := by nlinarith
      nlinarith
    have key : ∀ t ∈ Icc P (P + P / Real.log P ^ (100 : ℝ)),
        s ^ 2 / 5 * t ^ (k + 1) ≤ ((k : ℝ) + 1) * k * |M| := by
      intro t ht
      have hp := osc_pow_le hP0 hP hjL ht.1 ht.2
      have h3 : s ^ 2 / 5 * t ^ (k + 1) ≤ s ^ 2 / 5 * (2 * P ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      have h4 : s ^ 2 / 5 * (2 * P ^ (k + 1)) = (2 / 5 : ℝ) * (s ^ 2 * P) * P ^ k := by ring
      have h5 : (2 / 5 : ℝ) * (s ^ 2 * P) * P ^ k ≤ ((k : ℝ) + 1) * k * v * P ^ k :=
        mul_le_mul_of_nonneg_right hFP2 hPk.le
      rw [hMv]
      linarith
    have hT : 0 < P * s := by positivity
    have hμ : 0 < s ^ 2 / 5 := by positivity
    refine (osc_cut hP1.le le_rfl (by linarith) (by linarith) k N M (P * s) (s ^ 2 / 5) hT hμ
      ?_).trans ?_
    · rcases le_or_gt 0 M with hM0 | hM0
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
        have e : -(((k : ℝ) + 1) * k * M) / t ^ (k + 1) =
            (((k : ℝ) + 1) * k * -M) / t ^ (k + 1) := by ring
        rw [e, le_div_iff₀ (pow_pos ht0 _)]
        linarith
    · have : 16 * P ^ 2 / (P * s) + 4 * (P * s) / (s ^ 2 / 5) = 36 * P / s := by
        field_simp; ring
      rw [this]

theorem bigF_integral (A : ℝ) :
    ∃ T C P₁ : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ (P N M : ℝ) (j : ℕ), P₁ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) → Real.log P ^ T ≤ sizeF P N M j →
      ‖phaseInt P N M j‖ ≤ C * P / Real.log P ^ A := by
  refine ⟨2 * max A 0, 36, Real.exp 4, by positivity, by norm_num, ?_⟩
  intro P N M j hP hj hjL hF
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hP
  have hlog : 4 ≤ Real.log P := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log P := Real.log_le_log (Real.exp_pos 4) hP
  have hL1 : 1 ≤ Real.log P := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hjL' : ((k + 1 : ℕ) : ℝ) ≤ Real.log P ^ (99 : ℝ) :=
    hjL.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hs1 : 1 ≤ Real.log P ^ max A 0 := Real.one_le_rpow hL1 (le_max_right _ _)
  have hs2 : (Real.log P ^ max A 0) ^ 2 = Real.log P ^ (2 * max A 0) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
    ring_nf
  have hcore := osc_core hP0 hlog hk1 hjL' N M (Real.log P ^ max A 0) hs1
    (by rw [hs2]; exact hF)
  unfold phaseInt phaseF winLen
  refine hcore.trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))

end Singmaster
