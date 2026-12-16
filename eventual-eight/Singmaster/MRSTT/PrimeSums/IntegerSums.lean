-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs

/-!
# The exponential sum estimate over integers at the scales of Vaughan's identity

`ExpSumIntegersEstimate` (MRSTT Proposition 4.2) is stated for an integer variable `n : ℤ`,
at the scale `X` with logarithms of `X`. For the Type I and Type II sums it is applied at scales
`X ∈ [P ^ (1/3), P]`; the logarithms of `X` and `P` differ by at most a factor `3`, so with
`K = 6` the hypotheses of `ExpSumIntegersEstimate` hold, and its conclusion implies
`IntSumBound` (natural variable, logarithms of `P`).
-/

namespace Singmaster

theorem intSumBound_of_expSum (hX : ExpSumIntegersEstimate) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
      ∃ C P₁ : ℝ, 1 ≤ C ∧ 8 ≤ P₁ ∧ IntSumBound ε A c B C P₁ := by
  obtain ⟨c₀, hc₀, B, hB, H⟩ := hX
  refine ⟨min c₀ (1 / 2), lt_min hc₀ (by norm_num), min_le_right _ _, B, hB,
    fun ε hε0 hε1 A hA => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H ε hε0 hε1 A hA 6 (by norm_num)
  refine ⟨max 1 (|C₀| * 3 ^ A), 8, le_max_left _ _, le_rfl, ?_⟩
  intro P X N M a b j hP hj2 hj hN hM hX1 hXP hXa hab hb
  have hP0 : 0 < P := by linarith
  have hℓ : 0 < Real.log P := Real.log_pos (by linarith)
  have hX2 : 2 ≤ X := by
    refine le_trans ?_ hX1
    calc (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ P ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hP (by norm_num)
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX1 : Real.log P / 3 ≤ Real.log X := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hP0 _) hX1
    rw [Real.log_rpow hP0] at h
    linarith
  have hlogX2 : Real.log X ≤ Real.log P := Real.log_le_log hX0 hXP
  -- the hypotheses of `ExpSumIntegersEstimate` at the scale `X`
  have hs : (0 : ℝ) ≤ 3 / 2 - ε := by linarith
  have hj' : (j : ℝ) ≤ 6 * Real.log X ^ (1 / 2 : ℝ) := by
    have h1 : (Real.log P / 3) ^ (1 / 2 : ℝ) ≤ Real.log X ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlogX1 (by norm_num)
    have h2 : Real.log P ^ (1 / 2 : ℝ) ≤ 3 * (Real.log P / 3) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hℓ.le (by norm_num)]
      have h3 : (1 : ℝ) ≤ 3 ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have h4 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      have h5 : 0 < Real.log P ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hℓ _
      have h6 : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      rw [mul_div_assoc', le_div_iff₀ h6]
      nlinarith
    linarith
  have h3s : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hpow : Real.log P ^ (3 / 2 - ε) ≤ 6 * Real.log X ^ (3 / 2 - ε) := by
    have h1 : (Real.log P / 3) ^ (3 / 2 - ε) ≤ Real.log X ^ (3 / 2 - ε) :=
      Real.rpow_le_rpow (by linarith) hlogX1 hs
    have h2 : Real.log P ^ (3 / 2 - ε) = 3 ^ (3 / 2 - ε) * (Real.log P / 3) ^ (3 / 2 - ε) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      congr 1
      ring
    have h4 : (3 : ℝ) ^ (3 / 2 - ε) ≤ 6 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h3s
    have h5 : 0 ≤ (Real.log P / 3) ^ (3 / 2 - ε) := Real.rpow_nonneg (by linarith) _
    rw [h2]
    nlinarith
  have hN' : |N| ≤ Real.exp (6 * Real.log X ^ (3 / 2 - ε)) := hN.trans (Real.exp_le_exp.2 hpow)
  have hM' : |M| ≤ Real.exp (6 * Real.log X ^ (3 / 2 - ε)) := hM.trans (Real.exp_le_exp.2 hpow)
  have hb' : b ≤ X + X / Real.log X ^ (100 : ℝ) := by
    refine hb.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hX0.le
      (Real.rpow_pos_of_pos hlX (100 : ℝ)) (Real.rpow_le_rpow hlX.le hlogX2 (by norm_num))))
  have hmain := hC₀ X N M a b j hX2 hj2 hj' hN' hM' hXa hab hb'
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsum : ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eC (N / n + M / (n : ℝ) ^ j) =
      ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j) := by
    refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      rw [← Int.natCast_ceil_eq_ceil ha0, ← Int.natCast_floor_eq_floor hb0]
      exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
    · intro n _ m _ h
      exact Nat.cast_injective h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      have hm0 : 0 ≤ m := by
        have : (0 : ℤ) < ⌈a⌉ := Int.ceil_pos.2 (by linarith)
        omega
      refine ⟨m.toNat, ?_, Int.toNat_of_nonneg hm0⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      rw [← Int.natCast_ceil_eq_ceil ha0, ← Int.natCast_floor_eq_floor hb0] at hm
      omega
    · intro n _
      simp
  rw [hsum]
  refine hmain.trans ?_
  have hF : 0 ≤ |N| / X + |M| / X ^ j := by positivity
  have h1 : (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) ≥
      (1 + (|N| / X + |M| / X ^ j)) ^ (-c₀) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left c₀ (1 / 2)])
  have h2 : Real.log X ^ (B * A) ≤ Real.log P ^ (B * A) :=
    Real.rpow_le_rpow hlX.le hlogX2 (by positivity)
  have h3 : Real.log P ^ A ≤ 3 ^ A * Real.log X ^ A := by
    have : (Real.log P / 3) ^ A ≤ Real.log X ^ A :=
      Real.rpow_le_rpow (by linarith) hlogX1 (by linarith)
    rw [Real.div_rpow hℓ.le (by norm_num)] at this
    have h6 : 0 < (3 : ℝ) ^ A := by positivity
    rw [div_le_iff₀ h6] at this
    linarith
  have h4 : X / Real.log X ^ A ≤ 3 ^ A * X / Real.log P ^ A := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlX _) (Real.rpow_pos_of_pos hℓ _)]
    nlinarith [hX0]
  have hu : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c₀) * Real.log X ^ (B * A) := by positivity
  have hCC : |C₀| ≤ max 1 (|C₀| * 3 ^ A) := by
    refine le_trans ?_ (le_max_right _ _)
    have : (1 : ℝ) ≤ 3 ^ A := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith [abs_nonneg C₀]
  have hCC3 : |C₀| * 3 ^ A ≤ max 1 (|C₀| * 3 ^ A) := le_max_right _ _
  calc C₀ * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c₀) * Real.log X ^ (B * A) +
        X / Real.log X ^ A)
      ≤ |C₀| * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) * Real.log P ^ (B * A) +
        3 ^ A * X / Real.log P ^ A) := by
        refine mul_le_mul (le_abs_self C₀) ?_ (by positivity) (abs_nonneg _)
        refine add_le_add ?_ h4
        gcongr
    _ = |C₀| * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) * Real.log P ^ (B * A)) +
        |C₀| * 3 ^ A * (X / Real.log P ^ A) := by ring
    _ ≤ max 1 (|C₀| * 3 ^ A) * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) *
          Real.log P ^ (B * A)) +
        max 1 (|C₀| * 3 ^ A) * (X / Real.log P ^ A) := by
        gcongr
    _ = _ := by ring

end Singmaster
