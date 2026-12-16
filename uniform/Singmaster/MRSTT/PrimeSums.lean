-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs
import Singmaster.MRSTT.PrimeSums.IntegerSums
import Singmaster.MRSTT.PrimeSums.Oscillatory
import Singmaster.MRSTT.PrimeSums.SmallPhase
import Singmaster.MRSTT.PrimeSums.Average
import Singmaster.MRSTT.PrimeSums.TypeI
import Singmaster.MRSTT.PrimeSums.Pair
import Singmaster.MRSTT.PrimeSums.Block
import Singmaster.MRSTT.PrimeSums.TypeII

/-!
# MRSTT Proposition 1.12 (i): equidistribution of `N / p + M / p ^ j` over primes

`primeEquidistribution_of_expSum` proves `PrimeEquidistribution` (MRSTT (3.7)) from
`ExpSumIntegersEstimate` (MRSTT Proposition 4.2), following Section 4 of the paper after
Proposition 4.2:

* `winSum_vaughan`: Vaughan's identity on the window `[P, P + P / log^{100} P]` splits the
  `Λ`-weighted sum into the Type I sums `vT1`, `vA * ζ` and the Type II sum `vB * vC`;
* `lambda_estimate`: `∑_{n ∈ window} Λ(n) e(N / n + M / n ^ j)` equals the integral of the phase
  up to `P log^{-A} P`. For `F = |N| / P + |M| / P ^ j ≤ log^T P` this is `smallF` (summation by
  parts and the PNT); for `F > log^T P` the integral is small (`bigF_integral`) and so is the
  sum (`typeI_zeta`, `typeI_log`, `typeII_of_blockBound`);
* `primeEquidistribution_of_expSum`: dividing by the number of primes in the window
  (`avg_of_lambda`) and reducing to `2 ≤ j ≤ log^{1/2} P`.
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- `e` is `2π`-Lipschitz. -/
theorem norm_eC_sub_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : eC x - eC y =
      eC y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    simp only [eC]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_eC, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- **Vaughan's identity on the window**. -/
theorem winSum_vaughan {P : ℝ} (hP : 1 < P) (N M : ℝ) (j : ℕ) :
    winSum P N M j Λ = winSum P N M j (vT1 P) - winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ)) +
      winSum P N M j (vB P * vC P) := by
  unfold winSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := ((mem_intWindow hP.le).1 hn).1
  have hy : vY P < n := by
    refine lt_of_lt_of_le ?_ hn'
    calc vY P = P ^ (1 / 3 : ℝ) := rfl
      _ < P ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hP (by norm_num)
      _ = P := Real.rpow_one P
  have hv := vonMangoldt_eq_vaughan (vY P) (vY P) hy
  have e1 : (vA P * (ζ : ArithmeticFunction ℝ)) n =
      (truncLE (μ : ArithmeticFunction ℝ) (vY P) * (ζ : ArithmeticFunction ℝ) *
        truncLE Λ (vY P)) n := by
    unfold vA
    rw [mul_right_comm]
  have e2 : (vB P * vC P) n = (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ)
      (vY P)) * (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ (vY P))) n := by
    unfold vB vC
    rw [mul_assoc]
  rw [e1, e2, vT1]
  rw [hv]
  push_cast
  ring

/-- The saving `(1 + F) ^ (-γ)` beats every power of `log P` once `F ≥ log^T P`. -/
theorem decay_aux {ℓ F T γ B A A₂ a : ℝ} (n : ℕ) (hℓ : 1 ≤ ℓ) (hγ : 0 < γ) (hF : ℓ ^ T ≤ F)
    (hn : (n : ℝ) + A₂ ≤ a) (hT : (n : ℝ) + B * A + A₂ ≤ γ * T) :
    ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A) + 1 / ℓ ^ a) ≤ 2 / ℓ ^ A₂ := by
  have hℓ0 : 0 < ℓ := by linarith
  have h2 : ℓ ^ (n : ℕ) = ℓ ^ (n : ℝ) := (Real.rpow_natCast ℓ n).symm
  have hpos : 0 < ℓ ^ T := Real.rpow_pos_of_pos hℓ0 T
  have h1 : (1 + F) ^ (-γ) ≤ (ℓ ^ T) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  have e1 : ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A)) ≤ 1 / ℓ ^ A₂ := by
    calc ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A))
        ≤ ℓ ^ (n : ℝ) * ((ℓ ^ T) ^ (-γ) * ℓ ^ (B * A)) := by
          rw [h2]
          gcongr
      _ = ℓ ^ ((n : ℝ) + (T * (-γ) + B * A)) := by
          rw [← Real.rpow_mul hℓ0.le, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]
      _ ≤ ℓ ^ (-A₂) := Real.rpow_le_rpow_of_exponent_le hℓ (by nlinarith)
      _ = 1 / ℓ ^ A₂ := by rw [Real.rpow_neg hℓ0.le, one_div]
  have e2 : ℓ ^ n * (1 / ℓ ^ a) ≤ 1 / ℓ ^ A₂ := by
    calc ℓ ^ n * (1 / ℓ ^ a) = ℓ ^ ((n : ℝ) + (-a)) := by
          rw [h2, Real.rpow_add hℓ0, Real.rpow_neg hℓ0.le, one_div, mul_comm, mul_comm]
      _ ≤ ℓ ^ (-A₂) := Real.rpow_le_rpow_of_exponent_le hℓ (by linarith)
      _ = 1 / ℓ ^ A₂ := by rw [Real.rpow_neg hℓ0.le, one_div]
  calc ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A) + 1 / ℓ ^ a)
      = ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A)) + ℓ ^ n * (1 / ℓ ^ a) := by ring
    _ ≤ 1 / ℓ ^ A₂ + 1 / ℓ ^ A₂ := add_le_add e1 e2
    _ = 2 / ℓ ^ A₂ := by ring

/-- **The `Λ`-weighted sum over the window equals the integral** (MRSTT, proof of
Proposition 1.12 (i)): `∑_{n ∈ window} Λ(n) e(N / n + M / n ^ j) = ∫ e(N / t + M / t ^ j) dt +
O(P log^{-A₂} P)` for `2 ≤ j ≤ log^{1/2} P` and `|N|, |M| ≤ exp(log^{3/2 - ε} P)`. -/
theorem lambda_estimate (hX : ExpSumIntegersEstimate) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {A₂ : ℝ} (hA₂ : 1 ≤ A₂) :
    ∃ C P₁ : ℝ, ∀ (P N M : ℝ) (j : ℕ), P₁ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      ‖winSum P N M j Λ - phaseInt P N M j‖ ≤ C * P / Real.log P ^ A₂ := by
  obtain ⟨c, hc, hc2, B, hB, H⟩ := intSumBound_of_expSum hX
  obtain ⟨C, P₁, hC1, hP₁, h⟩ := H ε hε0 hε1 (2 * A₂ + 8) (by linarith)
  have hA1 : (1 : ℝ) ≤ 2 * A₂ + 8 := by linarith
  obtain ⟨C₁, Q₁, hC₁, hT1⟩ := typeI_zeta h (by linarith) hB.le hA1
  obtain ⟨C₂, Q₂, hC₂, hT2⟩ := typeI_log h (by linarith) hB.le hA1
  obtain ⟨R₁, hpair⟩ := pairBound_of_intSum h (by linarith) hc.le
  obtain ⟨C₃, R₂, hbl⟩ := blockBound_of_pairBound hpair hc hc2 hB.le hA1 hC1
  obtain ⟨C₄, Q₃, hC₄, hT3⟩ := typeII_of_blockBound hc hB.le hA1 hbl
  obtain ⟨T₀, C₀, S₀, hT₀, hC₀, hosc⟩ := bigF_integral A₂
  set T : ℝ := max T₀ (2 * (B * (2 * A₂ + 8) + A₂ + 3) / c) with hT
  have hT0 : 0 ≤ T := le_trans hT₀ (le_max_left _ _)
  obtain ⟨Cs, S₁, hCs, hsm⟩ := smallF T A₂ hT0 (by linarith)
  refine ⟨max Cs (2 * (C₁ + C₂ + C₄) + C₀),
    max (max (max P₁ Q₁) (max Q₂ Q₃)) (max (max R₂ S₀) (max S₁ (Real.exp 1))), ?_⟩
  intro P N M j hP hj2 hj hN hM
  have hP1 : P₁ ≤ P := by
    refine le_trans ?_ hP
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hPQ₁ : max P₁ Q₁ ≤ P := le_trans (le_max_left _ _) ((le_max_left _ _).trans hP)
  have hPQ₂ : max P₁ Q₂ ≤ P := by
    refine max_le hP1 ?_
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hP))
  have hPQ₃ : max R₂ Q₃ ≤ P := by
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hP))
  have hPQ₁' : max P₁ Q₁ ≤ P := hPQ₁
  have hPQ₂' : max P₁ Q₂ ≤ P := hPQ₂
  have hPQ₃' : max R₂ Q₃ ≤ P := hPQ₃
  have hPS₀ : S₀ ≤ P :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  have hPS₁ : S₁ ≤ P :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  have hPe : Real.exp 1 ≤ P :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hP0 : 1 < P := lt_of_lt_of_le he1 hPe
  have hℓ1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hPe
  have hℓ0 : 0 < Real.log P := by linarith
  have hnn : 0 ≤ P / Real.log P ^ A₂ := div_nonneg (by linarith) (Real.rpow_nonneg hℓ0.le _)
  by_cases hF : sizeF P N M j ≤ Real.log P ^ T
  · have := hsm P N M j hPS₁ (by omega) hj hF
    refine this.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  · have hFT : Real.log P ^ T ≤ sizeF P N M j := (not_le.1 hF).le
    have hF1 : 1 ≤ sizeF P N M j :=
      le_trans (Real.one_le_rpow hℓ1 hT0) hFT
    have hI : ‖phaseInt P N M j‖ ≤ C₀ * P / Real.log P ^ A₂ := by
      refine hosc P N M j hPS₀ hj2 hj ?_
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) hFT
    have h1 := hT1 P N M j hPQ₁' hj2 hj hN hM
    have h2 := hT2 P N M j hPQ₂' hj2 hj hN hM
    have h3 := hT3 P N M j hPQ₃' hj2 hj hN hM hF1
    have hTc1 : (2 : ℕ) + B * (2 * A₂ + 8) + A₂ ≤ c * T := by
      have : 2 * (B * (2 * A₂ + 8) + A₂ + 3) / c ≤ T := le_max_right _ _
      rw [div_le_iff₀ hc] at this
      push_cast
      nlinarith [mul_pos hB (by linarith : (0 : ℝ) < 2 * A₂ + 8)]
    have hTc2 : (3 : ℕ) + B * (2 * A₂ + 8) + A₂ ≤ c / 2 * T := by
      have : 2 * (B * (2 * A₂ + 8) + A₂ + 3) / c ≤ T := le_max_right _ _
      rw [div_le_iff₀ hc] at this
      push_cast
      nlinarith
    have d1 := decay_aux (B := B) (A := 2 * A₂ + 8) (A₂ := A₂) (a := 2 * A₂ + 8) 2 hℓ1 hc hFT
      (by push_cast; linarith) hTc1
    have d2 := decay_aux (B := B) (A := 2 * A₂ + 8) (A₂ := A₂) (a := (2 * A₂ + 8) / 2) 3 hℓ1
      (by linarith) hFT (by push_cast; linarith) hTc2
    have hpow2 : Real.log P ^ 2 = Real.log P ^ (2 : ℕ) := rfl
    have hdec := winSum_vaughan hP0 N M j
    have b1 : ‖winSum P N M j (vT1 P)‖ ≤ C₂ * P * (2 / Real.log P ^ A₂) :=
      h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d1 (by positivity))
    have b2 : ‖winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ))‖ ≤
        C₁ * P * (2 / Real.log P ^ A₂) :=
      h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d1 (by positivity))
    have b3 : ‖winSum P N M j (vB P * vC P)‖ ≤ C₄ * P * (2 / Real.log P ^ A₂) :=
      h3.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d2 (by positivity))
    calc ‖winSum P N M j Λ - phaseInt P N M j‖
        ≤ ‖winSum P N M j (vT1 P)‖ + ‖winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ))‖ +
          ‖winSum P N M j (vB P * vC P)‖ + ‖phaseInt P N M j‖ := by
          rw [hdec]
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ C₂ * P * (2 / Real.log P ^ A₂) + C₁ * P * (2 / Real.log P ^ A₂) +
          C₄ * P * (2 / Real.log P ^ A₂) + C₀ * P / Real.log P ^ A₂ := by gcongr
      _ = (2 * (C₁ + C₂ + C₄) + C₀) * P / Real.log P ^ A₂ := by ring
      _ ≤ max Cs (2 * (C₁ + C₂ + C₄) + C₀) * P / Real.log P ^ A₂ := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

/-- Elementary inequalities in `x = log P`, for `x` large. -/
theorem ev_aux {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 4 ≤ x ∧
      2 * Real.exp (x ^ (3 / 2 - ε)) ≤ Real.exp (x ^ (3 / 2 - ε / 2)) ∧
      4 * Real.pi * Real.exp (x ^ (3 / 2 - ε) - x ^ (3 / 2 : ℝ)) ≤ 1 / (2 * x ^ (99 : ℝ)) := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (99 : ℝ) * Real.exp (-(x ^ (3 / 2 : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) (tendsto_rpow_atTop (by norm_num))
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 66).comp h1
    have h3 := h2.const_mul (2 ^ 66 : ℝ)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    have h99 : (x ^ (3 / 2 : ℝ)) ^ (66 : ℕ) = x ^ (99 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [div_pow, h99]
    field_simp
  have hpos : (0 : ℝ) < 1 / (8 * Real.pi) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max (max 4 (2 ^ (2 / ε))) x₁, fun x hx => ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : (2 : ℝ) ^ (2 / ε) ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx1 : x₁ ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxε : (2 : ℝ) ≤ x ^ (ε / 2) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul (by norm_num)]
          rw [show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ x ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hx2 (by positivity)
  have hxε' : (2 : ℝ) ≤ x ^ ε := by
    calc (2 : ℝ) ≤ x ^ (ε / 2) := hxε
      _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hs : x ^ (3 / 2 - ε / 2) = x ^ (3 / 2 - ε) * x ^ (ε / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hhalf : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hx4 (by norm_num)
  have h32 : (2 : ℝ) ≤ x ^ (3 / 2 - ε) := by
    refine hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  refine ⟨hx4, ?_, ?_⟩
  · calc 2 * Real.exp (x ^ (3 / 2 - ε)) ≤ Real.exp 2 * Real.exp (x ^ (3 / 2 - ε)) := by
          gcongr
          have := Real.add_one_le_exp (2 : ℝ)
          have h3 : (1 : ℝ) + 2 ≤ Real.exp 2 := by linarith
          have := Real.add_one_le_exp (1 : ℝ)
          nlinarith [Real.exp_pos 1, Real.exp_add 1 1]
      _ = Real.exp (2 + x ^ (3 / 2 - ε)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (x ^ (3 / 2 - ε / 2)) := by
          apply Real.exp_le_exp.2
          rw [hs]
          nlinarith
  · have h1 : x ^ (3 / 2 - ε) ≤ x ^ (3 / 2 : ℝ) / 2 := by
      have : x ^ (3 / 2 : ℝ) = x ^ (3 / 2 - ε) * x ^ ε := by
        rw [← Real.rpow_add hx0]; ring_nf
      rw [this]
      have : 0 ≤ x ^ (3 / 2 - ε) := Real.rpow_nonneg hx0.le _
      nlinarith
    have h2 := hx₁ x hx1
    have h99 : 0 < x ^ (99 : ℝ) := Real.rpow_pos_of_pos hx0 _
    calc 4 * Real.pi * Real.exp (x ^ (3 / 2 - ε) - x ^ (3 / 2 : ℝ))
        ≤ 4 * Real.pi * Real.exp (-(x ^ (3 / 2 : ℝ) / 2)) := by
          gcongr
          linarith
      _ ≤ 1 / (2 * x ^ (99 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 : x ^ (99 : ℝ) * Real.exp (-(x ^ (3 / 2 : ℝ) / 2)) < 1 / (8 * Real.pi) := h2
          rw [lt_div_iff₀ (by positivity)] at h3
          nlinarith

theorem phaseF_continuousOn (N M : ℝ) (j : ℕ) {P : ℝ} (hP : 0 < P) :
    ContinuousOn (phaseF N M j) (Set.Ici P) := by
  unfold phaseF
  refine ContinuousOn.add (continuousOn_const.div continuousOn_id fun t ht =>
    (lt_of_lt_of_le hP ht).ne') (continuousOn_const.div (continuousOn_id.pow j) fun t ht => ?_)
  exact pow_ne_zero _ (lt_of_lt_of_le hP ht).ne'

/-- Perturbing the phase by at most `η` on the window changes the discrepancy by `≤ 4 π η`. -/
theorem avg_perturb {P : ℝ} (hP : 1 < P) {u v : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici P))
    (hv : ContinuousOn v (Set.Ici P)) {η : ℝ}
    (hη : ∀ t, P ≤ t → t ≤ P + winLen P → |u t - v t| ≤ η) :
    ‖(((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)) -
      (((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (v p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (v t))‖ ≤ 4 * Real.pi * η := by
  have hL0 : 0 ≤ winLen P := winLen_nonneg hP.le
  have hℓ : 0 < Real.log P := Real.log_pos hP
  have hLpos : 0 < winLen P := div_pos (by linarith) (Real.rpow_pos_of_pos hℓ _)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη P le_rfl (by linarith))
  have hpt : ∀ t, P ≤ t → t ≤ P + winLen P → ‖eC (u t) - eC (v t)‖ ≤ 2 * Real.pi * η :=
    fun t h1 h2 => (norm_eC_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (hη t h1 h2) (by positivity))
  have hsum : ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
      ((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (v p)‖ ≤ 2 * Real.pi * η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ p ∈ primeWindow P, (eC (u p) - eC (v p))‖ ≤
        (primeWindow P).card * (2 * Real.pi * η) := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∑ p ∈ primeWindow P, ‖eC (u p) - eC (v p)‖ ≤
          ∑ p ∈ primeWindow P, (2 * Real.pi * η) := by
        refine Finset.sum_le_sum fun p hp => hpt p ?_ ?_
        · exact ((mem_intWindow hP.le).1 (Finset.mem_filter.1 hp).1).1
        · exact ((mem_intWindow hP.le).1 (Finset.mem_filter.1 hp).1).2
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    rcases Nat.eq_zero_or_pos (primeWindow P).card with h0 | h0
    · simp only [h0, CharP.cast_eq_zero, inv_zero, Finset.sum_sub_distrib, zero_mul, ge_iff_le]
      positivity
    · have : (0 : ℝ) < (primeWindow P).card := by exact_mod_cast h0
      calc ((primeWindow P).card : ℝ)⁻¹ * ‖∑ p ∈ primeWindow P, (eC (u p) - eC (v p))‖
          ≤ ((primeWindow P).card : ℝ)⁻¹ * ((primeWindow P).card * (2 * Real.pi * η)) := by
            gcongr
        _ = 2 * Real.pi * η := by field_simp
  have hcont : ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici P) →
      IntervalIntegrable (fun t => eC (w t)) MeasureTheory.volume P (P + winLen P) := by
    intro w hw
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_eC.comp_continuousOn hw).mono ?_
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    exact ht.1
  have hint : ‖(((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)) -
      (((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (v t))‖ ≤ 2 * Real.pi * η := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont u hu) (hcont v hv), norm_mul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    have h1 : ‖∫ t in P..(P + winLen P), (eC (u t) - eC (v t))‖ ≤
        2 * Real.pi * η * |P + winLen P - P| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hpt t ht.1.le ht.2
    rw [show P + winLen P - P = winLen P by ring, abs_of_pos hLpos] at h1
    calc (winLen P)⁻¹ * ‖∫ t in P..(P + winLen P), (eC (u t) - eC (v t))‖
        ≤ (winLen P)⁻¹ * (2 * Real.pi * η * winLen P) := by gcongr
      _ = 2 * Real.pi * η := by field_simp
  calc _ = ‖(((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
        ((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (v p)) -
      ((((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)) -
        (((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (v t)))‖ := by
        congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

/-- **MRSTT (3.7)** from Proposition 4.2: the primes in `[P, P + P / log^{100} P]` equidistribute
`N / p + M / p ^ j` like the integers. -/
theorem primeEquidistribution_of_expSum (hX : ExpSumIntegersEstimate) :
    PrimeEquidistribution := by
  intro ε hε0 hε1
  obtain ⟨C, P₁, h⟩ := lambda_estimate hX (ε := ε / 2) (by linarith) (by linarith)
    (A₂ := 202) (by norm_num)
  obtain ⟨P₂, havg⟩ := avg_of_lambda C
  obtain ⟨x₀, hx₀⟩ := ev_aux hε0 hε1
  refine ⟨max (max P₁ P₂) (Real.exp x₀), fun P N M j hP hj1 hN hM => ?_⟩
  have hP1 : P₁ ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hP2 : P₂ ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have hPx : Real.exp x₀ ≤ P := (le_max_right _ _).trans hP
  have hPpos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPx
  have hx : x₀ ≤ Real.log P := (Real.le_log_iff_exp_le hPpos).2 hPx
  obtain ⟨hℓ4, hE1, hE2⟩ := hx₀ _ hx
  have hℓ1 : 1 ≤ Real.log P := by linarith
  have hP1' : 1 < P := (Real.log_pos_iff hPpos.le).1 (by linarith)
  have hℓ0 : 0 < Real.log P := by linarith
  have hsq : (2 : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Real.log P ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hℓ4 (by norm_num)
  have hmono : Real.exp (Real.log P ^ (3 / 2 - ε)) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 2)) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith))
  -- the count of the window, from the trivial phase
  have hcount : ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) - ((winLen P : ℝ) : ℂ)‖ ≤
      C * P / Real.log P ^ (202 : ℝ) := by
    have h0 := h P 0 0 2 hP1 le_rfl (by simpa using hsq) (by simpa using (Real.exp_pos _).le)
      (by simpa using (Real.exp_pos _).le)
    have e1 : ∀ t : ℝ, eC (phaseF 0 0 2 t) = 1 := fun t => by simp [phaseF, eC]
    have e2 : winSum P 0 0 2 Λ = ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) := by
      simp only [winSum, e1, mul_one]
    have e3 : phaseInt P 0 0 2 = ((winLen P : ℝ) : ℂ) := by
      simp only [phaseInt, e1, intervalIntegral.integral_const]
      simp
    rwa [e2, e3] at h0
  -- the core estimate for admissible parameters
  have core : ∀ (N' M' : ℝ) (j' : ℕ), 2 ≤ j' → (j' : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 2)) →
      |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 2)) →
      ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (phaseF N' M' j' p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (phaseF N' M' j' t)‖ ≤
        1 / (2 * Real.log P ^ (99 : ℝ)) := by
    intro N' M' j' hj' hjs hN' hM'
    exact havg P (phaseF N' M' j') hP2 (h P N' M' j' hP1 hj' hjs hN' hM') hcount
  have hP0 := hP1'
  change ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (phaseF N M j p) -
      ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (phaseF N M j t)‖ ≤
      1 / Real.log P ^ (99 : ℝ)
  have hhalf : 1 / (2 * Real.log P ^ (99 : ℝ)) + 1 / (2 * Real.log P ^ (99 : ℝ)) =
      1 / Real.log P ^ (99 : ℝ) := by
    have : 0 < Real.log P ^ (99 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
    field_simp
    ring
  have hnn : 0 ≤ 1 / (2 * Real.log P ^ (99 : ℝ)) := by positivity
  by_cases hj2 : j = 1
  · -- `j = 1`: absorb `M` into `N`
    subst hj2
    have heq : phaseF N M 1 = phaseF (N + M) 0 2 := by
      funext t
      simp only [phaseF]
      ring
    rw [heq]
    refine (core (N + M) 0 2 le_rfl (by simpa using hsq) ?_
      (by simpa using (Real.exp_pos _).le)).trans ?_
    · calc |N + M| ≤ |N| + |M| := abs_add_le _ _
        _ ≤ 2 * Real.exp (Real.log P ^ (3 / 2 - ε)) := by linarith
        _ ≤ _ := hE1
    · linarith [hhalf, hnn]
  · have hj2' : 2 ≤ j := by omega
    by_cases hjs : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ)
    · exact (core N M j hj2' hjs (hN.trans hmono) (hM.trans hmono)).trans (by linarith [hhalf, hnn])
    · push Not at hjs
      -- `j > log^{1/2} P`: the `M`-term is negligible
      set η : ℝ := Real.exp (Real.log P ^ (3 / 2 - ε) - Real.log P ^ (3 / 2 : ℝ)) with hη
      have hpt : ∀ t : ℝ, P ≤ t → t ≤ P + winLen P →
          |phaseF N M j t - phaseF N 0 2 t| ≤ η := by
        intro t ht _
        have ht0 : 0 < t := by linarith
        have e1 : phaseF N M j t - phaseF N 0 2 t = M / t ^ j := by
          simp only [phaseF]
          ring
        rw [e1, abs_div, abs_of_pos (pow_pos ht0 j)]
        have hPj : Real.exp ((j : ℝ) * Real.log P) = P ^ j := by
          rw [Real.exp_nat_mul, Real.exp_log hPpos]
        have h1 : Real.log P ^ (3 / 2 : ℝ) ≤ (j : ℝ) * Real.log P := by
          calc Real.log P ^ (3 / 2 : ℝ) = Real.log P ^ (1 / 2 : ℝ) * Real.log P := by
                rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hℓ0, Real.rpow_one]
            _ ≤ (j : ℝ) * Real.log P := by gcongr
        calc |M| / t ^ j ≤ |M| / P ^ j :=
              div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hPpos j)
                (pow_le_pow_left₀ hPpos.le ht j)
          _ ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) / Real.exp ((j : ℝ) * Real.log P) := by
              rw [hPj]
              exact div_le_div_of_nonneg_right hM (pow_pos hPpos j).le
          _ = Real.exp (Real.log P ^ (3 / 2 - ε) - (j : ℝ) * Real.log P) := by
              rw [Real.exp_sub]
          _ ≤ η := Real.exp_le_exp.2 (by linarith)
      have hpert := avg_perturb (u := phaseF N M j) (v := phaseF N 0 2) hP1'
        (phaseF_continuousOn N M j hPpos) (phaseF_continuousOn N 0 2 hPpos) hpt
      have hc := core N 0 2 le_rfl (by simpa using hsq) (hN.trans hmono)
        (by simpa using (Real.exp_pos _).le)
      have hηle : 4 * Real.pi * η ≤ 1 / (2 * Real.log P ^ (99 : ℝ)) := hE2
      have key : ∀ Du Dv : ℂ, ‖Du - Dv‖ ≤ 4 * Real.pi * η →
          ‖Dv‖ ≤ 1 / (2 * Real.log P ^ (99 : ℝ)) → ‖Du‖ ≤ 1 / Real.log P ^ (99 : ℝ) := by
        intro Du Dv h1 h2
        have h3 := norm_sub_norm_le Du Dv
        linarith [hhalf, hηle]
      exact key _ _ hpert hc

end Singmaster
