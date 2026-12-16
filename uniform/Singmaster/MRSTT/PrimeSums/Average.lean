-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs
import Mathlib.NumberTheory.Chebyshev

/-!
# From the Λ-weighted sum to the average over primes

MRSTT (3.7) from Proposition 1.12 (i): remove the prime powers, replace `log p` by `log P`
(the window is short), and normalize by the number of primes in the window, which is obtained
from the case of the trivial phase.
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The final algebra: the average `z / w` is close to `I / L`. -/
theorem avg_alg (w : ℕ) (ℓ δ L Q E₀ T τ : ℝ) (z I : ℂ) (hℓ : 0 < ℓ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ℓ / 3) (hQ : 0 ≤ Q) (hE : 0 ≤ E₀) (hτ : τ ≤ 1) (hL : 0 < L)
    (hI : ‖I‖ ≤ L) (h1 : ‖(ℓ : ℂ) * z - I‖ ≤ Q + w * δ + E₀)
    (hT1 : |T - L| ≤ E₀ + Q) (hT2 : w * ℓ ≤ T) (hT3 : T ≤ w * (ℓ + δ))
    (hs : 4 * (Q + E₀ + 2 * L * δ / ℓ) ≤ τ * L) :
    ‖(w : ℂ)⁻¹ * z - (L : ℂ)⁻¹ * I‖ ≤ τ := by
  have hτ0 : 0 ≤ τ := by
    by_contra h
    replace h := lt_of_not_ge h
    have : τ * L < 0 := mul_neg_of_neg_of_pos h hL
    have : 0 ≤ 4 * (Q + E₀ + 2 * L * δ / ℓ) := by positivity
    linarith
  have hQE : Q + E₀ ≤ L / 4 := by
    have h2 : 0 ≤ 2 * L * δ / ℓ := by positivity
    have : τ * L ≤ L := by nlinarith
    linarith
  have hTl := (abs_le.1 hT1)
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  -- `w δ ≤ T / 3`
  have hwδ : (w : ℝ) * δ ≤ T / 3 := by
    have : (w : ℝ) * δ * ℓ ≤ (T / 3) * ℓ := by
      nlinarith [mul_nonneg hw0 hδ0]
    exact le_of_mul_le_mul_right this hℓ
  set D : ℝ := w * ℓ with hD
  have hDL : L / 2 ≤ D := by nlinarith
  have hDpos : 0 < D := by linarith
  have hwpos : (0 : ℝ) < w := by
    rcases hw0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hD; simp [hD] at hDpos
  have hwle : (w : ℝ) ≤ 2 * L / ℓ := by
    rw [le_div_iff₀ hℓ]; nlinarith
  have hwδ2 : (w : ℝ) * δ ≤ 2 * L * δ / ℓ := by
    calc (w : ℝ) * δ ≤ (2 * L / ℓ) * δ := by gcongr
      _ = 2 * L * δ / ℓ := by ring
  have hLD : |L - D| ≤ E₀ + Q + w * δ := by
    rw [abs_le]
    constructor <;> nlinarith [hTl.1, hTl.2]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have heq : (w : ℂ)⁻¹ * z - (L : ℂ)⁻¹ * I =
      ((D : ℝ) : ℂ)⁻¹ * ((ℓ : ℂ) * z - I) +
        ((D : ℝ) : ℂ)⁻¹ * (((L - D : ℝ) : ℂ) * (L : ℂ)⁻¹ * I) := by
    rw [hD]
    push_cast
    field_simp
    ring
  have hnD : ‖((D : ℝ) : ℂ)⁻¹‖ = D⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
  have hnLD : ‖((L - D : ℝ) : ℂ) * (L : ℂ)⁻¹ * I‖ ≤ |L - D| := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hL.le, Real.norm_eq_abs]
    calc |L - D| * L⁻¹ * ‖I‖ ≤ |L - D| * L⁻¹ * L := by gcongr
      _ = |L - D| := by field_simp
  have hmain : ‖(w : ℂ)⁻¹ * z - (L : ℂ)⁻¹ * I‖ ≤
      D⁻¹ * (Q + w * δ + E₀) + D⁻¹ * |L - D| := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnD]
    gcongr
  refine hmain.trans ?_
  have hsum : D⁻¹ * (Q + w * δ + E₀) + D⁻¹ * |L - D| =
      (Q + w * δ + E₀ + |L - D|) / D := by ring
  rw [hsum, div_le_iff₀ hDpos]
  have : (Q + w * δ + E₀ + |L - D|) ≤ 2 * (Q + E₀ + 2 * L * δ / ℓ) := by
    nlinarith
  nlinarith

/-- Removing the prime powers from a `Λ`-weighted sum over the window. -/
theorem avg_primepower {P : ℝ} (hP : 1 ≤ P) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * f n -
      ∑ p ∈ (intWindow P).filter Nat.Prime, ((Real.log p : ℝ) : ℂ) * f p‖ ≤
    2 * Real.sqrt (P + winLen P) * Real.log (P + winLen P) := by
  classical
  have hL := winLen_nonneg hP
  rw [← Finset.sum_filter_add_sum_filter_not (intWindow P) Nat.Prime]
  have h1 : ∑ n ∈ (intWindow P).filter Nat.Prime, ((Λ n : ℝ) : ℂ) * f n =
      ∑ p ∈ (intWindow P).filter Nat.Prime, ((Real.log p : ℝ) : ℂ) * f p :=
    Finset.sum_congr rfl fun p hp => by
      rw [vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
  rw [h1, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hsub : (intWindow P).filter (fun n => ¬ Nat.Prime n) ⊆
      (Finset.Ioc 0 ⌊P + winLen P⌋₊).filter (fun n => ¬ Nat.Prime n) := by
    refine Finset.filter_subset_filter _ fun n hn => ?_
    have := (mem_intWindow hP).1 hn
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.le_floor this.2⟩
    have : (0 : ℝ) < n := by linarith [this.1]
    exact_mod_cast this
  calc ∑ n ∈ (intWindow P).filter (fun n => ¬ Nat.Prime n), ‖((Λ n : ℝ) : ℂ) * f n‖
      ≤ ∑ n ∈ (intWindow P).filter (fun n => ¬ Nat.Prime n), Λ n :=
        Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_right vonMangoldt_nonneg (hf n)
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊P + winLen P⌋₊).filter (fun n => ¬ Nat.Prime n), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ = Chebyshev.psi (P + winLen P) - Chebyshev.theta (P + winLen P) :=
        (Chebyshev.psi_sub_theta_eq_sum_not_prime _).symm
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)

/-- `log p` is within `L / P` of `log P` for `p` in the window. -/
theorem avg_weight {P : ℝ} (hP : 1 ≤ P) {p : ℕ} (hp : p ∈ intWindow P) :
    Real.log P ≤ Real.log p ∧ Real.log p ≤ Real.log P + winLen P / P := by
  have h := (mem_intWindow hP).1 hp
  have hP0 : 0 < P := by linarith
  have hp0 : (0 : ℝ) < p := by linarith [h.1]
  refine ⟨Real.log_le_log hP0 h.1, ?_⟩
  have h2 : Real.log p - Real.log P = Real.log (p / P) := (Real.log_div hp0.ne' hP0.ne').symm
  have h3 := Real.log_le_sub_one_of_pos (div_pos hp0 hP0)
  have h4 : (p : ℝ) / P ≤ (P + winLen P) / P := by gcongr; exact h.2
  have h5 : (P + winLen P) / P = 1 + winLen P / P := by field_simp
  linarith

/-- For `P` large, `log P ≥ K` and `32 log^n P ≤ √P`. -/
theorem avg_eventually (K : ℝ) (n : ℕ) : ∃ P₀ : ℝ, ∀ P, P₀ ≤ P →
    K ≤ Real.log P ∧ 32 * Real.log P ^ n ≤ Real.sqrt P := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ 32 * 2 ^ n * c = 1 :=
    ⟨1 / (32 * 2 ^ n), by positivity, by field_simp⟩
  have h0 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound hc0
  have h1 : ∀ᶠ s : ℝ in Filter.atTop, Real.log s ^ n ≤ c * s := by
    filter_upwards [h0, Filter.eventually_ge_atTop 0] with s hs h0
    have := (le_abs_self (Real.log s ^ n)).trans (by simpa [abs_of_nonneg h0] using hs)
    exact this
  have h2 := Real.tendsto_sqrt_atTop.eventually h1
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1
    (h2.and ((Filter.eventually_ge_atTop (Real.exp K)).and (Filter.eventually_gt_atTop 0)))
  refine ⟨P₀, fun P hP => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hP₀ P hP
  refine ⟨(Real.le_log_iff_exp_le hC).2 hB, ?_⟩
  have hlog : Real.log P = 2 * Real.log (Real.sqrt P) := by
    rw [Real.log_sqrt hC.le]; ring
  rw [hlog, mul_pow]
  calc 32 * (2 ^ n * Real.log (Real.sqrt P) ^ n)
      ≤ 32 * (2 ^ n * (c * Real.sqrt P)) := by gcongr
    _ = (32 * 2 ^ n * c) * Real.sqrt P := by ring
    _ = Real.sqrt P := by rw [hc, one_mul]

-- The proof is long enough to need a deeper recursion limit for the linters.
set_option maxRecDepth 4000 in
/-- **(3.7) from the `Λ`-weighted estimate**: if `∑ Λ(n) e(u n)` and `∑ Λ(n)` over the window are
within `C P / log^{202} P` of their integral and of `L`, then the average of `e(u p)` over the
primes of the window is within `1 / (2 log^{99} P)` of the average of `e(u t)` over the window. -/
theorem avg_of_lambda (C : ℝ) :
    ∃ P₂ : ℝ, ∀ (P : ℝ) (u : ℝ → ℝ), P₂ ≤ P →
      ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n) - ∫ t in P..(P + winLen P), eC (u t)‖ ≤
        C * P / Real.log P ^ (202 : ℝ) →
      ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) - ((winLen P : ℝ) : ℂ)‖ ≤
        C * P / Real.log P ^ (202 : ℝ) →
      ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)‖ ≤
        1 / (2 * Real.log P ^ (99 : ℝ)) := by
  obtain ⟨P₀, hP₀⟩ := avg_eventually (32 + |C|) 203
  refine ⟨P₀, fun P u hP hU hΛ => ?_⟩
  obtain ⟨hlog, hsq⟩ := hP₀ P hP
  have e100 : Real.log P ^ (100 : ℝ) = Real.log P ^ 100 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 100
  have e202 : Real.log P ^ (202 : ℝ) = Real.log P ^ 202 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 202
  have e99 : Real.log P ^ (99 : ℝ) = Real.log P ^ 99 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 99
  rw [e202] at hU hΛ
  rw [e99]
  have hLeq : winLen P = P / Real.log P ^ 100 := by rw [winLen, e100]
  set ℓ := Real.log P with hℓ
  have hℓ32 : 32 + |C| ≤ ℓ := hlog
  have hℓ1 : 1 ≤ ℓ := by linarith [abs_nonneg C]
  have hℓ0 : 0 < ℓ := by linarith
  have hP0 : 0 < P := by
    refine Real.sqrt_pos.1 (lt_of_lt_of_le ?_ hsq)
    positivity
  have hP1 : 1 < P := (Real.log_pos_iff hP0.le).1 (by linarith)
  have hd1 : 1 ≤ ℓ ^ 100 := one_le_pow₀ hℓ1
  have hLP : winLen P ≤ P := by rw [hLeq]; exact div_le_self hP0.le hd1
  have hL0 : 0 < winLen P := by rw [hLeq]; positivity
  have hδ0 : 0 ≤ winLen P / P := div_nonneg hL0.le hP0.le
  have hδeq : winLen P / P = 1 / ℓ ^ 100 := by rw [hLeq]; field_simp
  set Q : ℝ := 2 * Real.sqrt (P + winLen P) * Real.log (P + winLen P) with hQdef
  have hlog2 : Real.log (P + winLen P) ≤ 2 * ℓ := by
    have h1 : Real.log (P + winLen P) ≤ Real.log (2 * P) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hP0.ne', ← hℓ] at h1
    have := Real.log_two_lt_d9
    linarith
  have hsqrt : Real.sqrt (P + winLen P) ≤ 2 * Real.sqrt P := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hP0.le]
    nlinarith
  have hlogn : 0 ≤ Real.log (P + winLen P) := Real.log_nonneg (by linarith)
  have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) hlogn
  have hQle : Q ≤ P / (4 * ℓ ^ 202) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Q ≤ 8 * Real.sqrt P * ℓ :=
      calc Q = 2 * Real.sqrt (P + winLen P) * Real.log (P + winLen P) := rfl
        _ ≤ 2 * (2 * Real.sqrt P) * (2 * ℓ) := by gcongr
        _ = 8 * Real.sqrt P * ℓ := by ring
    calc Q * (4 * ℓ ^ 202) ≤ 8 * Real.sqrt P * ℓ * (4 * ℓ ^ 202) := by gcongr
      _ = Real.sqrt P * (32 * ℓ ^ 203) := by ring
      _ ≤ Real.sqrt P * Real.sqrt P := by gcongr
      _ = P := Real.mul_self_sqrt hP0.le
  have hs : 4 * (Q + C * P / ℓ ^ 202 + 2 * winLen P * (winLen P / P) / ℓ) ≤
      1 / (2 * ℓ ^ 99) * winLen P := by
    rw [hδeq, hLeq]
    have hm : 0 < P / ℓ ^ 202 := by positivity
    have hC : C ≤ |C| := le_abs_self C
    have hc : 1 + 4 * C + 8 * ℓ ≤ ℓ ^ 3 / 2 := by
      have h2 : 1024 ≤ ℓ ^ 2 := by nlinarith [abs_nonneg C]
      have h3 : 1024 * ℓ ≤ ℓ ^ 3 := by nlinarith
      linarith [abs_nonneg C]
    have e1 : C * P / ℓ ^ 202 = C * (P / ℓ ^ 202) := by ring
    have e2 : 2 * (P / ℓ ^ 100) * (1 / ℓ ^ 100) / ℓ = 2 * (P / ℓ ^ 202) * ℓ := by
      field_simp
    have e3 : 1 / (2 * ℓ ^ 99) * (P / ℓ ^ 100) = (P / ℓ ^ 202) * ℓ ^ 3 / 2 := by
      field_simp
    have hQ' : Q ≤ (P / ℓ ^ 202) / 4 := by
      refine hQle.trans (le_of_eq ?_)
      field_simp
    rw [e1, e2, e3]
    nlinarith [mul_le_mul_of_nonneg_left hc hm.le]
  rw [primeWindow_eq]
  set W := (intWindow P).filter Nat.Prime with hW
  have hτ1 : 1 / (2 * ℓ ^ 99) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ (n := 99) hℓ1
    linarith
  have hE0 : 0 ≤ C * P / ℓ ^ 202 := (norm_nonneg _).trans hΛ
  have hS : ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * (fun _ => (1 : ℂ)) n -
      ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * (fun _ => (1 : ℂ)) p‖ ≤ Q :=
    avg_primepower hP1.le (fun _ => (1 : ℂ)) (by simp)
  have hV : ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n) -
      ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p)‖ ≤ Q :=
    avg_primepower hP1.le (fun n => eC (u n)) (fun n => (norm_eC _).le)
  have hz : (ℓ : ℂ) * ∑ p ∈ W, eC (u p) - ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p) =
      ∑ p ∈ W, ((ℓ - Real.log p : ℝ) : ℂ) * eC (u p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  have ha : ‖∑ p ∈ W, ((ℓ - Real.log p : ℝ) : ℂ) * eC (u p)‖ ≤ W.card * (winLen P / P) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ W, ‖((ℓ - Real.log p : ℝ) : ℂ) * eC (u p)‖ ≤ ∑ p ∈ W, (winLen P / P) :=
          Finset.sum_le_sum fun p hp => by
            have hw := avg_weight hP1.le (Finset.mem_filter.1 hp).1
            rw [norm_mul, Complex.norm_real, norm_eC, mul_one, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hw.1, hw.2]
      _ = W.card * (winLen P / P) := by rw [Finset.sum_const, nsmul_eq_mul]
  refine avg_alg W.card ℓ (winLen P / P) (winLen P) Q (C * P / ℓ ^ 202)
    (∑ p ∈ W, Real.log p) _ _ _ hℓ0 hδ0 ?_ hQ0 hE0 hτ1 hL0 ?_ ?_ ?_ ?_ ?_ hs
  · rw [hδeq]
    have : 1 / ℓ ^ 100 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hd1
    linarith [abs_nonneg C]
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := P + winLen P)
      (C := 1) (f := fun t => eC (u t)) (fun t _ => (norm_eC _).le)
    simpa [abs_of_nonneg hL0.le] using this
  · have hsplit : (ℓ : ℂ) * ∑ p ∈ W, eC (u p) - ∫ t in P..(P + winLen P), eC (u t) =
        ((ℓ : ℂ) * ∑ p ∈ W, eC (u p) - ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p)) +
        (∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p) -
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n)) +
        (∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n) -
          ∫ t in P..(P + winLen P), eC (u t)) := by ring
    rw [hsplit, hz]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (∑ p ∈ W, ((ℓ - Real.log p : ℝ) : ℂ) * eC (u p))
      (∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p) -
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n))
    rw [norm_sub_rev (∑ p ∈ W, _)] at this
    linarith
  · have hΛ' : |∑ n ∈ intWindow P, Λ n - winLen P| ≤ C * P / ℓ ^ 202 := by
      have h1 : ((∑ n ∈ intWindow P, Λ n - winLen P : ℝ) : ℂ) =
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) - ((winLen P : ℝ) : ℂ) := by push_cast; rfl
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
      exact hΛ
    have hS' : |∑ n ∈ intWindow P, Λ n - ∑ p ∈ W, Real.log p| ≤ Q := by
      have h1 : ((∑ n ∈ intWindow P, Λ n - ∑ p ∈ W, Real.log p : ℝ) : ℂ) =
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * (fun _ => (1 : ℂ)) n -
          ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * (fun _ => (1 : ℂ)) p := by
        push_cast; simp
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
      exact hS
    rw [abs_le] at hΛ' hS' ⊢
    constructor <;> linarith [hΛ'.1, hΛ'.2, hS'.1, hS'.2]
  · have := Finset.card_nsmul_le_sum W (fun p => Real.log p) ℓ
      (fun p hp => (avg_weight hP1.le (Finset.mem_filter.1 hp).1).1)
    simpa [nsmul_eq_mul] using this
  · have := Finset.sum_le_card_nsmul W (fun p => Real.log p) (ℓ + winLen P / P)
      (fun p hp => (avg_weight hP1.le (Finset.mem_filter.1 hp).1).2)
    rw [nsmul_eq_mul] at this
    exact this

end Singmaster
