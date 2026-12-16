-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Statements
import Singmaster.MRSTT.Distance.Oscillatory
import Singmaster.MRSTT.Distance.Fourier

/-!
# Covariance estimates (MRSTT Proposition 3.2)

The covariance `cj P j N M` of `{N/p}` and `{M/p^j}` over the primes `p ∈ primeWindow P`, and
the tools for Proposition 3.2:

* `transfer`: `PrimeEquidistribution` (MRSTT (3.7)) at a fixed scale `P` (`TransferOK`);
* `cj_expansion`: the covariance through the truncated Fourier series of the sawtooth (3.5);
* `tauX`, `tauY`, `pair_two`: the exponential sums over the primes that appear in it, compared
  with the integrals over the interval (`Singmaster.MRSTT.Distance.Oscillatory`);
* `cj_two_le`: Proposition 3.2 (i), `|c_j(N, M)| ≪ log^{-2} P` for `j ≥ 2`.
-/

namespace Singmaster

open scoped Real

/-- Real average over a finite set. -/
noncomputable def avgR (W : Finset ℕ) (f : ℕ → ℝ) : ℝ := (W.card : ℝ)⁻¹ * ∑ p ∈ W, f p

/-- Covariance over a finite set. -/
noncomputable def covW (W : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  avgR W (fun p => f p * g p) - avgR W f * avgR W g

/-- The covariance `c_j(N, M)` of `{N/p}` and `{M/p^j}` over the primes `p` in `primeWindow P`. -/
noncomputable def cj (P : ℝ) (j : ℕ) (N M : ℝ) : ℝ :=
  covW (primeWindow P) (fun p => Int.fract (N / p)) (fun p => Int.fract (M / (p : ℝ) ^ j))

theorem avgR_const {W : Finset ℕ} (hW : W.Nonempty) (a : ℝ) : avgR W (fun _ => a) = a := by
  have : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  simp only [avgR, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem avgR_sub (W : Finset ℕ) (f g : ℕ → ℝ) :
    avgR W (fun p => f p - g p) = avgR W f - avgR W g := by
  simp only [avgR, Finset.sum_sub_distrib]; ring

theorem avgR_mul_const (W : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    avgR W (fun p => a * f p) = a * avgR W f := by
  simp only [avgR, ← Finset.mul_sum]; ring

theorem avgR_add (W : Finset ℕ) (f g : ℕ → ℝ) :
    avgR W (fun p => f p + g p) = avgR W f + avgR W g := by
  simp only [avgR, Finset.sum_add_distrib]; ring

theorem covW_sub_half {W : Finset ℕ} (hW : W.Nonempty) (f g : ℕ → ℝ) :
    covW W (fun p => 1 / 2 - f p) (fun p => 1 / 2 - g p) = covW W f g := by
  have h1 : avgR W (fun p => 1 / 2 - f p) = 1 / 2 - avgR W f := by
    rw [avgR_sub, avgR_const hW]
  have h2 : avgR W (fun p => 1 / 2 - g p) = 1 / 2 - avgR W g := by
    rw [avgR_sub, avgR_const hW]
  have h3 : avgR W (fun p => (1 / 2 - f p) * (1 / 2 - g p)) =
      1 / 4 - 1 / 2 * avgR W f - 1 / 2 * avgR W g + avgR W (fun p => f p * g p) := by
    have : (fun p => (1 / 2 - f p) * (1 / 2 - g p)) =
        fun p => ((1 / 4 - 1 / 2 * f p) - 1 / 2 * g p) + f p * g p := by
      funext p; ring
    rw [this, avgR_add, avgR_sub, avgR_sub, avgR_const hW, avgR_mul_const, avgR_mul_const]
  rw [covW, covW, h1, h2, h3]; ring

theorem cj_eq (P : ℝ) (hW : (primeWindow P).Nonempty) (j : ℕ) (N M : ℝ) :
    cj P j N M = avgR (primeWindow P) (fun p => saw (N / p) * saw (M / (p : ℝ) ^ j)) -
      avgR (primeWindow P) (fun p => saw (N / p)) *
        avgR (primeWindow P) (fun p => saw (M / (p : ℝ) ^ j)) := by
  rw [cj, ← covW_sub_half hW]
  rfl

theorem ofReal_avgR (W : Finset ℕ) (f : ℕ → ℝ) :
    ((avgR W f : ℝ) : ℂ) = avgC W (fun p => (f p : ℂ)) := by
  simp [avgR, avgC]

theorem norm_avgC_le {W : Finset ℕ} (hW : W.Nonempty) (f : ℕ → ℂ) (B : ℝ)
    (h : ∀ p ∈ W, ‖f p‖ ≤ B) : ‖avgC W f‖ ≤ B := by
  have hc : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  rw [avgC, norm_mul, norm_inv, Complex.norm_natCast]
  have := norm_sum_le W f
  have h2 : ∑ p ∈ W, ‖f p‖ ≤ ∑ p ∈ W, B := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  calc (W.card : ℝ)⁻¹ * ‖∑ p ∈ W, f p‖ ≤ (W.card : ℝ)⁻¹ * (W.card * B) :=
        mul_le_mul_of_nonneg_left (this.trans h2) (inv_nonneg.2 hc.le)
    _ = B := by field_simp

theorem Iavg_one {P : ℝ} (hP0 : 0 < P) (hL : 0 < Real.log P) :
    Iavg P (fun _ => 1) = 1 := by
  have hpos : 0 < P / Real.log P ^ (100 : ℝ) := by positivity
  rw [Iavg, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, Complex.real_smul, mul_one]
  rw [inv_mul_cancel₀]
  exact_mod_cast hpos.ne'

/-- Transfer of `PrimeEquidistribution` to `avgC` / `Iavg`, together with nonemptiness of the
window. -/
theorem transfer (hE : PrimeEquidistribution) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ P₀ : ℝ, Real.exp 4 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      (primeWindow P).Nonempty ∧
      ∀ (N' M' : ℝ) (j : ℕ), 1 ≤ j →
        |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        ‖avgC (primeWindow P) (fun p => eC (N' / p + M' / (p : ℝ) ^ j)) -
          Iavg P (fun t => eC (N' / t + M' / t ^ j))‖ ≤ 1 / Real.log P ^ (99 : ℝ) := by
  obtain ⟨P₁, hP₁⟩ := hE η h0 h1
  refine ⟨max P₁ (Real.exp 4), le_max_right _ _, fun P hP => ?_⟩
  have hPe : Real.exp 4 ≤ P := (le_max_right _ _).trans hP
  have hPP : P₁ ≤ P := (le_max_left _ _).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hPe
  have hL : 4 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 4) hPe
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log P := by linarith
  have hmain : ∀ (N' M' : ℝ) (j : ℕ), 1 ≤ j →
        |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        ‖avgC (primeWindow P) (fun p => eC (N' / p + M' / (p : ℝ) ^ j)) -
          Iavg P (fun t => eC (N' / t + M' / t ^ j))‖ ≤ 1 / Real.log P ^ (99 : ℝ) :=
    fun N' M' j hj hN hM => hP₁ P N' M' j hPP hj hN hM
  refine ⟨?_, hmain⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h := hmain 0 0 1 le_rfl (by simp [(Real.exp_pos _).le]) (by simp [(Real.exp_pos _).le])
  have e1 : (fun p : ℕ => eC ((0 : ℝ) / p + 0 / (p : ℝ) ^ 1)) = fun _ => 1 := by
    funext p; simp [eC]
  have e2 : (fun t : ℝ => eC ((0 : ℝ) / t + 0 / t ^ 1)) = fun _ => 1 := by
    funext t; simp [eC]
  rw [e1, e2, Iavg_one hP0 hL0, hne] at h
  have h0' : avgC (∅ : Finset ℕ) (fun _ => (1 : ℂ)) = 0 := by simp [avgC]
  rw [h0', zero_sub, norm_neg, norm_one] at h
  have : (1 : ℝ) < Real.log P ^ (99 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  rw [le_div_iff₀ (by linarith)] at h
  linarith

theorem abs_saw_le (x : ℝ) : |saw x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [saw, abs_le]; constructor <;> linarith

theorem cj_expansion {P : ℝ} (hW : (primeWindow P).Nonempty) (j : ℕ) (N M : ℝ) (R : ℕ)
    (hR : 1 ≤ R) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hX : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ τ)
    (hY : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤ τ) :
    ‖(cj P j N M : ℂ) +
      ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
      300 / R + 400 * τ + ((72 * (R : ℝ) ^ 2 + 24) * τ + 25 / R) / 2 := by
  have hRle : (R : ℤ) ≤ 36 * (R : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hR : (1 : ℤ) ≤ R)]
  have hX' : ∀ d : ℤ, d ≠ 0 → |d| < R →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ τ :=
    fun d hd h => hX d hd (by omega)
  have hY' : ∀ d : ℤ, d ≠ 0 → |d| < R →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤ τ :=
    fun d hd h => hY d hd (by omega)
  have h1 := norm_avgC_saw_mul_saw_add_le (primeWindow P) hW (fun p => N / p)
    (fun p => M / (p : ℝ) ^ j) R hR τ hτ0 hX' hY'
  have h2 := norm_avgC_saw_le (primeWindow P) hW (fun p => N / p) R hR τ hτ0 hX
  have h3 : ‖avgC (primeWindow P) (fun p => ((saw (M / (p : ℝ) ^ j) : ℝ) : ℂ))‖ ≤ 1 / 2 :=
    norm_avgC_le hW _ _ fun p _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le _
  have hc : (cj P j N M : ℂ) =
      avgC (primeWindow P) (fun p => ((saw (N / p) * saw (M / (p : ℝ) ^ j) : ℝ) : ℂ)) -
        avgC (primeWindow P) (fun p => ((saw (N / p) : ℝ) : ℂ)) *
          avgC (primeWindow P) (fun p => ((saw (M / (p : ℝ) ^ j) : ℝ) : ℂ)) := by
    rw [cj_eq P hW, Complex.ofReal_sub, Complex.ofReal_mul, ofReal_avgR, ofReal_avgR, ofReal_avgR]
  rw [hc, sub_add_eq_add_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h4 : ‖avgC (primeWindow P) (fun p => ((saw (N / p) : ℝ) : ℂ))‖ *
      ‖avgC (primeWindow P) (fun p => ((saw (M / (p : ℝ) ^ j) : ℝ) : ℂ))‖ ≤
      ((72 * (R : ℝ) ^ 2 + 24) * τ + 25 / R) * (1 / 2) :=
    mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  linarith

/-- The consequence of `PrimeEquidistribution` used below, at a fixed `P`. -/
def TransferOK (P η : ℝ) : Prop :=
  ∀ (N' M' : ℝ) (j : ℕ), 1 ≤ j →
    |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
    |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
    ‖avgC (primeWindow P) (fun p => eC (N' / p + M' / (p : ℝ) ^ j)) -
      Iavg P (fun t => eC (N' / t + M' / t ^ j))‖ ≤ 1 / Real.log P ^ (99 : ℝ)

theorem one_div_rpow_le {L a b : ℝ} (hL : 1 ≤ L) (hab : a ≤ b) :
    1 / L ^ b ≤ 1 / L ^ a := by
  have h0 : 0 < L := by linarith
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h0 a)
    (Real.rpow_le_rpow_of_exponent_le hL hab)

theorem tauX {P η : ℝ} (hT : TransferOK P η) (hP0 : 0 < P) (hL : 4 ≤ Real.log P) {N : ℝ}
    (hN : P * Real.log P ^ (1000 : ℝ) ≤ |N|) {d : ℤ} (hd : d ≠ 0)
    (hB : |(d : ℝ) * N| ≤ Real.exp (Real.log P ^ (3 / 2 - η))) :
    ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ 17 / Real.log P ^ (99 : ℝ) := by
  have h1 := hT (d * N) 0 1 le_rfl hB (by simp [(Real.exp_pos _).le])
  have e1 : (fun p : ℕ => eC ((d : ℝ) * N / p + 0 / (p : ℝ) ^ 1)) =
      fun p : ℕ => eC ((d : ℝ) * (N / p)) := by
    funext p; simp [mul_div_assoc]
  have e2 : (fun t : ℝ => eC ((d : ℝ) * N / t + 0 / t ^ 1)) =
      fun t : ℝ => eC (((d : ℝ) * N) / t ^ 1) := by
    funext t; simp
  rw [e1, e2] at h1
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
  have h2 := norm_Iavg_pow_le hP0 hL (j := 1) le_rfl (by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)) (M := d * N) (by
    rw [pow_one, abs_mul]
    calc P * Real.log P ^ (1000 : ℝ) ≤ |N| := hN
      _ = 1 * |N| := (one_mul _).symm
      _ ≤ |(d : ℝ)| * |N| := mul_le_mul_of_nonneg_right hd1 (abs_nonneg _))
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have h3 : 16 / Real.log P ^ (900 : ℝ) ≤ 16 / Real.log P ^ (99 : ℝ) := by
    have := one_div_rpow_le hL1 (show (99 : ℝ) ≤ 900 by norm_num)
    rw [div_eq_mul_one_div 16, div_eq_mul_one_div 16]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  calc ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖
      ≤ ‖avgC (primeWindow P) (fun p => eC (d * (N / p))) -
          Iavg P (fun t => eC (((d : ℝ) * N) / t ^ 1))‖ +
          ‖Iavg P (fun t => eC (((d : ℝ) * N) / t ^ 1))‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 / Real.log P ^ (99 : ℝ) + 16 / Real.log P ^ (900 : ℝ) := add_le_add h1 h2
    _ ≤ 17 / Real.log P ^ (99 : ℝ) := by
        have : 17 / Real.log P ^ (99 : ℝ) = 1 / Real.log P ^ (99 : ℝ) +
            16 / Real.log P ^ (99 : ℝ) := by ring
        linarith

theorem card_freqs (N0 : ℕ) : (freqs N0).card = 2 * N0 := by
  rw [freqs, Finset.card_erase_of_mem (by simp), Int.card_Icc]
  omega

theorem mem_freqs {N0 : ℕ} {k : ℤ} : k ∈ freqs N0 ↔ k ≠ 0 ∧ |k| ≤ N0 := by
  simp [freqs, abs_le, and_comm, and_assoc]

theorem tiny_poly {L : ℝ} (hL : 100 ≤ L) : L ^ 8 / L ^ (99 : ℝ) ≤ 1 / (10 ^ 12 * L ^ 2) := by
  have h0 : 0 < L := by linarith
  have h1 : L ^ (99 : ℝ) = L ^ 10 * L ^ (89 : ℝ) := by
    rw [show (99 : ℝ) = ((10 : ℕ) : ℝ) + 89 by norm_num, Real.rpow_add h0, Real.rpow_natCast]
  have h2 : (100 : ℝ) ^ 6 ≤ L ^ (89 : ℝ) := by
    calc (100 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL 6
      _ = L ^ (6 : ℝ) := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ L ^ (89 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (10 : ℝ) ^ 12 ≤ L ^ (89 : ℝ) := by norm_num at h2 ⊢; linarith
  have h4 : 0 < L ^ 8 * L ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]

theorem tauY {P η : ℝ} (hT : TransferOK P η) (hP0 : 0 < P) (hL : 4 ≤ Real.log P) {j : ℕ}
    (hj : 1 ≤ j) (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) {d : ℤ} (hd : d ≠ 0)
    (hB : |(d : ℝ) * M| ≤ Real.exp (Real.log P ^ (3 / 2 - η))) :
    ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤
      17 / Real.log P ^ (99 : ℝ) := by
  have h1 := hT 0 (d * M) j hj (by simp [(Real.exp_pos _).le]) hB
  have e1 : (fun p : ℕ => eC ((0 : ℝ) / p + (d : ℝ) * M / (p : ℝ) ^ j)) =
      fun p : ℕ => eC ((d : ℝ) * (M / (p : ℝ) ^ j)) := by
    funext p; simp [mul_div_assoc]
  have e2 : (fun t : ℝ => eC ((0 : ℝ) / t + (d : ℝ) * M / t ^ j)) =
      fun t : ℝ => eC (((d : ℝ) * M) / t ^ j) := by
    funext t; simp
  rw [e1, e2] at h1
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
  have h2 := norm_Iavg_pow_le hP0 hL hj hjL (M := d * M) (by
    rw [abs_mul]
    calc P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M| := hM
      _ = 1 * |M| := (one_mul _).symm
      _ ≤ |(d : ℝ)| * |M| := mul_le_mul_of_nonneg_right hd1 (abs_nonneg _))
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have h3 : 16 / Real.log P ^ (900 : ℝ) ≤ 16 / Real.log P ^ (99 : ℝ) := by
    have := one_div_rpow_le hL1 (show (99 : ℝ) ≤ 900 by norm_num)
    rw [div_eq_mul_one_div 16, div_eq_mul_one_div 16]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  calc ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖
      ≤ ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j))) -
          Iavg P (fun t => eC (((d : ℝ) * M) / t ^ j))‖ +
          ‖Iavg P (fun t => eC (((d : ℝ) * M) / t ^ j))‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 / Real.log P ^ (99 : ℝ) + 16 / Real.log P ^ (900 : ℝ) := add_le_add h1 h2
    _ ≤ 17 / Real.log P ^ (99 : ℝ) := by
        have : 17 / Real.log P ^ (99 : ℝ) = 1 / Real.log P ^ (99 : ℝ) +
            16 / Real.log P ^ (99 : ℝ) := by ring
        linarith

theorem pair_two {P η : ℝ} (hT : TransferOK P η) (hP0 : 0 < P) (hL : 4 ≤ Real.log P) {j : ℕ}
    (hj : 2 ≤ j) (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {N M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) {k l : ℤ} (hl : l ≠ 0)
    (hBk : |(k : ℝ) * N| ≤ Real.exp (Real.log P ^ (3 / 2 - η)))
    (hBl : |(l : ℝ) * M| ≤ Real.exp (Real.log P ^ (3 / 2 - η))) :
    ‖avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
      41 / Real.log P ^ (99 : ℝ) := by
  have h1 := hT (k * N) (l * M) j (by omega) hBk hBl
  have e1 : (fun p : ℕ => eC ((k : ℝ) * N / p + (l : ℝ) * M / (p : ℝ) ^ j)) =
      fun p : ℕ => eC ((k : ℝ) * (N / p) + (l : ℝ) * (M / (p : ℝ) ^ j)) := by
    funext p; simp [mul_div_assoc]
  rw [e1] at h1
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl
  have h2 := norm_Iavg_two_le hP0 hL hj hjL (k * N) (M := l * M) (by
    rw [abs_mul]
    calc P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M| := hM
      _ = 1 * |M| := (one_mul _).symm
      _ ≤ |(l : ℝ)| * |M| := mul_le_mul_of_nonneg_right hl1 (abs_nonneg _))
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have h3 : 40 / Real.log P ^ (400 : ℝ) ≤ 40 / Real.log P ^ (99 : ℝ) := by
    have := one_div_rpow_le hL1 (show (99 : ℝ) ≤ 400 by norm_num)
    rw [div_eq_mul_one_div 40, div_eq_mul_one_div 40]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  calc ‖avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖
      ≤ ‖avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j))) -
          Iavg P (fun t => eC (((k : ℝ) * N) / t + ((l : ℝ) * M) / t ^ j))‖ +
          ‖Iavg P (fun t => eC (((k : ℝ) * N) / t + ((l : ℝ) * M) / t ^ j))‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ 1 / Real.log P ^ (99 : ℝ) + 40 / Real.log P ^ (400 : ℝ) := add_le_add h1 h2
    _ ≤ 41 / Real.log P ^ (99 : ℝ) := by
        have : 41 / Real.log P ^ (99 : ℝ) = 1 / Real.log P ^ (99 : ℝ) +
            40 / Real.log P ^ (99 : ℝ) := by ring
        linarith

theorem freq_bound {L η D : ℝ} (hD : 1 ≤ D) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ Real.exp (L ^ (3 / 2 - 2 * η)))
    (hf : Real.log D + L ^ (3 / 2 - 2 * η) ≤ L ^ (3 / 2 - η)) {d : ℤ}
    (hd : |(d : ℝ)| ≤ D) : |(d : ℝ) * N| ≤ Real.exp (L ^ (3 / 2 - η)) := by
  rw [abs_mul, abs_of_nonneg hN0]
  calc |(d : ℝ)| * N ≤ D * Real.exp (L ^ (3 / 2 - 2 * η)) :=
        mul_le_mul hd hN hN0 (by linarith)
    _ = Real.exp (Real.log D + L ^ (3 / 2 - 2 * η)) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp (L ^ (3 / 2 - η)) := Real.exp_le_exp.2 hf

theorem mem_primeWindow {P : ℝ} {p : ℕ} (hp : p ∈ primeWindow P) : P ≤ p ∧ p.Prime := by
  rw [primeWindow, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨Nat.ceil_le.1 hp.1.1, hp.2⟩

theorem avgR_mono {W : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ p ∈ W, f p ≤ g p) :
    avgR W f ≤ avgR W g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem avgR_nonneg {W : Finset ℕ} {f : ℕ → ℝ} (h : ∀ p ∈ W, 0 ≤ f p) : 0 ≤ avgR W f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg h)

theorem avgR_le_of_le {W : Finset ℕ} (hW : W.Nonempty) {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ p ∈ W, f p ≤ B) : avgR W f ≤ B := by
  have := avgR_mono (g := fun _ => B) h
  rwa [avgR_const hW] at this

theorem abs_covW_le {W : Finset ℕ} (hW : W.Nonempty) {f g : ℕ → ℝ} {ε : ℝ}
    (hf : ∀ p ∈ W, 0 ≤ f p ∧ f p ≤ ε) (hg : ∀ p ∈ W, 0 ≤ g p ∧ g p ≤ 1) :
    |covW W f g| ≤ ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨p, hp⟩ := hW
    exact (hf p hp).1.trans (hf p hp).2
  have hg0 : 0 ≤ avgR W g := avgR_nonneg fun p hp => (hg p hp).1
  have hg1 : avgR W g ≤ 1 := avgR_le_of_le hW fun p hp => (hg p hp).2
  have hf0 : 0 ≤ avgR W f := avgR_nonneg fun p hp => (hf p hp).1
  have hf1 : avgR W f ≤ ε := avgR_le_of_le hW fun p hp => (hf p hp).2
  have h1 : 0 ≤ avgR W (fun p => f p * g p) := avgR_nonneg fun p hp =>
    mul_nonneg (hf p hp).1 (hg p hp).1
  have h2 : avgR W (fun p => f p * g p) ≤ ε * avgR W g := by
    have := avgR_mono (W := W) (f := fun p => f p * g p) (g := fun p => ε * g p) fun p hp =>
      mul_le_mul_of_nonneg_right (hf p hp).2 (hg p hp).1
    rwa [avgR_mul_const] at this
  have h3 : avgR W f * avgR W g ≤ ε * avgR W g := mul_le_mul_of_nonneg_right hf1 hg0
  have h4 : 0 ≤ avgR W f * avgR W g := mul_nonneg hf0 hg0
  have h5 : ε * avgR W g ≤ ε := by nlinarith
  rw [covW, abs_le]; constructor <;> nlinarith

theorem covW_comm (W : Finset ℕ) (f g : ℕ → ℝ) : covW W f g = covW W g f := by
  simp only [covW, mul_comm]

theorem fract_div_le {x : ℝ} {ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ε) (hε : ε < 1) :
    0 ≤ Int.fract x ∧ Int.fract x ≤ ε := by
  have : Int.fract x = x := Int.fract_eq_self.2 ⟨hx0, by linarith⟩
  rw [this]; exact ⟨hx0, hx⟩

theorem cj_small_left {P : ℝ} (hW : (primeWindow P).Nonempty) (hP0 : 0 < P)
    (hL : 4 ≤ Real.log P) (j : ℕ) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ P / Real.log P ^ (1000 : ℝ)) (M : ℝ) :
    |cj P j N M| ≤ 1 / Real.log P ^ (1000 : ℝ) := by
  have hLp : 1 < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hlt : 1 / Real.log P ^ (1000 : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; exact hLp
  refine abs_covW_le hW (fun p hp => ?_) (fun p hp => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨hpP, -⟩ := mem_primeWindow hp
  have hpp : 0 < (p : ℝ) := lt_of_lt_of_le hP0 hpP
  apply fract_div_le (div_nonneg hN0 hpp.le) _ hlt
  calc N / p ≤ N / P := div_le_div_of_nonneg_left hN0 hP0 hpP
    _ ≤ P / Real.log P ^ (1000 : ℝ) / P := div_le_div_of_nonneg_right hN hP0.le
    _ = 1 / Real.log P ^ (1000 : ℝ) := by field_simp

theorem cj_small_right {P : ℝ} (hW : (primeWindow P).Nonempty) (hP0 : 0 < P)
    (hL : 4 ≤ Real.log P) (j : ℕ) (N : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M ≤ P ^ j / Real.log P ^ (1000 : ℝ)) :
    |cj P j N M| ≤ 1 / Real.log P ^ (1000 : ℝ) := by
  have hLp : 1 < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hlt : 1 / Real.log P ^ (1000 : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; exact hLp
  have : cj P j N M = covW (primeWindow P) (fun p => Int.fract (M / (p : ℝ) ^ j))
      (fun p => Int.fract (N / p)) := covW_comm _ _ _
  rw [this]
  refine abs_covW_le hW (fun p hp => ?_) (fun p hp => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨hpP, -⟩ := mem_primeWindow hp
  have hpp : 0 < (p : ℝ) := lt_of_lt_of_le hP0 hpP
  have hpj : P ^ j ≤ (p : ℝ) ^ j := pow_le_pow_left₀ hP0.le hpP j
  have hPj : 0 < P ^ j := pow_pos hP0 j
  apply fract_div_le (div_nonneg hM0 (pow_pos hpp j).le) _ hlt
  calc M / (p : ℝ) ^ j ≤ M / P ^ j := div_le_div_of_nonneg_left hM0 hPj hpj
    _ ≤ P ^ j / Real.log P ^ (1000 : ℝ) / P ^ j := div_le_div_of_nonneg_right hM hPj.le
    _ = 1 / Real.log P ^ (1000 : ℝ) := by field_simp

theorem abs_coeff_le {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) :
    ‖((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, div_le_one (by positivity)]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)]
  have : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul hk1 hl1 zero_le_one (by linarith)]

theorem small_le {L : ℝ} (hL : 1 ≤ L) : 1 / L ^ (1000 : ℝ) ≤ 400 / L ^ 2 := by
  have h := one_div_rpow_le hL (show (2 : ℝ) ≤ 1000 by norm_num)
  have h2 : L ^ (2 : ℝ) = L ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2] at h
  have : 0 ≤ 1 / L ^ 2 := by positivity
  calc 1 / L ^ (1000 : ℝ) ≤ 1 / L ^ 2 := h
    _ ≤ 400 / L ^ 2 := by
        rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num

theorem cj_two_le {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P)
    (hf : Real.log (36 * (⌈Real.log P ^ 2⌉₊ : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    {j : ℕ} (hj : 2 ≤ j) (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {N M : ℝ}
    (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hNd : N ≤ P / Real.log P ^ (1000 : ℝ) ∨ P * Real.log P ^ (1000 : ℝ) ≤ N)
    (hMd : M ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨ P ^ j * Real.log P ^ (1000 : ℝ) ≤ M) :
    |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
  set L := Real.log P with hLdef
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL4 : (4 : ℝ) ≤ L := by linarith
  rcases hNd with hNs | hNl
  · exact (cj_small_left hW hP0 hL4 j hN0 hNs M).trans (small_le hL1)
  rcases hMd with hMs | hMl
  · exact (cj_small_right hW hP0 hL4 j N hM0 hMs).trans (small_le hL1)
  set R : ℕ := ⌈L ^ 2⌉₊ with hRdef
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hRge : L ^ 2 ≤ (R : ℝ) := Nat.le_ceil _
  have hRle : (R : ℝ) ≤ 2 * L ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 2 by positivity)
    linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := hL2.trans hRge
    exact_mod_cast this
  have hRpos : (0 : ℝ) < R := by linarith
  have hD1 : (1 : ℝ) ≤ 36 * (R : ℝ) ^ 2 := by nlinarith
  have hcast : ∀ d : ℤ, |d| ≤ 36 * (R : ℤ) ^ 2 → |(d : ℝ)| ≤ 36 * (R : ℝ) ^ 2 := by
    intro d hd
    have : ((|d| : ℤ) : ℝ) ≤ ((36 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hd
    simpa [Int.cast_abs] using this
  have hNabs : P * L ^ (1000 : ℝ) ≤ |N| := by rwa [abs_of_nonneg hN0]
  have hMabs : P ^ j * L ^ (1000 : ℝ) ≤ |M| := by rwa [abs_of_nonneg hM0]
  have hX : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauX hT hP0 hL4 hNabs hd (freq_bound hD1 hN0 hN hf (hcast d hdb))
  have hY : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauY hT hP0 hL4 (by omega) hjL hMabs hd
      (freq_bound hD1 hM0 hM hf (hcast d hdb))
  have hexp := cj_expansion hW j N M R hR1 (17 / L ^ (99 : ℝ)) (by positivity) hX hY
  -- the double sum
  have hsum : ‖∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
      ((2 * (36 * (R : ℝ) ^ 2)) ^ 2) * (41 / L ^ (99 : ℝ)) := by
    have hterm : ∀ k ∈ freqs (36 * R ^ 2), ∀ l ∈ freqs (36 * R ^ 2),
        ‖((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
          41 / L ^ (99 : ℝ) := by
      intro k hk l hl
      obtain ⟨hk0, hkb⟩ := mem_freqs.1 hk
      obtain ⟨hl0, hlb⟩ := mem_freqs.1 hl
      have hkb' : |k| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hkb
      have hlb' : |l| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hlb
      rw [norm_mul]
      calc ‖((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ)‖ * _ ≤ 1 * (41 / L ^ (99 : ℝ)) :=
            mul_le_mul (abs_coeff_le hk0 hl0)
              (pair_two hT hP0 hL4 hj hjL hMabs hl0 (freq_bound hD1 hN0 hN hf (hcast k hkb'))
                (freq_bound hD1 hM0 hM hf (hcast l hlb'))) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ‖∑ l ∈ freqs (36 * R ^ 2),
          ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
            avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2), (41 / L ^ (99 : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => hterm k hk l hl)
      _ = ((2 * (36 * (R : ℝ) ^ 2)) ^ 2) * (41 / L ^ (99 : ℝ)) := by
          simp only [Finset.sum_const, card_freqs, nsmul_eq_mul]
          push_cast; ring
  have hcj : |cj P j N M| ≤
      ‖(cj P j N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ +
      ‖∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact norm_le_add_norm_add _ _
  -- arithmetic
  set u : ℝ := 1 / L ^ (99 : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hw : L ^ 8 * u ≤ 1 / L ^ 2 / 10 ^ 12 := by
    have := tiny_poly (show 100 ≤ L from hL)
    rw [hu, ← div_eq_mul_one_div]
    calc L ^ 8 / L ^ (99 : ℝ) ≤ 1 / (10 ^ 12 * L ^ 2) := this
      _ = 1 / L ^ 2 / 10 ^ 12 := by field_simp
  have hinvR : 1 / (R : ℝ) ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (by positivity) hRge
  have hs : (R : ℝ) ^ 2 ≤ 4 * L ^ 4 := by nlinarith
  have hs2 : ((R : ℝ) ^ 2) ^ 2 ≤ 16 * L ^ 8 := by
    have : ((R : ℝ) ^ 2) ^ 2 ≤ (4 * L ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith
  have hL8 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ hL1
  have hL48 : L ^ 4 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have f1 : u ≤ L ^ 8 * u := by
    have := mul_le_mul_of_nonneg_right hL8 hu0
    linarith
  have f2 : (R : ℝ) ^ 2 * u ≤ 4 * (L ^ 8 * u) := by
    have h1 := mul_le_mul_of_nonneg_right hs hu0
    have h2 := mul_le_mul_of_nonneg_right hL48 hu0
    linarith
  have f3 : ((R : ℝ) ^ 2) ^ 2 * u ≤ 16 * (L ^ 8 * u) := by
    have := mul_le_mul_of_nonneg_right hs2 hu0
    linarith
  have hv : 0 ≤ 1 / L ^ 2 := by positivity
  have e17 : 17 / L ^ (99 : ℝ) = 17 * u := by rw [hu]; ring
  have e41 : 41 / L ^ (99 : ℝ) = 41 * u := by rw [hu]; ring
  rw [e17] at hexp
  rw [e41] at hsum
  have e300 : 300 / (R : ℝ) = 300 * (1 / R) := by ring
  have e25 : 25 / (R : ℝ) = 25 * (1 / R) := by ring
  rw [e300, e25] at hexp
  have e400 : 400 / L ^ 2 = 400 * (1 / L ^ 2) := by ring
  rw [e400]
  have hexpand : (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (41 * u) = 5184 * 41 * (((R : ℝ) ^ 2) ^ 2 * u) := by
    ring
  rw [hexpand] at hsum
  have : (72 * (R : ℝ) ^ 2 + 24) * (17 * u) = 72 * 17 * ((R : ℝ) ^ 2 * u) + 24 * 17 * u := by ring
  nlinarith [mul_le_mul_of_nonneg_left hinvR (show (0 : ℝ) ≤ 300 by norm_num),
    mul_le_mul_of_nonneg_left hinvR (show (0 : ℝ) ≤ 25 by norm_num)]

end Singmaster
