-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Distance.Covariance
import Singmaster.MRSTT.Distance.IndexSets
import Singmaster.MRSTT.Distance.Basel

/-!
# Covariance estimates for `j = 1` (MRSTT Proposition 3.2 (ii)–(iv))

For `j = 1` the Fourier expansion of the covariance is
`c_1(N, M) ≈ -∑_{0 < |k|, |l| ≤ N₀} (4π² k l)⁻¹ avg_{t ∈ I} e((k N + l M)/t)`
(`cj_one_approx`). The terms with `|k N + l M|` small are the multiples `κ (a, -b)` of one
coprime pair with `a N ≈ b M` (`Distance.IndexSets`); their sum is the partial Basel sum
`≈ 1/(12 a b)` (`Distance.Basel`). The other terms are small by
`Distance.Oscillatory`. `cj_one_core` states (ii)–(iv) at a fixed `P` with all largeness
conditions as hypotheses.
-/

namespace Singmaster

open scoped Real

/-- Coefficient `1/(4π² k l)` of the Fourier double sum. -/
noncomputable def covCoeff (k l : ℤ) : ℝ := 1 / (4 * π ^ 2 * (k : ℝ) * l)

theorem cj_one_approx {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (R : ℕ) (hR1 : 1 ≤ R)
    (hf : Real.log (36 * (R : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    {N M : ℝ} (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hNL : P * Real.log P ^ (1000 : ℝ) ≤ N) (hML : P * Real.log P ^ (1000 : ℝ) ≤ M) :
    ‖(cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))‖ ≤
      300 / R + 400 * (17 / Real.log P ^ (99 : ℝ)) +
        ((72 * (R : ℝ) ^ 2 + 24) * (17 / Real.log P ^ (99 : ℝ)) + 25 / R) / 2 +
        (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / Real.log P ^ (99 : ℝ)) := by
  set L := Real.log P with hLdef
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hD1 : (1 : ℝ) ≤ 36 * (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    nlinarith
  have hcast : ∀ d : ℤ, |d| ≤ 36 * (R : ℤ) ^ 2 → |(d : ℝ)| ≤ 36 * (R : ℝ) ^ 2 := by
    intro d hd
    have : ((|d| : ℤ) : ℝ) ≤ ((36 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hd
    simpa [Int.cast_abs] using this
  have hNabs : P * L ^ (1000 : ℝ) ≤ |N| := by rwa [abs_of_nonneg hN0]
  have hMabs : P ^ 1 * L ^ (1000 : ℝ) ≤ |M| := by rwa [pow_one, abs_of_nonneg hM0]
  have hj1 : ((1 : ℕ) : ℝ) ≤ L ^ (99 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hX : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauX hT hP0 hL4 hNabs hd (freq_bound hD1 hN0 hN hf (hcast d hdb))
  have hY : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ 1)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauY hT hP0 hL4 le_rfl hj1 hMabs hd
      (freq_bound hD1 hM0 hM hf (hcast d hdb))
  have hexp := cj_expansion hW 1 N M R hR1 (17 / L ^ (99 : ℝ)) (by positivity) hX hY
  have hterm : ∀ k ∈ freqs (36 * R ^ 2), ∀ l ∈ freqs (36 * R ^ 2),
      ‖(covCoeff k l : ℂ) * (avgC (primeWindow P)
          (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
        Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)))‖ ≤ 1 / L ^ (99 : ℝ) := by
    intro k hk l hl
    obtain ⟨hk0, hkb⟩ := mem_freqs.1 hk
    obtain ⟨hl0, hlb⟩ := mem_freqs.1 hl
    have hkb' : |k| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hkb
    have hlb' : |l| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hlb
    have h1 := hT (k * N) (l * M) 1 le_rfl (freq_bound hD1 hN0 hN hf (hcast k hkb'))
      (freq_bound hD1 hM0 hM hf (hcast l hlb'))
    have e1 : (fun p : ℕ => eC ((k : ℝ) * N / p + (l : ℝ) * M / (p : ℝ) ^ 1)) =
        fun p : ℕ => eC ((k : ℝ) * (N / p) + (l : ℝ) * (M / (p : ℝ) ^ 1)) := by
      funext p; simp [mul_div_assoc]
    have e2 : (fun t : ℝ => eC ((k : ℝ) * N / t + (l : ℝ) * M / t ^ 1)) =
        fun t : ℝ => eC (((k : ℝ) * N + l * M) / t) := by
      funext t; simp [add_div]
    rw [e1, e2] at h1
    rw [norm_mul]
    calc ‖(covCoeff k l : ℂ)‖ * _ ≤ 1 * (1 / L ^ (99 : ℝ)) :=
          mul_le_mul (abs_coeff_le hk0 hl0) h1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum : ‖∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
      (covCoeff k l : ℂ) * (avgC (primeWindow P)
          (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
        Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)))‖ ≤
      (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / L ^ (99 : ℝ)) := by
    calc _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ‖∑ l ∈ freqs (36 * R ^ 2),
          (covCoeff k l : ℂ) * (avgC (primeWindow P)
            (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
          Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2), (1 / L ^ (99 : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => hterm k hk l hl)
      _ = (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / L ^ (99 : ℝ)) := by
          simp only [Finset.sum_const, card_freqs, nsmul_eq_mul]
          push_cast; ring
  have hsplit : (cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)) =
      ((cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1)))) -
      ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * (avgC (primeWindow P)
          (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
        Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))) := by
    simp only [covCoeff, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem sum_Iavg_eval {P : ℝ} (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (N0 : ℕ) {N M : ℝ}
    (H : ∀ k l : ℤ, |k| ≤ N0 → |l| ≤ N0 →
      |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) :
    ‖∑ k ∈ freqs N0, ∑ l ∈ freqs N0,
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)) -
      ∑ kl ∈ (freqs N0 ×ˢ freqs N0).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        (covCoeff kl.1 kl.2 : ℂ)‖ ≤
      (2 * (N0 : ℝ)) ^ 2 * (7 / Real.log P ^ (1000 : ℝ) + 16 / Real.log P ^ (900 : ℝ)) := by
  set L := Real.log P with hLdef
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  rw [Finset.sum_filter, ← Finset.sum_product' (f := fun k l =>
      (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hpair : ∀ x ∈ freqs N0 ×ˢ freqs N0,
      ‖(covCoeff x.1 x.2 : ℂ) * Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t)) -
        (if |(x.1 : ℝ) * N + x.2 * M| ≤ P / L ^ (1000 : ℝ) then (covCoeff x.1 x.2 : ℂ)
          else 0)‖ ≤ 7 / L ^ (1000 : ℝ) + 16 / L ^ (900 : ℝ) := by
    intro x hx
    obtain ⟨hk, hl⟩ := Finset.mem_product.1 hx
    obtain ⟨hk0, hkb⟩ := mem_freqs.1 hk
    obtain ⟨hl0, hlb⟩ := mem_freqs.1 hl
    have hc := abs_coeff_le hk0 hl0
    have hc' : ‖(covCoeff x.1 x.2 : ℂ)‖ ≤ 1 := hc
    have h900 : 0 ≤ 16 / L ^ (900 : ℝ) := by positivity
    have h1000 : 0 ≤ 7 / L ^ (1000 : ℝ) := by positivity
    split_ifs with hs
    · have h1 := norm_Iavg_sub_one_le hP0 hL4 ((x.1 : ℝ) * N + x.2 * M)
      have h2 : 7 * |(x.1 : ℝ) * N + x.2 * M| / P ≤ 7 / L ^ (1000 : ℝ) := by
        rw [div_le_div_iff₀ hP0 (by positivity)]
        calc 7 * |(x.1 : ℝ) * N + x.2 * M| * L ^ (1000 : ℝ) ≤
            7 * (P / L ^ (1000 : ℝ)) * L ^ (1000 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
                (by positivity)
          _ = 7 * P := by field_simp
      calc _ = ‖(covCoeff x.1 x.2 : ℂ) *
            (Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t)) - 1)‖ := by
            congr 1; ring
        _ ≤ 1 * (7 / L ^ (1000 : ℝ)) := by
            rw [norm_mul]
            exact mul_le_mul hc' (h1.trans h2) (norm_nonneg _) zero_le_one
        _ ≤ _ := by linarith
    · have hbig : P * L ^ (1000 : ℝ) ≤ |(x.1 : ℝ) * N + x.2 * M| := by
        rcases H x.1 x.2 hkb hlb with h | h
        · exact absurd h hs
        · exact h
      have h1 := norm_Iavg_pow_le hP0 hL4 (j := 1) le_rfl (by
        rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num))
        (M := (x.1 : ℝ) * N + x.2 * M) (by rwa [pow_one])
      have h2 : Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t ^ 1)) =
          Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t)) := by simp
      rw [h2] at h1
      calc _ = ‖(covCoeff x.1 x.2 : ℂ) * Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t))‖ := by
            congr 1; ring
        _ ≤ 1 * (16 / L ^ (900 : ℝ)) := by
            rw [norm_mul]
            exact mul_le_mul hc' h1 (norm_nonneg _) zero_le_one
        _ ≤ _ := by linarith
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [Finset.sum_const, Finset.card_product, card_freqs, nsmul_eq_mul]
  push_cast
  nlinarith

/-- The total error in the `j = 1` covariance formula. -/
noncomputable def errOne (L : ℝ) (R : ℕ) : ℝ :=
  300 / R + 400 * (17 / L ^ (99 : ℝ)) +
        ((72 * (R : ℝ) ^ 2 + 24) * (17 / L ^ (99 : ℝ)) + 25 / R) / 2 +
        (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / L ^ (99 : ℝ)) +
      (2 * (36 * R ^ 2 : ℕ)) ^ 2 * (7 / L ^ (1000 : ℝ) + 16 / L ^ (900 : ℝ))

theorem cj_one_Q {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (R : ℕ) (hR1 : 1 ≤ R)
    (hf : Real.log (36 * (R : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    {N M : ℝ} (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hNL : P * Real.log P ^ (1000 : ℝ) ≤ N) (hML : P * Real.log P ^ (1000 : ℝ) ≤ M)
    (H : ∀ k l : ℤ, |k| ≤ ((36 * R ^ 2 : ℕ) : ℤ) → |l| ≤ ((36 * R ^ 2 : ℕ) : ℤ) →
      |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) :
    |cj P 1 N M + ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2| ≤ errOne (Real.log P) R := by
  have h1 := cj_one_approx hT hW hP0 hL R hR1 hf hN0 hM0 hN hM hNL hML
  have h2 := sum_Iavg_eval hP0 hL (36 * R ^ 2) (N := N) (M := M) H
  rw [← Real.norm_eq_abs]
  have : ((cj P 1 N M + ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2 : ℝ) : ℂ) =
      ((cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))) -
      (∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)) -
      ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        (covCoeff kl.1 kl.2 : ℂ)) := by
    push_cast; ring
  rw [← Complex.norm_real, this]
  refine (norm_sub_le _ _).trans ?_
  unfold errOne
  push_cast at h2 ⊢
  linarith

theorem errOne_le {L : ℝ} (hL : 1 ≤ L) {R : ℕ} (hR : 1 ≤ R) :
    errOne L R ≤ 313 / R + (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 +
      24 * (72 * (R : ℝ) ^ 2) ^ 2) / L := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hL0 : 0 < L := by linarith
  have h99 : 1 / L ^ (99 : ℝ) ≤ 1 / L := by
    have := one_div_rpow_le hL (show (1 : ℝ) ≤ 99 by norm_num)
    rwa [Real.rpow_one] at this
  have h1000 : 1 / L ^ (1000 : ℝ) ≤ 1 / L := by
    have := one_div_rpow_le hL (show (1 : ℝ) ≤ 1000 by norm_num)
    rwa [Real.rpow_one] at this
  have h900 : 1 / L ^ (900 : ℝ) ≤ 1 / L := by
    have := one_div_rpow_le hL (show (1 : ℝ) ≤ 900 by norm_num)
    rwa [Real.rpow_one] at this
  unfold errOne
  push_cast
  have e1 : ∀ a : ℝ, a / L ^ (99 : ℝ) = a * (1 / L ^ (99 : ℝ)) := fun a => by ring
  have e2 : ∀ a : ℝ, a / L ^ (1000 : ℝ) = a * (1 / L ^ (1000 : ℝ)) := fun a => by ring
  have e3 : ∀ a : ℝ, a / L ^ (900 : ℝ) = a * (1 / L ^ (900 : ℝ)) := fun a => by ring
  rw [e1 17, e2 7, e3 16]
  have hA : 0 ≤ 72 * (R : ℝ) ^ 2 + 24 := by positivity
  have hB : 0 ≤ (2 * (36 * (R : ℝ) ^ 2)) ^ 2 := by positivity
  have c1 := mul_le_mul_of_nonneg_left h99 (show (0 : ℝ) ≤ 17 by norm_num)
  have c2 := mul_le_mul_of_nonneg_left h99 hB
  have c3 := mul_le_mul_of_nonneg_left h1000 (show (0 : ℝ) ≤ 7 by norm_num)
  have c4 := mul_le_mul_of_nonneg_left h900 (show (0 : ℝ) ≤ 16 by norm_num)
  have c5 := mul_le_mul_of_nonneg_left (add_le_add c3 c4) hB
  have c6 := mul_le_mul_of_nonneg_left c1 hA
  have c7 := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 400 by norm_num)
  have e4 : 300 / (R : ℝ) + 25 / R / 2 ≤ 313 / R := by
    rw [show (300 : ℝ) / R + 25 / R / 2 = (625 / 2) / R by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hRpos.le
  have e5 : (2 * (36 * (R : ℝ) ^ 2)) ^ 2 = (72 * (R : ℝ) ^ 2) ^ 2 := by ring
  rw [e5] at c2 c5 hB ⊢
  have key : (400 * (17 * (1 / L ^ (99 : ℝ))) +
      ((72 * (R : ℝ) ^ 2 + 24) * (17 * (1 / L ^ (99 : ℝ))) + 25 / R) / 2 +
        (72 * (R : ℝ) ^ 2) ^ 2 * (1 / L ^ (99 : ℝ)) +
      (72 * (R : ℝ) ^ 2) ^ 2 * (7 * (1 / L ^ (1000 : ℝ)) + 16 * (1 / L ^ (900 : ℝ)))) ≤
      25 / R / 2 + (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 +
        24 * (72 * (R : ℝ) ^ 2) ^ 2) / L := by
    have : (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) / L =
        (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) * (1 / L) := by
      ring
    rw [this]
    nlinarith [c2, c5, c6, c7]
  have hfinal : 300 / (R : ℝ) + 25 / R / 2 ≤ 313 / R := e4
  linarith

/-- The `j = 1` covariance estimates (ii)-(iv) at a fixed `P`, with all largeness conditions as
hypotheses. -/
theorem cj_one_core {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (R : ℕ) (hR : 10 ^ 7 ≤ R)
    (hbasel : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      |(∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ)) ((36 * R ^ 2 : ℕ) : ℤ)).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
          |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
        1 / (4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b)) - 1 / (12 * (a : ℝ) * b)| ≤ 1 / 40000)
    (hCL : (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) ≤
      Real.log P * (1 / 40000))
    (hf : Real.log (36 * (R : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    (hBN : ((36 * R ^ 2 : ℕ) : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ))
    (hBe : 2 * Real.log P ^ (1 / 100 : ℝ) * (P / Real.log P ^ (1000 : ℝ)) <
      P * Real.log P ^ (1000 : ℝ))
    {N M : ℝ} (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (H : ∀ k l : ℤ, |k| ≤ ((36 * R ^ 2 : ℕ) : ℤ) → |l| ≤ ((36 * R ^ 2 : ℕ) : ℤ) →
      |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) :
    ((N ≤ P / Real.log P ^ (1000 : ℝ) ∨ M ≤ P / Real.log P ^ (1000 : ℝ)) →
        |cj P 1 N M| ≤ 1 / 10000) ∧
    (P / Real.log P ^ (1000 : ℝ) < N → P / Real.log P ^ (1000 : ℝ) < M →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) →
        (b : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) → Nat.Coprime a b →
        |(a : ℝ) * N - b * M| ≤ P / Real.log P ^ (1000 : ℝ) →
        |cj P 1 N M - 1 / (12 * (a : ℝ) * b)| ≤ 1 / 10000) ∧
    (P / Real.log P ^ (1000 : ℝ) < N → P / Real.log P ^ (1000 : ℝ) < M →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) →
        (b : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) → Nat.Coprime a b →
        P / Real.log P ^ (1000 : ℝ) < |(a : ℝ) * N - b * M|) →
      |cj P 1 N M| ≤ 1 / 10000) := by
  set L := Real.log P with hLdef
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLp : 1 < L ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have he : 0 < P / L ^ (1000 : ℝ) := by positivity
  have heΛ : P / L ^ (1000 : ℝ) < P * L ^ (1000 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hP0 (show (0 : ℝ) < L ^ (1000 : ℝ) - 1 by linarith)]
  have hR1 : 1 ≤ R := by
    have : (1 : ℕ) ≤ 10 ^ 7 := by norm_num
    omega
  have hRr : (10 : ℝ) ^ 7 ≤ R := by exact_mod_cast hR
  have herr : errOne L R ≤ 1 / 10000 - 1 / 40000 := by
    have h1 := errOne_le (L := L) hL1 hR1
    have h2 : 313 / (R : ℝ) ≤ 313 / 10 ^ 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hRr
    have h3 : (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) / L ≤
        1 / 40000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    norm_num at h2 ⊢
    linarith
  -- the common estimate
  have key : ∀ (hNL : P * L ^ (1000 : ℝ) ≤ N) (hML : P * L ^ (1000 : ℝ) ≤ M),
      |cj P 1 N M + ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / L ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2| ≤ 1 / 10000 - 1 / 40000 := fun hNL hML =>
    (cj_one_Q hT hW hP0 hL R hR1 hf hN0 hM0 hN hM hNL hML H).trans herr
  have hN01 : (1 : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast (by nlinarith [hR1] : 1 ≤ 36 * R ^ 2)
  have hNΛ : P / L ^ (1000 : ℝ) < N → P * L ^ (1000 : ℝ) ≤ N := fun h => by
    have := H 1 0 (by simpa using hN01) (by simp)
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, abs_of_nonneg hN0] at this
    rcases this with h' | h'
    · exact absurd h' (not_le.2 h)
    · exact h'
  have hMΛ : P / L ^ (1000 : ℝ) < M → P * L ^ (1000 : ℝ) ≤ M := fun h => by
    have := H 0 1 (by simp) (by simpa using hN01)
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, zero_add, abs_of_nonneg hM0] at this
    rcases this with h' | h'
    · exact absurd h' (not_le.2 h)
    · exact h'
  have hL1000 : (10000 : ℝ) ≤ L ^ (1000 : ℝ) := by
    calc (10000 : ℝ) ≤ 100 ^ (2 : ℝ) := by norm_num
      _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
      _ ≤ L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsmall : 1 / L ^ (1000 : ℝ) ≤ 1 / 10000 :=
    one_div_le_one_div_of_le (by norm_num) hL1000
  refine ⟨?_, ?_, ?_⟩
  · rintro (hs | hs)
    · exact (cj_small_left hW hP0 hL4 1 hN0 hs M).trans hsmall
    · exact (cj_small_right hW hP0 hL4 1 N hM0 (by rwa [pow_one])).trans hsmall
  · intro heN heM a b ha hb haB hbB hab hm
    have hq := qset_sum_eq (e := P / L ^ (1000 : ℝ)) (Λ := P * L ^ (1000 : ℝ))
      (B := L ^ (1 / 100 : ℝ)) (N0 := 36 * R ^ 2) he heΛ hBN hBe (hNΛ heN) (hMΛ heM) ha hb haB
      hbB hab hm H (fun kl => (covCoeff kl.1 kl.2 : ℂ))
    have hqR : ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / L ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2 = ∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ))
            ((36 * R ^ 2 : ℕ) : ℤ)).filter
          (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
            |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
          covCoeff (κ * a) (-(κ * b)) := by
      apply Complex.ofReal_injective
      simpa [Complex.ofReal_sum] using hq
    have hKeq : ∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ)) ((36 * R ^ 2 : ℕ) : ℤ)).filter
          (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
            |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
          covCoeff (κ * a) (-(κ * b)) = -(∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ))
            ((36 * R ^ 2 : ℕ) : ℤ)).filter
          (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
            |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
          1 / (4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      unfold covCoeff
      push_cast
      rw [show 4 * π ^ 2 * ((κ : ℝ) * a) * (-((κ : ℝ) * b)) =
        -(4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b) by ring, one_div, one_div, inv_neg]
    have h1 := key (hNΛ heN) (hMΛ heM)
    have h2 := hbasel a b ha hb
    rw [hqR, hKeq] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro heN heM hno
    have hE := qset_eq_empty (e := P / L ^ (1000 : ℝ)) (Λ := P * L ^ (1000 : ℝ))
      (B := L ^ (1 / 100 : ℝ)) (N0 := 36 * R ^ 2) he heΛ hBN hBe (hNΛ heN) (hMΛ heM) hno
    have h1 := key (hNΛ heN) (hMΛ heM)
    rw [hE, Finset.sum_empty, add_zero] at h1
    linarith

end Singmaster
