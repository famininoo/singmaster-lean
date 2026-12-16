-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Distance.LinearCovariance

/-!
# Proposition 3.2 as existence statements in `P`

`prop32_two` (part (i), `j ≥ 2`) and `prop32_one` (parts (ii)–(iv), `j = 1`): from
`PrimeEquidistribution`, there is `P₁` such that the covariance estimates of MRSTT
Proposition 3.2 hold for every `P ≥ P₁`. The largeness conditions of `cj_two_le` and
`cj_one_core` are discharged here.
-/

namespace Singmaster

open scoped Real

theorem add_rpow_le_rpow_of_le {L η : ℝ} (hη1 : η ≤ 1 / 4) (hL1 : 1 ≤ L) (hLη : 2 ≤ L ^ η) {x : ℝ}
    (hx : x ≤ L) : x + L ^ (3 / 2 - 2 * η) ≤ L ^ (3 / 2 - η) := by
  have h0 : 0 < L := by linarith
  have h1 : L ^ (3 / 2 - η) = L ^ (3 / 2 - 2 * η) * L ^ η := by
    rw [← Real.rpow_add h0]; ring_nf
  have h2 : L ≤ L ^ (3 / 2 - 2 * η) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (3 / 2 - 2 * η) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h3 : 0 < L ^ (3 / 2 - 2 * η) := Real.rpow_pos_of_pos h0 _
  rw [h1]
  nlinarith

theorem two_le_rpow_of_ge {L η : ℝ} (hη : 0 < η) (hL : (2 : ℝ) ^ (1 / η) ≤ L) :
    2 ≤ L ^ η := by
  have h : ((2 : ℝ) ^ (1 / η)) ^ η ≤ L ^ η := Real.rpow_le_rpow (by positivity) hL hη.le
  rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one] at h

theorem log_ceil_le {L : ℝ} (hL : 1000 ≤ L) :
    Real.log (36 * (⌈L ^ 2⌉₊ : ℝ) ^ 2) ≤ L := by
  have hL0 : 0 < L := by linarith
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
  have hRle : (⌈L ^ 2⌉₊ : ℝ) ≤ 2 * L ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 2 by positivity)
    linarith
  have hRpos : (0 : ℝ) < ⌈L ^ 2⌉₊ := by
    have : L ^ 2 ≤ (⌈L ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have h1 : 36 * (⌈L ^ 2⌉₊ : ℝ) ^ 2 ≤ 144 * L ^ 4 := by
    have : (⌈L ^ 2⌉₊ : ℝ) ^ 2 ≤ (2 * L ^ 2) ^ 2 := pow_le_pow_left₀ hRpos.le hRle 2
    nlinarith
  have h2 : Real.log (36 * (⌈L ^ 2⌉₊ : ℝ) ^ 2) ≤ Real.log (144 * L ^ 4) :=
    Real.log_le_log (by positivity) h1
  have h8 : Real.log (144 * L ^ 4) = Real.log 144 + 4 * Real.log L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h3 : Real.log 144 ≤ 143 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 144 by norm_num)
    linarith
  have h4 : Real.log L ≤ 2 * Real.sqrt L := by
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
    have : Real.log L = 2 * Real.log (Real.sqrt L) := by
      rw [← Real.log_rpow hs]
      rw [show Real.sqrt L ^ (2 : ℝ) = L by rw [Real.rpow_two, Real.sq_sqrt hL0.le]]
    have h5 := Real.log_le_sub_one_of_pos hs
    linarith
  have h5 : 16 ≤ Real.sqrt L := by
    rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h6 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have h7 : 8 * Real.sqrt L ≤ L / 2 := by nlinarith
  linarith

theorem le_log_of_ge {P x : ℝ} (hP0 : 0 < P) (h : Real.exp x ≤ P) : x ≤ Real.log P :=
  (Real.le_log_iff_exp_le hP0).2 h

theorem two_rpow_mul_div_lt_mul_rpow {P : ℝ} (hP0 : 0 < P) {L : ℝ} (hL : 100 ≤ L) :
    2 * L ^ (1 / 100 : ℝ) * (P / L ^ (1000 : ℝ)) < P * L ^ (1000 : ℝ) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hb : 100 ≤ L ^ (1000 : ℝ) := by
    calc (100 : ℝ) ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha : L ^ (1 / 100 : ℝ) ≤ L ^ (1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha0 : 0 < L ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hb0 : 0 < L ^ (1000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [mul_div_assoc', div_lt_iff₀ hb0]
  have : 2 * L ^ (1 / 100 : ℝ) < L ^ (1000 : ℝ) * L ^ (1000 : ℝ) := by nlinarith
  nlinarith

theorem prop32_two (hE : PrimeEquidistribution) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) :
    ∃ P₁ : ℝ, ∀ P : ℝ, P₁ ≤ P → 0 < P ∧ 100 ≤ Real.log P ∧ (primeWindow P).Nonempty ∧
      ∀ (j : ℕ) (N M : ℝ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → 0 ≤ N → 0 ≤ M →
        N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        (N ≤ P / Real.log P ^ (1000 : ℝ) ∨ P * Real.log P ^ (1000 : ℝ) ≤ N) →
        (M ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨ P ^ j * Real.log P ^ (1000 : ℝ) ≤ M) →
        |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
  obtain ⟨P₀, hP₀e, hP₀⟩ := transfer hE h0 (by linarith)
  refine ⟨max P₀ (Real.exp (max 1000 ((2 : ℝ) ^ (1 / η)))), fun P hP => ?_⟩
  have hPP₀ : P₀ ≤ P := (le_max_left _ _).trans hP
  have hPe : Real.exp (max 1000 ((2 : ℝ) ^ (1 / η))) ≤ P := (le_max_right _ _).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPe
  have hLm : max 1000 ((2 : ℝ) ^ (1 / η)) ≤ Real.log P := le_log_of_ge hP0 hPe
  have hL1000 : 1000 ≤ Real.log P := (le_max_left _ _).trans hLm
  have hLη : (2 : ℝ) ^ (1 / η) ≤ Real.log P := (le_max_right _ _).trans hLm
  obtain ⟨hW, hT⟩ := hP₀ P hPP₀
  refine ⟨hP0, by linarith, hW, fun j N M hj hjL hN0 hM0 hN hM hNd hMd => ?_⟩
  exact cj_two_le hT hW hP0 (by linarith)
    (add_rpow_le_rpow_of_le h1 (by linarith) (two_le_rpow_of_ge h0 hLη) (log_ceil_le hL1000))
    hj hjL hN0 hM0 hN hM hNd hMd

theorem prop32_one (hE : PrimeEquidistribution) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) :
    ∃ N0 : ℕ, 4 ≤ N0 ∧ ∃ P₁ : ℝ, ∀ P : ℝ, P₁ ≤ P → 0 < P ∧ 100 ≤ Real.log P ∧
      2 * (N0 : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) ∧ (primeWindow P).Nonempty ∧
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
        N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        (∀ k l : ℤ, |k| ≤ (N0 : ℤ) → |l| ≤ (N0 : ℤ) →
          |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
            P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) →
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
  obtain ⟨P₀, hP₀e, hP₀⟩ := transfer hE h0 (by linarith)
  obtain ⟨N₁, hN₁⟩ := basel_main (1 / 40000) (by norm_num)
  set R : ℕ := 10 ^ 7 + N₁ with hRdef
  have hR : 10 ^ 7 ≤ R := Nat.le_add_right _ _
  have hR1 : 1 ≤ R := by omega
  have hN0le : N₁ ≤ 36 * R ^ 2 := by
    have : R ≤ 36 * R ^ 2 := by nlinarith
    omega
  have hN01 : 4 ≤ 36 * R ^ 2 := by nlinarith
  set Cs : ℝ := 6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2 with hCs
  refine ⟨36 * R ^ 2, hN01, max P₀ (Real.exp (max (max 1000 ((2 : ℝ) ^ (1 / η)))
    (max (Cs * 40000) (max (36 * (R : ℝ) ^ 2) ((2 * ((36 * R ^ 2 : ℕ) : ℝ)) ^ (100 : ℝ)))))),
    fun P hP => ?_⟩
  have hPP₀ : P₀ ≤ P := (le_max_left _ _).trans hP
  have hPe := (le_max_right _ _).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPe
  have hLm := le_log_of_ge hP0 hPe
  have hL1000 : 1000 ≤ Real.log P := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  have hLη : (2 : ℝ) ^ (1 / η) ≤ Real.log P :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hLm)
  have hLC : Cs * 40000 ≤ Real.log P := (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  have hLR : 36 * (R : ℝ) ^ 2 ≤ Real.log P :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hLm)
  have hLB : (2 * ((36 * R ^ 2 : ℕ) : ℝ)) ^ (100 : ℝ) ≤ Real.log P :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hLm)
  have hL0 : 0 < Real.log P := by linarith
  have hBB : 2 * ((36 * R ^ 2 : ℕ) : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hLB (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (100 : ℝ) * (1 / 100) = 1 by norm_num,
      Real.rpow_one] at h
  obtain ⟨hW, hT⟩ := hP₀ P hPP₀
  have hRpos : (0 : ℝ) < 36 * (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    positivity
  have hRlog : Real.log (36 * (R : ℝ) ^ 2) ≤ Real.log P := by
    have := Real.log_le_sub_one_of_pos hRpos
    linarith
  refine ⟨hP0, by linarith, hBB, hW, fun N M hN0 hM0 hN hM H => ?_⟩
  refine cj_one_core hT hW hP0 (by linarith) R hR
    (fun a b ha hb => hN₁ (36 * R ^ 2) hN0le a b ha hb) (by linarith)
    (add_rpow_le_rpow_of_le h1 (by linarith) (two_le_rpow_of_ge h0 hLη) hRlog)
    (by linarith) (two_rpow_mul_div_lt_mul_rpow hP0 (by linarith)) hN0 hM0 hN hM ?_
  intro k l hk hl
  exact H k l (by exact_mod_cast hk) (by exact_mod_cast hl)

end Singmaster
