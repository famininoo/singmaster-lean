-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Distance.Identity
import Singmaster.MRSTT.Distance.Casework

/-!
# The covariance identity (c1) with the error from `j ≥ 2` (MRSTT (3.4))

`identity_bound`: if `C(n, m) = C(n', m')` and all covariances `c_j` with `2 ≤ j ≤ log^{99} P`
are `≤ 400 / log² P`, then the alternating sum of the six covariances `c_1(N, ·)` at
`m, n - m, n` and `m', n' - m', n'` is at most `10⁻⁴`. This is the covariance identity
(`cov_identity`, from Legendre's formula) after dropping the terms `j ≥ 2`.
-/

namespace Singmaster

open scoped Real
open Finset

theorem identity_bound {P : ℝ} {n m n' m' : ℕ} (hP0 : 0 < P) (hL : 100000 ≤ Real.log P)
    (hmn : m ≤ n) (hmn' : m' ≤ n') (hc : n.choose m = n'.choose m') (hnn' : n ≤ n')
    (hn' : (n' : ℝ) ≤ Real.exp (Real.log P * Real.sqrt (Real.log P)))
    (hbound : ∀ (j : ℕ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → ∀ N M : ℝ,
      Six m m' n n' N → Six m m' n n' M → |cj P j N M| ≤ 400 / Real.log P ^ 2)
    {N : ℝ} (hN : Six (m : ℝ) m' n n' N) :
    |(cj P 1 N m + cj P 1 N ((n : ℝ) - m) - cj P 1 N n) -
      (cj P 1 N m' + cj P 1 N ((n' : ℝ) - m') - cj P 1 N n')| ≤ 1 / 10000 := by
  set L := Real.log P with hLdef
  have hL0 : 0 < L := by linarith
  set J : ℕ := ⌊Real.sqrt L⌋₊ with hJdef
  have hsq0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hJle : (J : ℝ) ≤ Real.sqrt L := Nat.floor_le hsq0
  have hJlt : Real.sqrt L < J + 1 := Nat.lt_floor_add_one _
  have hsq1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqL : Real.sqrt L ≤ L := by
    have := Real.mul_self_sqrt hL0.le
    nlinarith
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using hsq1)
  have hJ : ∀ p ∈ primeWindow P, Nat.log p n < J + 1 ∧ Nat.log p n' < J + 1 := by
    intro p hp
    obtain ⟨hpP, hpp⟩ := mem_primeWindow hp
    have hPJ : (n' : ℝ) < (P : ℝ) ^ (J + 1) := by
      have h1 : (P : ℝ) ^ (J + 1) = Real.exp (((J + 1 : ℕ) : ℝ) * L) := by
        rw [Real.exp_nat_mul, hLdef, Real.exp_log hP0]
      rw [h1]
      refine lt_of_le_of_lt hn' (Real.exp_lt_exp.2 ?_)
      push_cast
      nlinarith
    have hpJ : (n' : ℝ) < (p : ℝ) ^ (J + 1) :=
      lt_of_lt_of_le hPJ (pow_le_pow_left₀ hP0.le hpP _)
    have hpJ' : n' < p ^ (J + 1) := by exact_mod_cast hpJ
    exact ⟨Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero J) (lt_of_le_of_lt hnn' hpJ'),
      Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero J) hpJ'⟩
  have hid := cov_identity (P := P) hmn hmn' hc J hJ N
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < J + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < J + 1)] at hid
  have hbd : ∀ j ∈ Ico (1 + 1) (J + 1),
      |cj P j N m + cj P j N ((n : ℝ) - m) - cj P j N n| ≤ 3 * (400 / L ^ 2) ∧
      |cj P j N m' + cj P j N ((n' : ℝ) - m') - cj P j N n'| ≤ 3 * (400 / L ^ 2) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have hjL : (j : ℝ) ≤ L ^ (99 : ℝ) := by
      have : (j : ℝ) ≤ L := by
        have : (j : ℝ) ≤ J := by exact_mod_cast (by omega : j ≤ J)
        linarith
      calc (j : ℝ) ≤ L := this
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (99 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hs : ∀ M : ℝ, Six (m : ℝ) m' n n' M → |cj P j N M| ≤ 400 / L ^ 2 :=
      fun M hM => hbound j (by omega) hjL N M hN hM
    have s1 : Six (m : ℝ) m' n n' (m : ℝ) := Or.inl rfl
    have s2 : Six (m : ℝ) m' n n' ((n : ℝ) - m) := Or.inr (Or.inl rfl)
    have s3 : Six (m : ℝ) m' n n' (n : ℝ) := Or.inr (Or.inr (Or.inl rfl))
    have s4 : Six (m : ℝ) m' n n' (m' : ℝ) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have s5 : Six (m : ℝ) m' n n' ((n' : ℝ) - m') :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have s6 : Six (m : ℝ) m' n n' (n' : ℝ) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have a1 := hs _ s1
    have a2 := hs _ s2
    have a3 := hs _ s3
    have a4 := hs _ s4
    have a5 := hs _ s5
    have a6 := hs _ s6
    rw [abs_le] at a1 a2 a3 a4 a5 a6
    constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2,
      a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  have hsumb : ∀ (f : ℕ → ℝ), (∀ j ∈ Ico (1 + 1) (J + 1), |f j| ≤ 3 * (400 / L ^ 2)) →
      |∑ j ∈ Ico (1 + 1) (J + 1), f j| ≤ J * (3 * (400 / L ^ 2)) := by
    intro f hf
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hf).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((J + 1 - (1 + 1) : ℕ) : ℝ) ≤ J := by
      exact_mod_cast (by omega : J + 1 - (1 + 1) ≤ J)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1 := hsumb (fun j => cj P j N m + cj P j N ((n : ℝ) - m) - cj P j N n)
    (fun j hj => (hbd j hj).1)
  have h2 := hsumb (fun j => cj P j N m' + cj P j N ((n' : ℝ) - m') - cj P j N n')
    (fun j hj => (hbd j hj).2)
  have hfin : (J : ℝ) * (3 * (400 / L ^ 2)) * 2 ≤ 1 / 10000 := by
    have hJL : (J : ℝ) ≤ L / 316 := by
      have hs316 : 316 ≤ Real.sqrt L := by
        rw [show (316 : ℝ) = Real.sqrt (316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have := Real.mul_self_sqrt hL0.le
      nlinarith
    have hL2 : 0 < L ^ 2 := by positivity
    calc (J : ℝ) * (3 * (400 / L ^ 2)) * 2 ≤ (L / 316) * (3 * (400 / L ^ 2)) * 2 := by
          gcongr
      _ = (2400 / 316) / L := by field_simp; norm_num
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Singmaster
