-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Type I sums

MRSTT, proof of Proposition 1.12 (i): the Type I sums of Vaughan's identity
`∑_n (α * 1)(n) e(f n)` and `∑_n (α' * log)(n) e(f n)` over the window, from the exponential
sums over integers (`IntSumBound`) applied at the scale `X = P / m`.
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem t1_one_le_log {P : ℝ} (hP : 8 ≤ P) : 1 ≤ Real.log P := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- Partial summation with nonnegative increasing weights. -/
theorem t1_abel (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Monotone w) (u : ℕ → ℂ) (k₀ k₁ : ℕ)
    (S : ℝ) (hS0 : 0 ≤ S)
    (hS : ∀ k ∈ Finset.Icc k₀ k₁, ‖∑ k' ∈ Finset.Icc k₀ k, u k'‖ ≤ S) :
    ‖∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k‖ ≤ 2 * w k₁ * S := by
  by_cases hk : k₀ ≤ k₁
  swap
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have := hw0 k₁
    positivity
  have key : ∀ n, k₀ ≤ n → n ≤ k₁ →
      ‖∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k - (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ ≤
        S * (w n - w k₀) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp
    | succ n hn ih =>
      intro hn1
      have ih := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hS' := hS n (Finset.mem_Icc.2 ⟨hn, by omega⟩)
      have hmono : w n ≤ w (n + 1) := hw (Nat.le_succ n)
      have e : ∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k + (w (n + 1) : ℂ) * u (n + 1) -
          (w (n + 1) : ℂ) * (∑ k ∈ Finset.Icc k₀ n, u k + u (n + 1)) =
          (∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k - (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k) +
            (((w n - w (n + 1) : ℝ)) : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k := by
        push_cast; ring
      rw [e]
      calc _ ≤ ‖∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k -
            (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ +
            ‖(((w n - w (n + 1) : ℝ)) : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ := norm_add_le _ _
        _ ≤ S * (w n - w k₀) + (w (n + 1) - w n) * S := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          gcongr
          · linarith
        _ = S * (w (n + 1) - w k₀) := by ring
  have h1 := key k₁ hk le_rfl
  have h2 := hS k₁ (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
  have h3 : ‖(w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k‖ ≤ w k₁ * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 k₁)]
    exact mul_le_mul_of_nonneg_left h2 (hw0 k₁)
  have h4 := hw0 k₀
  calc ‖∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k‖
      = ‖(∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k -
          (w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k) +
          (w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ S * (w k₁ - w k₀) + w k₁ * S := add_le_add h1 h3
    _ ≤ 2 * w k₁ * S := by nlinarith

theorem t1_harm (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [one_div] using this

/-- The sum over `k` with `m k` in the window, at the scale `X = P / m`. -/
theorem t1_core {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C)
    {P N M : ℝ} {j : ℕ} (hP1 : P₁ ≤ P) (hP : 8 ≤ P) (hj : 2 ≤ j)
    (hjl : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε))) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ P ^ (2 / 3 : ℝ)) {b : ℝ} (hb : b ≤ (P + winLen P) / m) :
    ‖∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊b⌋₊, eC (phaseF N M j ((m : ℝ) * k))‖ ≤
      C * (P / m) * ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) +
        1 / Real.log P ^ A) := by
  have hP0 : 0 < P := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hF : 0 ≤ sizeF P N M j :=
    add_nonneg (div_nonneg (abs_nonneg _) hP0.le) (div_nonneg (abs_nonneg _) (pow_pos hP0 j).le)
  have hR : 0 ≤ C * (P / m) * ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) +
        1 / Real.log P ^ A) := by
    have hl : 0 ≤ Real.log P := by linarith [t1_one_le_log hP]
    have h1 : 0 ≤ (1 + sizeF P N M j) ^ (-c) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl _
    have h3 : 0 ≤ 1 / Real.log P ^ A := by positivity
    positivity
  by_cases hab : P / m ≤ b
  · have hN' : |N / m| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) := by
      rw [abs_div, abs_of_pos hm0]
      exact (div_le_self (abs_nonneg N) hm1').trans hN
    have hM' : |M / (m : ℝ) ^ j| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) := by
      rw [abs_div, abs_of_pos (pow_pos hm0 j)]
      exact (div_le_self (abs_nonneg M) (one_le_pow₀ hm1')).trans hM
    have h1 : P ^ (1 / 3 : ℝ) ≤ P / m := by
      rw [le_div_iff₀ hm0]
      calc P ^ (1 / 3 : ℝ) * m ≤ P ^ (1 / 3 : ℝ) * P ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hP0.le _)
        _ = P := by rw [← Real.rpow_add hP0]; norm_num
    have h2 : P / m ≤ P := div_le_self hP0.le hm1'
    have h3 : b ≤ P / m + (P / m) / Real.log P ^ (100 : ℝ) := by
      have : (P + winLen P) / m = P / m + (P / m) / Real.log P ^ (100 : ℝ) := by
        unfold winLen; ring
      linarith
    have key := h P (P / m) (N / m) (M / (m : ℝ) ^ j) (P / m) b j hP1 hj hjl hN' hM' h1 h2
      le_rfl hab h3
    have hF' : |N / m| / (P / m) + |M / (m : ℝ) ^ j| / (P / m) ^ j = sizeF P N M j := by
      unfold sizeF
      rw [abs_div, abs_div, abs_of_pos hm0, abs_of_pos (pow_pos hm0 j)]
      have e1 : |N| / m / (P / m) = |N| / P := by field_simp
      have e2 : |M| / (m : ℝ) ^ j / (P / m) ^ j = |M| / P ^ j := by
        rw [div_pow]; field_simp
      rw [e1, e2]
    rw [hF'] at key
    have hs : ∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊b⌋₊, eC (phaseF N M j ((m : ℝ) * k)) =
        ∑ n ∈ Finset.Icc ⌈P / m⌉₊ ⌊b⌋₊, eC (N / m / n + M / (m : ℝ) ^ j / (n : ℝ) ^ j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold phaseF
      congr 1
      rw [div_div, mul_pow, div_div]
    rw [hs]
    calc _ ≤ _ := key
      _ = _ := by ring
  · rw [Finset.Icc_eq_empty, Finset.sum_empty, norm_zero]
    · exact hR
    · intro hle
      have hpos : 0 < ⌈P / m⌉₊ := Nat.ceil_pos.2 (by positivity)
      have : ⌊b⌋₊ < ⌈P / m⌉₊ := by
        rw [Nat.floor_lt' hpos.ne']
        exact lt_of_lt_of_le (not_le.1 hab) (Nat.le_ceil _)
      omega

/-- The cofactors `k` with `m k` in the window form an interval. -/
theorem t1_inner {P : ℝ} (hP : 1 ≤ P) (N M : ℝ) (j : ℕ) (f g : ArithmeticFunction ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, ((f m * g k : ℝ) : ℂ) *
        (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
          eC (phaseF N M j ((m : ℝ) * k)) else 0) =
      (f m : ℂ) * ∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊,
        (g k : ℂ) * eC (phaseF N M j ((m : ℝ) * k)) := by
  have hP0 : 0 < P := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL := winLen_nonneg hP
  have hfil : (Finset.Icc 1 ⌊P + winLen P⌋₊).filter
      (fun k : ℕ => P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P) =
      Finset.Icc ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊ := by
    have hpos : 0 < ⌈P / m⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hfl : ⌊(P + winLen P) / m⌋₊ ≤ ⌊P + winLen P⌋₊ :=
      Nat.floor_le_floor (div_le_self (by linarith) hm1)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hc : ⌈P / m⌉₊ ≤ k ↔ P ≤ (m : ℝ) * k := by
      rw [Nat.ceil_le, div_le_iff₀ hm0, mul_comm]
    have hf : k ≤ ⌊(P + winLen P) / m⌋₊ ↔ (m : ℝ) * k ≤ P + winLen P := by
      rw [Nat.le_floor_iff (div_nonneg (by linarith) hm0.le), le_div_iff₀ hm0, mul_comm]
    rw [hc, hf]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hk : 1 ≤ k := le_trans hpos (hc.2 h1)
      refine ⟨⟨hk, ?_⟩, h1, h2⟩
      exact le_trans (hf.2 h2) hfl
  have e : ∀ k : ℕ, ((f m * g k : ℝ) : ℂ) *
      (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        eC (phaseF N M j ((m : ℝ) * k)) else 0) =
      (f m : ℂ) * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        (g k : ℂ) * eC (phaseF N M j ((m : ℝ) * k)) else 0) := by
    intro k
    split_ifs <;> push_cast <;> ring
  simp_rw [e]
  rw [← Finset.mul_sum, ← Finset.sum_filter, hfil]

theorem t1_master {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C)
    (f g : ArithmeticFunction ℝ) (Cf G : ℝ) (hCf : 0 ≤ Cf) (hG0 : 0 ≤ G)
    {P N M : ℝ} {j : ℕ} (hP1 : P₁ ≤ P) (hP : 8 ≤ P) (hj : 2 ≤ j)
    (hjl : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)))
    (hfY : ∀ m : ℕ, P ^ (2 / 3 : ℝ) < m → f m = 0) (hf : ∀ m, |f m| ≤ Cf)
    (hg0 : ∀ k, 0 ≤ g k) (hgm : Monotone fun k : ℕ => g k)
    (hG : ∀ k, k ≤ ⌊P + winLen P⌋₊ → g k ≤ G) :
    ‖winSum P N M j (f * g)‖ ≤ 4 * Cf * G * C * P * Real.log P *
      ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A) := by
  have hP0 : 0 < P := by linarith
  have hl1 := t1_one_le_log hP
  have hl : 0 ≤ Real.log P := by linarith
  have hF : 0 ≤ sizeF P N M j :=
    add_nonneg (div_nonneg (abs_nonneg _) hP0.le) (div_nonneg (abs_nonneg _) (pow_pos hP0 j).le)
  have hR0 : 0 ≤ (1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A := by
    have h1 : 0 ≤ (1 + sizeF P N M j) ^ (-c) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl _
    have h3 : 0 ≤ 1 / Real.log P ^ A := by positivity
    positivity
  set R := (1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A with hR
  set K := Cf * 2 * G * C * P * R with hK
  have hK0 : 0 ≤ K := by positivity
  rw [winSum_mul (by linarith)]
  have hterm : ∀ m ∈ Finset.Icc 1 ⌊P + winLen P⌋₊,
      ‖∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, ((f m * g k : ℝ) : ℂ) *
        (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
          eC (phaseF N M j ((m : ℝ) * k)) else 0)‖ ≤
      if (m : ℝ) ≤ P ^ (2 / 3 : ℝ) then K * (1 / (m : ℝ)) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [t1_inner (by linarith) N M j f g hm1]
    split_ifs with hmY
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hS0 : 0 ≤ C * (P / m) * R := by positivity
      have hab := t1_abel (fun k => g k) hg0 hgm
        (fun k => eC (phaseF N M j ((m : ℝ) * k))) ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊
        (C * (P / m) * R) hS0 (by
          intro k hk
          have hk' : (k : ℝ) ≤ (P + winLen P) / m :=
            le_trans (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2) (Nat.floor_le
              (div_nonneg (by linarith [winLen_nonneg (by linarith : 1 ≤ P)]) hm0.le))
          have := t1_core h hC hP1 hP hj hjl hN hM hm1 hmY hk'
          rwa [Nat.floor_natCast] at this)
      have hk1 : ⌊(P + winLen P) / m⌋₊ ≤ ⌊P + winLen P⌋₊ :=
        Nat.floor_le_floor (div_le_self (by linarith [winLen_nonneg (by linarith : 1 ≤ P)])
          (by exact_mod_cast hm1))
      have hgk := hG _ hk1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |f m| * ‖∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊,
            (g k : ℂ) * eC (phaseF N M j ((m : ℝ) * k))‖
          ≤ Cf * (2 * G * (C * (P / m) * R)) := by
            gcongr
            · exact (hf m)
            · refine hab.trans ?_
              gcongr
        _ = K * (1 / (m : ℝ)) := by rw [hK]; field_simp
    · rw [hfY m (not_le.1 hmY)]
      simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 ⌊P + winLen P⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ P ^ (2 / 3 : ℝ)) ⊆
      Finset.Icc 1 ⌊P ^ (2 / 3 : ℝ)⌋₊ := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact Finset.mem_Icc.2 ⟨hm.1.1, Nat.le_floor hm.2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans ?_
  rw [← Finset.mul_sum]
  have hlog : Real.log (⌊P ^ (2 / 3 : ℝ)⌋₊ : ℝ) ≤ Real.log P := by
    by_cases h0 : ⌊P ^ (2 / 3 : ℝ)⌋₊ = 0
    · rw [h0]; simpa using hl
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
      refine (Nat.floor_le (Real.rpow_nonneg hP0.le _)).trans ?_
      calc P ^ (2 / 3 : ℝ) ≤ P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = P := Real.rpow_one P
  calc K * ∑ m ∈ Finset.Icc 1 ⌊P ^ (2 / 3 : ℝ)⌋₊, (1 / (m : ℝ))
      ≤ K * (1 + Real.log P) :=
        mul_le_mul_of_nonneg_left ((t1_harm _).trans (by linarith)) hK0
    _ ≤ K * (2 * Real.log P) := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = _ := by rw [hK]; ring

theorem t1_nat_monotone_log : Monotone fun k : ℕ => ArithmeticFunction.log k := by
  intro a b hab
  simp only [ArithmeticFunction.log_apply]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

theorem t1_trunc_mu_le (y : ℝ) (n : ℕ) : |truncLE (μ : ArithmeticFunction ℝ) y n| ≤ 1 := by
  rw [truncLE_apply]
  split_ifs
  · rw [ArithmeticFunction.intCoe_apply]
    have := abs_moebius_le_one (n := n)
    exact_mod_cast this
  · simp

theorem t1_log_nat_le {P : ℝ} (hP : 1 ≤ P) {m : ℕ} (hm : (m : ℝ) ≤ P) :
    Real.log m ≤ Real.log P := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simpa using Real.log_nonneg hP
  · exact Real.log_le_log (by exact_mod_cast h0) hm

theorem t1_vA_apply_le (P : ℝ) (m : ℕ) : |vA P m| ≤ Real.log m := by
  unfold vA
  rw [ArithmeticFunction.mul_apply, ← ArithmeticFunction.vonMangoldt_sum,
    ← Nat.sum_divisorsAntidiagonal' (fun a b => (Λ b : ℝ))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have h1 := t1_trunc_mu_le (vY P) x.1
  have h2 : |truncLE Λ (vY P) x.2| ≤ Λ x.2 := by
    rw [truncLE_apply]
    split_ifs
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · simp
  calc |truncLE (μ : ArithmeticFunction ℝ) (vY P) x.1| * |truncLE Λ (vY P) x.2|
      ≤ 1 * Λ x.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = Λ x.2 := one_mul _

theorem t1_vA_support {P : ℝ} (hP : 0 < P) (m : ℕ) (hm : P ^ (2 / 3 : ℝ) < m) : vA P m = 0 := by
  unfold vA
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hxm : (x.1 : ℝ) * x.2 = m := by exact_mod_cast hx.1
  have hy : vY P * vY P = P ^ (2 / 3 : ℝ) := by
    unfold vY; rw [← Real.rpow_add hP]; norm_num
  have hy0 : 0 ≤ vY P := Real.rpow_nonneg hP.le _
  by_cases h1 : (x.1 : ℝ) ≤ vY P
  · by_cases h2 : (x.2 : ℝ) ≤ vY P
    · exfalso
      have : (x.1 : ℝ) * x.2 ≤ vY P * vY P :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) hy0
      linarith
    · simp [truncLE_apply, h2]
  · simp [truncLE_apply, h1]

theorem typeI_zeta {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : 1 ≤ A) :
    ∃ C' P₂ : ℝ, 0 ≤ C' ∧ ∀ (P N M : ℝ) (j : ℕ), max P₁ P₂ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      ‖winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ))‖ ≤
        C' * P * Real.log P ^ 2 *
          ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A) := by
  have _hA := hA
  have _hB := hB
  refine ⟨4 * C, 8, by positivity, fun P N M j hPm hj hjl hN hM => ?_⟩
  have hP1 : P₁ ≤ P := le_trans (le_max_left _ _) hPm
  have hP : 8 ≤ P := le_trans (le_max_right _ _) hPm
  have hP0 : 0 < P := by linarith
  have hl := t1_one_le_log hP
  have hP23 : P ^ (2 / 3 : ℝ) ≤ P := by
    calc P ^ (2 / 3 : ℝ) ≤ P ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = P := Real.rpow_one P
  have key := t1_master h hC (vA P) (ζ : ArithmeticFunction ℝ) (Real.log P) 1 (by linarith)
    zero_le_one hP1 hP hj hjl hN hM (fun m hm => t1_vA_support hP0 m hm)
    (fun m => by
      by_cases hm : (m : ℝ) ≤ P ^ (2 / 3 : ℝ)
      · exact (t1_vA_apply_le P m).trans (t1_log_nat_le (by linarith) (hm.trans hP23))
      · rw [t1_vA_support hP0 m (not_le.1 hm)]
        simpa using (by linarith : (0 : ℝ) ≤ Real.log P))
    (fun k => by
      by_cases hk : k = 0 <;>
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk])
    (fun a b hab => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ha, hb]
      omega)
    (fun k _ => by
      by_cases hk : k = 0 <;>
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk])
  calc _ ≤ _ := key
    _ = _ := by ring

theorem typeI_log {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : 1 ≤ A) :
    ∃ C' P₂ : ℝ, 0 ≤ C' ∧ ∀ (P N M : ℝ) (j : ℕ), max P₁ P₂ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      ‖winSum P N M j (vT1 P)‖ ≤
        C' * P * Real.log P ^ 2 *
          ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A) := by
  have _hA := hA
  have _hB := hB
  refine ⟨8 * C, 8, by positivity, fun P N M j hPm hj hjl hN hM => ?_⟩
  have hP1 : P₁ ≤ P := le_trans (le_max_left _ _) hPm
  have hP : 8 ≤ P := le_trans (le_max_right _ _) hPm
  have hP0 : 0 < P := by linarith
  have hl := t1_one_le_log hP
  have hy : vY P ≤ P ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL : winLen P ≤ P := by
    unfold winLen
    exact div_le_self hP0.le (Real.one_le_rpow hl (by norm_num))
  have hlog2 : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by linarith)
  have key := t1_master h hC (truncLE (μ : ArithmeticFunction ℝ) (vY P)) ArithmeticFunction.log
    1 (2 * Real.log P) zero_le_one (by linarith) hP1 hP hj hjl hN hM
    (fun m hm => by
      rw [truncLE_apply, ite_eq_right_iff.2 fun h => absurd h (not_le.2 (lt_of_le_of_lt hy hm))])
    (t1_trunc_mu_le _)
    (fun k => by simpa [ArithmeticFunction.log_apply] using Real.log_natCast_nonneg k)
    t1_nat_monotone_log
    (fun k hk => by
      have hkP : (k : ℝ) ≤ 2 * P := by
        have : (k : ℝ) ≤ P + winLen P :=
          (Nat.cast_le.2 hk).trans
            (Nat.floor_le (by linarith [winLen_nonneg (by linarith : 1 ≤ P)]))
        linarith
      rw [ArithmeticFunction.log_apply]
      have := t1_log_nat_le (by linarith : 1 ≤ 2 * P) hkP
      rw [Real.log_mul two_ne_zero hP0.ne'] at this
      linarith)
  calc _ ≤ _ := key
    _ = _ := by ring

end Singmaster
