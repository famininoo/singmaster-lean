-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs

/-!
# The pair estimate for Type II sums

MRSTT, proof of Proposition 1.12 (i), Type II: the sums `X_{n,n'}`, i.e. the exponential sum over
the block variable `m` of `e(f(m k) - f(m k'))`, with phase
`N (1/k - 1/k') / m + M (1/k^j - 1/k'^j) / m^j`, to which `IntSumBound` applies at the scale
`X = K`. Its size is at least `F |k - k'| / (4 P / K)`.
-/

namespace Singmaster

theorem pair_pow_sub (i : ℕ) {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') :
    k ^ i * (k' - k) ≤ k' ^ (i + 1) - k ^ (i + 1) := by
  rw [← geom_sum₂_mul]
  have hk' : 0 ≤ k' := hk.le.trans hkk
  have hd : 0 ≤ k' - k := by linarith
  refine mul_le_mul_of_nonneg_right ?_ hd
  have h0 : (0 : ℕ) ∈ Finset.range (i + 1) := by simp
  have := Finset.single_le_sum (f := fun l => k' ^ l * k ^ (i + 1 - 1 - l))
    (fun l _ => by positivity) h0
  simpa using this

theorem pair_inv_sub {k k' N₀ u : ℝ} (hk : 0 < k) (hkk : k ≤ k') (hN₀ : 0 < N₀)
    (hk' : k' ≤ N₀ * u) (hu : u ^ 2 ≤ 2) :
    (k' - k) / (2 * N₀ ^ 2) ≤ 1 / k - 1 / k' := by
  have hk'0 : 0 < k' := hk.trans_le hkk
  have h1 : 1 / k - 1 / k' = (k' - k) / (k * k') := by field_simp
  rw [h1]
  have hd : 0 ≤ k' - k := by linarith
  have hu0 : 0 ≤ u := by
    by_contra h
    have := mul_neg_of_pos_of_neg hN₀ (not_le.1 h)
    linarith
  refine div_le_div_of_nonneg_left hd (by positivity) ?_
  calc k * k' ≤ k' * k' := by gcongr
    _ ≤ (N₀ * u) * (N₀ * u) := by gcongr
    _ = N₀ ^ 2 * u ^ 2 := by ring
    _ ≤ N₀ ^ 2 * 2 := by gcongr
    _ = 2 * N₀ ^ 2 := by ring

theorem pair_inv_pow_sub (i : ℕ) {k k' N₀ u : ℝ} (hk : 0 < k) (hkk : k ≤ k') (hN₀ : 0 < N₀)
    (hk' : k' ≤ N₀ * u) (hu : u ^ (i + 2) ≤ 2) :
    (k' - k) / (2 * N₀ ^ (i + 2)) ≤ 1 / k ^ (i + 1) - 1 / k' ^ (i + 1) := by
  have hk'0 : 0 < k' := hk.trans_le hkk
  have hd : 0 ≤ k' - k := by linarith
  have h1 : 1 / k ^ (i + 1) - 1 / k' ^ (i + 1) =
      (k' ^ (i + 1) - k ^ (i + 1)) / (k ^ (i + 1) * k' ^ (i + 1)) := by field_simp
  have h2 : (k' - k) / (k * k' ^ (i + 1)) ≤
      (k' ^ (i + 1) - k ^ (i + 1)) / (k ^ (i + 1) * k' ^ (i + 1)) := by
    have e : (k' - k) / (k * k' ^ (i + 1)) =
        (k ^ i * (k' - k)) / (k ^ (i + 1) * k' ^ (i + 1)) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (pair_pow_sub i hk hkk) (by positivity)
  rw [h1]
  refine le_trans ?_ h2
  refine div_le_div_of_nonneg_left hd (by positivity) ?_
  calc k * k' ^ (i + 1) ≤ k' * k' ^ (i + 1) := by gcongr
    _ = k' ^ (i + 2) := by ring
    _ ≤ (N₀ * u) ^ (i + 2) := by gcongr
    _ = N₀ ^ (i + 2) * u ^ (i + 2) := by rw [mul_pow]
    _ ≤ N₀ ^ (i + 2) * 2 := by gcongr
    _ = 2 * N₀ ^ (i + 2) := by ring

/-- Key size inequality, for `k ≤ k'`. -/
theorem pair_key_le (N M : ℝ) (j : ℕ) (hj : 1 ≤ j) {K N₀ P k k' u : ℝ} (hK : 0 < K)
    (hN₀ : 0 < N₀) (hP : K * N₀ = P) (hk : 0 < k) (hkk : k ≤ k') (hk' : k' ≤ N₀ * u)
    (hu : u ^ (j + 1) ≤ 2) (hu1 : 1 ≤ u) :
    (|N| / P + |M| / P ^ j) * ((k' - k) / N₀) / 2 ≤
      |N * (1 / k - 1 / k')| / K + |M * (1 / k ^ j - 1 / k' ^ j)| / K ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hu2 : u ^ 2 ≤ 2 := by
    refine le_trans ?_ hu
    exact pow_le_pow_right₀ hu1 (by omega)
  have hu3 : u ^ (i + 2) ≤ 2 := hu
  have hd : 0 ≤ k' - k := by linarith
  have hA := pair_inv_sub hk hkk hN₀ hk' hu2
  have hB := pair_inv_pow_sub i hk hkk hN₀ hk' hu3
  have hk'0 : 0 < k' := hk.trans_le hkk
  have hA0 : 0 ≤ 1 / k - 1 / k' := le_trans (by positivity) hA
  have hB0 : 0 ≤ 1 / k ^ (i + 1) - 1 / k' ^ (i + 1) := le_trans (by positivity) hB
  have hKP : 0 < P := hP ▸ mul_pos hK hN₀
  have e1 : |N * (1 / k - 1 / k')| / K = |N| * (1 / k - 1 / k') / K := by
    rw [abs_mul, abs_of_nonneg hA0]
  have e2 : |M * (1 / k ^ (i + 1) - 1 / k' ^ (i + 1))| / K ^ (i + 1) =
      |M| * (1 / k ^ (i + 1) - 1 / k' ^ (i + 1)) / K ^ (i + 1) := by
    rw [abs_mul, abs_of_nonneg hB0]
  rw [e1, e2]
  have p1 : |N| / P * ((k' - k) / N₀) / 2 ≤ |N| * (1 / k - 1 / k') / K := by
    have : |N| / P * ((k' - k) / N₀) / 2 = |N| * ((k' - k) / (2 * N₀ ^ 2)) / K := by
      rw [← hP]
      field_simp
    rw [this]
    gcongr
  have p2 : |M| / P ^ (i + 1) * ((k' - k) / N₀) / 2 ≤
      |M| * (1 / k ^ (i + 1) - 1 / k' ^ (i + 1)) / K ^ (i + 1) := by
    have : |M| / P ^ (i + 1) * ((k' - k) / N₀) / 2 =
        |M| * ((k' - k) / (2 * N₀ ^ (i + 2))) / K ^ (i + 1) := by
      rw [← hP]
      field_simp
      ring
    rw [this]
    gcongr
  calc (|N| / P + |M| / P ^ (i + 1)) * ((k' - k) / N₀) / 2
      = |N| / P * ((k' - k) / N₀) / 2 + |M| / P ^ (i + 1) * ((k' - k) / N₀) / 2 := by ring
    _ ≤ _ := add_le_add p1 p2

/-- Key size inequality. -/
theorem pair_key (N M : ℝ) (j : ℕ) (hj : 1 ≤ j) {K N₀ P k k' u : ℝ} (hK : 0 < K)
    (hN₀ : 0 < N₀) (hP : K * N₀ = P) (hk : 0 < k) (hk0 : 0 < k') (hk1 : k ≤ N₀ * u)
    (hk' : k' ≤ N₀ * u) (hu : u ^ (j + 1) ≤ 2) (hu1 : 1 ≤ u) :
    (|N| / P + |M| / P ^ j) * (|k - k'| / N₀) / 2 ≤
      |N * (1 / k - 1 / k')| / K + |M * (1 / k ^ j - 1 / k' ^ j)| / K ^ j := by
  rcases le_total k k' with h | h
  · rw [abs_of_nonpos (by linarith : k - k' ≤ 0), neg_sub]
    exact pair_key_le N M j hj hK hN₀ hP hk h hk' hu hu1
  · have := pair_key_le N M j hj hK hN₀ hP hk0 h hk1 hu hu1
    rw [abs_of_nonneg (by linarith : 0 ≤ k - k')]
    have e1 : N * (1 / k' - 1 / k) = -(N * (1 / k - 1 / k')) := by ring
    have e2 : M * (1 / k' ^ j - 1 / k ^ j) = -(M * (1 / k ^ j - 1 / k' ^ j)) := by ring
    rw [e1, e2, abs_neg, abs_neg] at this
    exact this

theorem pair_u_le {P : ℝ} (hP : Real.exp 4 ≤ P) {j : ℕ}
    (hj : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ)) :
    (1 + 1 / Real.log P ^ (100 : ℝ)) ^ (j + 1) ≤ 2 := by
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hP
  have hl4 : 4 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 4) hP
    rwa [Real.log_exp] at this
  have hl1 : 1 ≤ Real.log P := by linarith
  have hD : Real.log P ^ (100 : ℝ) = Real.log P ^ 100 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 100
  have hsq : Real.log P ^ (1 / 2 : ℝ) ≤ Real.log P := by
    calc Real.log P ^ (1 / 2 : ℝ) ≤ Real.log P ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
      _ = Real.log P := Real.rpow_one _
  have hD4 : 4 * Real.log P ≤ Real.log P ^ 100 := by
    calc 4 * Real.log P ≤ Real.log P * Real.log P := by gcongr
      _ = Real.log P ^ 2 := by ring
      _ ≤ Real.log P ^ 100 := pow_le_pow_right₀ hl1 (by norm_num)
  rw [hD]
  have hjl : (j : ℝ) + 1 ≤ 2 * Real.log P := by linarith
  generalize Real.log P ^ 100 = D at hD4 ⊢
  have hDpos : 0 < D := by linarith
  have hjδ : ((j + 1 : ℕ) : ℝ) * (1 / D) ≤ 1 / 2 := by
    rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one, div_le_iff₀ hDpos]
    linarith
  have hδ0 : 0 ≤ 1 / D := by positivity
  generalize 1 / D = δ at hjδ hδ0 ⊢
  calc (1 + δ) ^ (j + 1) ≤ (Real.exp δ) ^ (j + 1) := by
        gcongr
        linarith [Real.add_one_le_exp δ]
    _ = Real.exp (((j + 1 : ℕ) : ℝ) * δ) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.2
        linarith [Real.log_two_gt_d9]
    _ = 2 := Real.exp_log (by norm_num)

theorem pairBound_of_intSum {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C)
    (hc : 0 ≤ c) : ∃ P₂ : ℝ, PairBound ε A c B C P₂ := by
  refine ⟨max P₁ (Real.exp 4), ?_⟩
  intro P N M K a₁ b₁ j k k' hP hj2 hj hN hM hK1 hK2 hKa hab hb hk hkP hk' hk'P
  have hP1 : P₁ ≤ P := le_trans (le_max_left _ _) hP
  have hPe : Real.exp 4 ≤ P := le_trans (le_max_right _ _) hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hPe
  have hl4 : 4 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 4) hPe
    rwa [Real.log_exp] at this
  have hl0 : 0 < Real.log P := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hP0 _) hK1
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hl0 _
  have hL : winLen P = P * (1 / Real.log P ^ (100 : ℝ)) := by
    unfold winLen
    rw [div_eq_mul_one_div]
  have hu1 : 1 ≤ 1 + 1 / Real.log P ^ (100 : ℝ) := by
    have : 0 ≤ 1 / Real.log P ^ (100 : ℝ) := by positivity
    linarith
  have hu : (1 + 1 / Real.log P ^ (100 : ℝ)) ^ (j + 1) ≤ 2 := pair_u_le hPe hj
  have hN₀ : 0 < P / K := div_pos hP0 hK0
  have hKN : K * (P / K) = P := mul_div_cancel₀ _ hK0.ne'
  have hUk : ∀ x : ℝ, x ≤ (P + winLen P) / K → x ≤ P / K * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
    intro x hx
    refine hx.trans (le_of_eq ?_)
    rw [hL]
    field_simp
  have hpos : ∀ x : ℕ, P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) ≤ x → 1 ≤ (x : ℝ) := by
    intro x hx
    have h0 : 0 < (x : ℝ) := lt_of_lt_of_le (by positivity) hx
    exact Nat.one_le_cast.2 (by exact_mod_cast h0)
  have hk1 := hpos k hk
  have hk'1 := hpos k' hk'
  have hk0 : (0 : ℝ) < k := by linarith
  have hk'0 : (0 : ℝ) < k' := by linarith
  -- the combined phase
  set N' : ℝ := N * (1 / (k : ℝ) - 1 / k') with hN'
  set M' : ℝ := M * (1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j) with hM'
  have hinv1 : ∀ x : ℝ, 1 ≤ x → 0 < 1 / x ∧ 1 / x ≤ 1 := by
    intro x hx
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hx⟩
  have hdiff : ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → |x - y| ≤ 1 := by
    intro x y hx hx1 hy hy1
    rw [abs_le]
    constructor <;> linarith
  have hN'le : |N'| ≤ |N| := by
    rw [hN', abs_mul]
    have := hdiff _ _ (hinv1 _ hk1).1 (hinv1 _ hk1).2 (hinv1 _ hk'1).1 (hinv1 _ hk'1).2
    calc |N| * |1 / (k : ℝ) - 1 / k'| ≤ |N| * 1 := by gcongr
      _ = |N| := mul_one _
  have hM'le : |M'| ≤ |M| := by
    rw [hM', abs_mul]
    have h1 := hinv1 _ (one_le_pow₀ hk1 : 1 ≤ (k : ℝ) ^ j)
    have h2 := hinv1 _ (one_le_pow₀ hk'1 : 1 ≤ (k' : ℝ) ^ j)
    have := hdiff _ _ h1.1 h1.2 h2.1 h2.2
    calc |M| * |1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j| ≤ |M| * 1 := by gcongr
      _ = |M| := mul_one _
  have hphase : ∀ m : ℕ, phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k') =
      N' / m + M' / (m : ℝ) ^ j := by
    intro m
    simp only [phaseF, hN', hM', div_eq_mul_inv, mul_inv, mul_pow, one_mul]
    ring
  -- the interval
  set a : ℝ := max a₁ (max (P / k) (P / k')) with ha
  set b : ℝ := min b₁ (min ((P + winLen P) / k) ((P + winLen P) / k')) with hbdef
  have hb₁ : 0 ≤ b₁ := by
    have : 0 < K := hK0
    linarith
  have hL0 : 0 ≤ P + winLen P := by
    have h1 : 1 ≤ P := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith [winLen_nonneg h1]
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    refine le_min hb₁ (le_min ?_ ?_) <;> positivity
  have hset : (Finset.Icc ⌈a₁⌉₊ ⌊b₁⌋₊).filter (fun m : ℕ =>
      P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
      P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P) = Finset.Icc ⌈a⌉₊ ⌊b⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hb₁,
      Nat.le_floor_iff hb0]
    simp only [ha, hbdef, max_le_iff, le_min_iff, div_le_iff₀ hk0,
      div_le_iff₀ hk'0, le_div_iff₀ hk0, le_div_iff₀ hk'0]
    tauto
  have hsum : ∑ m ∈ (Finset.Icc ⌈a₁⌉₊ ⌊b₁⌋₊).filter (fun m : ℕ =>
          P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
          P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P),
        eC (phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k')) =
      ∑ m ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eC (N' / m + M' / (m : ℝ) ^ j) := by
    rw [hset]
    exact Finset.sum_congr rfl fun m _ => by rw [hphase m]
  rw [hsum]
  have hnn : 0 ≤ C * (K * (1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K))) ^ (-c) *
          Real.log P ^ (B * A) + K / Real.log P ^ A) := by
    have hsz : 0 ≤ sizeF P N M j := by unfold sizeF; positivity
    have : 0 ≤ 1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K)) := by positivity
    have h1 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl0.le _
    have h2 : 0 ≤ Real.log P ^ A := Real.rpow_nonneg hl0.le _
    positivity
  by_cases hab' : a ≤ b
  · have hmain := h P K N' M' a b j hP1 hj2 hj (hN'le.trans hN) (hM'le.trans hM) hK1 hK2
      (le_trans hKa (le_max_left _ _)) hab'
      (by
        refine (min_le_left _ _).trans (hb.trans (le_of_eq ?_))
        field_simp)
    refine hmain.trans ?_
    have key := pair_key N M j (by omega) hK0 hN₀ hKN hk0 hk'0 (hUk _ hkP) (hUk _ hk'P) hu hu1
    have hsz : 0 ≤ sizeF P N M j := by unfold sizeF; positivity
    have hX : 0 ≤ sizeF P N M j * (|(k : ℝ) - k'| / (P / K)) := by positivity
    have hF : sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K)) ≤ |N'| / K + |M'| / K ^ j := by
      unfold sizeF at hX ⊢
      rw [← hN', ← hM'] at key
      nlinarith
    have hpow : (1 + (|N'| / K + |M'| / K ^ j)) ^ (-c) ≤
        (1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K))) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h1 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl0.le _
    gcongr
  · have hlt : ⌊b⌋₊ < ⌈a⌉₊ := by
      rw [Nat.lt_ceil]
      exact lt_of_le_of_lt (Nat.floor_le hb0) (not_le.1 hab')
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, norm_zero]
    exact hnn

end Singmaster
