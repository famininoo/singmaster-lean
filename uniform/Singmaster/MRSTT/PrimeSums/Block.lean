-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs
import Singmaster.MRSTT.PrimeSums.BlockInequalities

/-!
# The block estimate for Type II sums

MRSTT, proof of Proposition 1.12 (i), Type II: Cauchy–Schwarz over the block variable `m`,
expansion of the square, the pair estimate for each pair `(k, k')` of cofactors, and the sum
over `k'`.
-/

namespace Singmaster

/-- Cauchy–Schwarz over the block variable, then expansion of the square. -/
theorem blk_cs_sum (B J : Finset ℕ) (β γ : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (G : ℝ)
    (hβ : ∀ m, ‖β m‖ ≤ 1) (hγ : ∀ k, ‖γ k‖ ≤ G) :
    ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ^ 2 ≤
      B.card * G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
  set T : ℕ → ℂ := fun m => ∑ k ∈ J, γ k * u m k with hT
  have hS : ∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k = ∑ m ∈ B, β m * T m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h1 : ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ≤ ∑ m ∈ B, ‖T m‖ := by
    rw [hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    calc ‖β m‖ * ‖T m‖ ≤ 1 * ‖T m‖ := mul_le_mul_of_nonneg_right (hβ m) (norm_nonneg _)
      _ = ‖T m‖ := one_mul _
  have h2 : (∑ m ∈ B, ‖T m‖) ^ 2 ≤ B.card * ∑ m ∈ B, ‖T m‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : (((∑ m ∈ B, ‖T m‖ ^ 2 : ℝ)) : ℂ) =
      ∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
        ∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k') := by
    push_cast
    have : ∀ m ∈ B, ((‖T m‖ : ℂ)) ^ 2 =
        ∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
          (u m k * (starRingEnd ℂ) (u m k')) := by
      intro m _
      have := Complex.mul_conj' (T m)
      rw [← this, hT, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ m ∈ B, ‖T m‖ ^ 2 ≤
      G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
    have h5 : ∑ m ∈ B, ‖T m‖ ^ 2 =
        ‖∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
          ∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
      rw [← h3, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun m _ => sq_nonneg _
    rw [h5, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hG : 0 ≤ G := (norm_nonneg _).trans (hγ 0)
    have : ‖γ k‖ * ‖γ k'‖ ≤ G ^ 2 := by
      rw [sq]
      exact mul_le_mul (hγ k) (hγ k') (norm_nonneg _) hG
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  calc ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ^ 2 ≤ (∑ m ∈ B, ‖T m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ B.card * ∑ m ∈ B, ‖T m‖ ^ 2 := h2
    _ ≤ B.card * (G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
-- Heavy elaboration: Cauchy–Schwarz, pair estimate and double sum in a single proof.
theorem blockBound_of_pairBound {ε A c B C P₁ : ℝ} (hp : PairBound ε A c B C P₁) (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (hB : 0 ≤ B) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ C₃ P₂ : ℝ, BlockBound ε A c B C₃ P₂ := by
  obtain ⟨P₀, hP₀⟩ := blk_log_rpow_le 100
  obtain ⟨P₀', hP₀'⟩ := blk_log_rpow_le (B * A + A)
  obtain ⟨P₂, hP₂⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (max (max P₀ P₀') (max P₁ 1))).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 4))
  refine ⟨384 * C, P₂, ?_⟩
  intro P N M K j m₀ m₁ β γ hP hj2 hjl hN hM hF hK1 hK2 hKm hm₁ hβ hγ
  obtain ⟨hPmax, hlog4⟩ := hP₂ P hP
  have hPP₀ : P₀ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPmax
  have hPP₀' : P₀' ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPmax
  have hPP₁ : P₁ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPmax
  have hP1 : 1 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hPmax
  have hP0 : 0 < P := by linarith
  have hC0 : 0 ≤ C := by linarith
  set ℓ := Real.log P with hℓ
  set D := ℓ ^ (100 : ℝ) with hDdef
  set Y := P ^ (1 / 3 : ℝ) with hYdef
  have hℓ0 : 0 < ℓ := by linarith
  have hD4 : 4 ≤ D := by
    have : ℓ ^ (1 : ℝ) ≤ ℓ ^ (100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hD0 : 0 < D := by linarith
  have hDY : D ≤ Y / 2 := hP₀ P hPP₀
  have hEY : ℓ ^ (B * A + A) ≤ Y / 2 := hP₀' P hPP₀'
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hP0 _
  have hY3 : Y * Y * Y = P := by
    rw [hYdef, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; norm_num
  have hY23 : P ^ (2 / 3 : ℝ) = Y * Y := by
    rw [hYdef, ← Real.rpow_add hP0]; norm_num
  have hY8 : 8 ≤ Y := by linarith
  have hKpos : 0 < K := lt_of_lt_of_le hY0 hK1
  have hK2' : K ≤ 2 * (Y * Y) := by rw [← hY23]; exact hK2
  set N₀ := P / K with hN₀
  have hN0pos : 0 < N₀ := by positivity
  have hKN : K * N₀ = P := by rw [hN₀]; field_simp
  have hN₀Y : Y / 2 ≤ N₀ := by
    rw [hN₀, le_div_iff₀ hKpos]
    have := mul_le_mul_of_nonneg_left hK2' hY0.le
    nlinarith
  have hKP : K ≤ P := by
    nlinarith [mul_nonneg (mul_nonneg hY0.le hY0.le) (sub_nonneg.2 (by linarith : (2 : ℝ) ≤ Y))]
  by_cases hm : m₁ ≤ m₀
  · rw [Finset.Ico_eq_empty_of_le hm]
    simp only [Finset.sum_empty, norm_zero]
    have h1 : 0 ≤ (1 + sizeF P N M j) ^ (-(c / 2)) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ ℓ ^ (B * A) := Real.rpow_nonneg hℓ0.le _
    have h3 : 0 ≤ 1 / ℓ ^ (A / 2) := by positivity
    have h4 : 0 ≤ P / D := by positivity
    positivity
  push Not at hm
  set F := sizeF P N M j with hFdef
  have hF0 : 0 < F := by linarith
  have hkd : 1 ≤ K / D := by
    rw [le_div_iff₀ hD0]; linarith
  have hBcard : (((Finset.Ico m₀ m₁).card : ℕ) : ℝ) ≤ 2 * K / D := by
    rw [Nat.card_Ico, Nat.cast_sub hm.le]
    have h1 : K * (1 + 1 / D) = K + K / D := by field_simp
    have h2 : 2 * K / D = K / D + K / D := by ring
    linarith
  set x := P / (K * (1 + 1 / D)) with hx
  set y := (P + winLen P) / K with hy
  have hwin : winLen P = P / D := rfl
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by rw [hy, hwin]; positivity
  have hyN : y = N₀ * (1 + 1 / D) := by rw [hy, hwin, hN₀]; field_simp
  have hxN : N₀ * (1 - 1 / D) ≤ x := by
    have : x = N₀ * (1 / (1 + 1 / D)) := by rw [hx, hN₀]; field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hN0pos.le
    rw [le_div_iff₀ (by positivity)]
    have h5 : (1 - 1 / D) * (1 + 1 / D) = 1 - (1 / D) ^ 2 := by ring
    rw [h5]
    linarith [sq_nonneg (1 / D)]
  set J := Finset.Icc ⌈x⌉₊ ⌊y⌋₊ with hJ
  have hND : 1 ≤ N₀ / D := by rw [le_div_iff₀ hD0]; linarith
  have hJcard : ((J.card : ℕ) : ℝ) ≤ 3 * N₀ / D := by
    rw [hJ, Nat.card_Icc]
    by_cases hab : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1
    · rw [Nat.cast_sub hab]
      push_cast
      have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      have h2 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
      have h3 : N₀ * (1 / D) = N₀ / D := by ring
      have h4 : 3 * N₀ / D = 3 * (N₀ / D) := by ring
      nlinarith
    · push Not at hab
      rw [Nat.sub_eq_zero_of_le hab.le]
      simp only [Nat.cast_zero]
      positivity
  have hJN : ((J.card : ℕ) : ℝ) ≤ N₀ := by
    have : 3 * N₀ / D ≤ N₀ := by
      rw [div_le_iff₀ hD0]; nlinarith
    linarith
  set U : ℕ → ℕ → ℂ := fun m k =>
    if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then eC (phaseF N M j ((m : ℝ) * k)) else 0
    with hU
  set E := ℓ ^ (B * A) with hE
  set e := 1 / ℓ ^ A with he
  set Q := (1 + F) ^ (-c) with hQ
  have hE1 : 1 ≤ E := Real.one_le_rpow (by linarith) (by positivity)
  have hℓA : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 _
  have he0 : 0 ≤ e := by positivity
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by linarith) _
  have hpair : ∀ k ∈ J, ∀ k' ∈ J,
      ‖∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k')‖ ≤
        C * (K * (1 + F / 4 * (|(k : ℝ) - k'| / N₀)) ^ (-c) * E + K * e) := by
    intro k hk k' hk'
    have hka : x ≤ k := (Nat.le_ceil x).trans (by exact_mod_cast (Finset.mem_Icc.1 hk).1)
    have hkb : (k : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 (Finset.mem_Icc.1 hk).2
    have hka' : x ≤ k' := (Nat.le_ceil x).trans (by exact_mod_cast (Finset.mem_Icc.1 hk').1)
    have hkb' : (k' : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 (Finset.mem_Icc.1 hk').2
    have hsum : ∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k') =
        ∑ m ∈ (Finset.Icc ⌈(m₀ : ℝ)⌉₊ ⌊(m₁ : ℝ) - 1⌋₊).filter (fun m : ℕ =>
          P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
          P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P),
          eC (phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k')) := by
      have hI : Finset.Ico m₀ m₁ = Finset.Icc ⌈(m₀ : ℝ)⌉₊ ⌊(m₁ : ℝ) - 1⌋₊ := by
        rw [Nat.ceil_natCast, Nat.floor_sub_one, Nat.floor_natCast]
        ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hU]
      by_cases a1 : P ≤ (m : ℝ) * k <;> by_cases a2 : (m : ℝ) * k ≤ P + winLen P <;>
        by_cases a3 : P ≤ (m : ℝ) * k' <;> by_cases a4 : (m : ℝ) * k' ≤ P + winLen P <;>
        simp [a1, a2, a3, a4, eC_sub]
    rw [hsum]
    have := hp P N M K (m₀ : ℝ) ((m₁ : ℝ) - 1) j k k' hPP₁ hj2 hjl hN hM hK1 hKP hKm
      (by have : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hm
          linarith) hm₁ hka hkb hka' hkb'
    rw [he, mul_one_div]
    exact this
  have hrow : ∀ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k')‖ ≤
      C * (K * E * (1 + 16 * N₀ * Q) + K * (J.card : ℝ) * e) := by
    intro k hk
    have hs : 0 < F / 4 / N₀ := by positivity
    have hdist := blk_sum_dist hs hc hc2 (a := ⌈x⌉₊) (b := ⌊y⌋₊) hk
    have hb2 := blk_sum_bound2 hF hN0pos (Nat.cast_nonneg J.card) hJN hc hc2
    have hsumt : ∑ k' ∈ J, (1 + F / 4 / N₀ * |(k : ℝ) - k'|) ^ (-c) ≤ 1 + 16 * N₀ * Q := by
      linarith
    have hCKE : 0 ≤ C * K * E := mul_nonneg (mul_nonneg hC0 hKpos.le) (by linarith)
    calc ∑ k' ∈ J, ‖∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k')‖
        ≤ ∑ k' ∈ J, (C * K * E * (1 + F / 4 / N₀ * |(k : ℝ) - k'|) ^ (-c) + C * K * e) := by
          refine Finset.sum_le_sum fun k' hk' => (hpair k hk k' hk').trans (le_of_eq ?_)
          have : F / 4 * (|(k : ℝ) - k'| / N₀) = F / 4 / N₀ * |(k : ℝ) - k'| := by ring
          rw [this]; ring
      _ = C * K * E * ∑ k' ∈ J, (1 + F / 4 / N₀ * |(k : ℝ) - k'|) ^ (-c) +
            J.card * (C * K * e) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * K * E * (1 + 16 * N₀ * Q) + J.card * (C * K * e) := by
          have := mul_le_mul_of_nonneg_left hsumt hCKE
          linarith
      _ = _ := by ring
  have htot : ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ Finset.Ico m₀ m₁,
      U m k * (starRingEnd ℂ) (U m k')‖ ≤
      J.card * (C * (K * E * (1 + 16 * N₀ * Q) + K * (J.card : ℝ) * e)) := by
    calc _ ≤ ∑ k ∈ J, C * (K * E * (1 + 16 * N₀ * Q) + K * (J.card : ℝ) * e) :=
          Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcs := blk_cs_sum (Finset.Ico m₀ m₁) J β γ U (2 * ℓ) hβ hγ
  have hX := hcs.trans (mul_le_mul_of_nonneg_left htot (by positivity))
  have hKE : K * E ≤ P * e := by
    rw [he, mul_one_div, le_div_iff₀ hℓA]
    have h1 : E * ℓ ^ A = ℓ ^ (B * A + A) := by rw [hE, ← Real.rpow_add hℓ0]
    calc K * E * ℓ ^ A = K * (E * ℓ ^ A) := by ring
      _ ≤ K * N₀ := by rw [h1]; exact mul_le_mul_of_nonneg_left (hEY.trans hN₀Y) hKpos.le
      _ = P := hKN
  have hfin := blk_alg hX hBcard (Nat.cast_nonneg _) hJcard hD4 hE1 he0 hKpos hN0pos hKN.symm
    hKE hQ0 hC
  have hQ' : ((1 + F) ^ (-(c / 2))) ^ 2 = Q := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring
  have hw2 : (1 / ℓ ^ (A / 2)) ^ 2 = e := by
    rw [he, div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    congr 2; push_cast; ring
  set Q' := (1 + F) ^ (-(c / 2)) with hQ'def
  set w := 1 / ℓ ^ (A / 2) with hw
  have hQ'0 : 0 ≤ Q' := Real.rpow_nonneg (by linarith) _
  have hw0 : 0 ≤ w := by positivity
  have hZ : 0 ≤ (P / D) ^ 2 * ℓ ^ 2 := by positivity
  have hT0 : 0 ≤ 384 * C * (P / D) * ℓ * (Q' * E + w) := by
    have : 0 ≤ P / D := by positivity
    have : 0 ≤ Q' * E + w := add_nonneg (mul_nonneg hQ'0 (by linarith)) hw0
    positivity
  change ‖∑ m ∈ Finset.Ico m₀ m₁, ∑ k ∈ J, β m * γ k * U m k‖ ≤
    384 * C * (P / D) * ℓ * (Q' * E + w)
  rw [← sq_le_sq₀ (norm_nonneg _) hT0]
  have h1 : Q * E + e ≤ (Q' * E + w) ^ 2 := by
    have h2 : (Q' * E + w) ^ 2 = Q * E ^ 2 + 2 * (Q' * E * w) + e := by
      rw [← hQ', ← hw2]; ring
    have h3 : 0 ≤ Q' * E * w := mul_nonneg (mul_nonneg hQ'0 (by linarith)) hw0
    nlinarith [mul_nonneg (mul_nonneg hQ0 (by linarith : (0 : ℝ) ≤ E)) (sub_nonneg.2 hE1)]
  have h384 : 384 * C ≤ (384 * C) ^ 2 := by nlinarith
  calc _ ≤ 384 * C * ((P / D) ^ 2 * ℓ ^ 2 * (Q * E + e)) := hfin
    _ ≤ (384 * C) ^ 2 * ((P / D) ^ 2 * ℓ ^ 2 * (Q' * E + w) ^ 2) :=
        mul_le_mul h384 (mul_le_mul_of_nonneg_left h1 hZ) (by positivity) (by positivity)
    _ = _ := by ring

end Singmaster
