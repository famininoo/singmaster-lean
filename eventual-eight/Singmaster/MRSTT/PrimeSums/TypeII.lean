-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.PrimeSums.Defs

/-!
# Type II sums

MRSTT, proof of Proposition 1.12 (i): the Type II sum `∑_n (β * γ)(n) e(f n)` of Vaughan's
identity (`β = μ_{>y}`, `γ = 1 * Λ_{>z}`), from the block estimate: decompose the multiplier
`m ∈ (P^{1/3}, 2 P^{2/3})` into `≪ log^{101} P` blocks `[K_r, K_r (1 + log^{-100} P))`.
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem t2_vB_apply (P : ℝ) (m : ℕ) :
    vB P m = (μ m : ℝ) - if (m : ℝ) ≤ vY P then (μ m : ℝ) else 0 := by
  simp [vB, sub_eq_add_neg]

theorem t2_vB_eq_zero {P : ℝ} {m : ℕ} (h : (m : ℝ) ≤ vY P) : vB P m = 0 := by
  rw [t2_vB_apply]
  simp [h]

theorem t2_abs_vB_le (P : ℝ) (m : ℕ) : |vB P m| ≤ 1 := by
  have h : |(μ m : ℝ)| ≤ 1 := by
    have := (abs_moebius_le_one (n := m))
    exact_mod_cast this
  rw [t2_vB_apply]
  split_ifs
  · simp
  · simpa using h

theorem t2_vC_apply (P : ℝ) (k : ℕ) :
    vC P k = ∑ d ∈ k.divisors, if (d : ℝ) ≤ vY P then 0 else Λ d := by
  unfold vC
  rw [coe_zeta_mul_apply]
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    truncLE_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem t2_vC_eq_zero {P : ℝ} {k : ℕ} (h : (k : ℝ) ≤ vY P) : vC P k = 0 := by
  rw [t2_vC_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdk : d ≤ k := Nat.divisor_le hd
  have hd' : (d : ℝ) ≤ vY P := le_trans (by exact_mod_cast hdk) h
  simp [hd']

theorem t2_vC_nonneg (P : ℝ) (k : ℕ) : 0 ≤ vC P k := by
  rw [t2_vC_apply]
  refine Finset.sum_nonneg fun d _ => ?_
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem t2_vC_le (P : ℝ) (k : ℕ) : vC P k ≤ Real.log k := by
  rw [t2_vC_apply, ← vonMangoldt_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

/-- The summand of the bilinear form. -/
noncomputable def t2_G (P N M : ℝ) (j : ℕ) (β γ : ℕ → ℂ) (m k : ℕ) : ℂ :=
  β m * γ k * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
    eC (phaseF N M j ((m : ℝ) * k)) else 0)

theorem t2_G_eq_zero {P N M : ℝ} {j : ℕ} {β γ : ℕ → ℂ} {m k : ℕ}
    (h : ¬ (P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P)) : t2_G P N M j β γ m k = 0 := by
  simp [t2_G, h]

theorem t2_inner_eq {P N M K : ℝ} {j m : ℕ} {β γ : ℕ → ℂ} (hP : 1 ≤ P) (hK : 1 ≤ K)
    (hKm : K ≤ m) (hmK : (m : ℝ) ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ))) :
    ∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, t2_G P N M j β γ m k =
      ∑ k ∈ Finset.Icc ⌈P / (K * (1 + 1 / Real.log P ^ (100 : ℝ)))⌉₊ ⌊(P + winLen P) / K⌋₊,
        t2_G P N M j β γ m k := by
  have hL := winLen_nonneg hP
  have hδ : 0 ≤ 1 / Real.log P ^ (100 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hP) _)
  have hK0 : 0 < K := by linarith
  have hKδ : 0 < K * (1 + 1 / Real.log P ^ (100 : ℝ)) := by positivity
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨?_, ?_⟩
    · refine le_trans (Nat.one_le_iff_ne_zero.2 ?_) hk.1
      have : 0 < P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    · refine le_trans hk.2 (Nat.floor_le_floor ?_)
      exact div_le_self (by linarith) hK
  · intro k _ hk
    refine t2_G_eq_zero fun ⟨h1, h2⟩ => hk ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Finset.mem_Icc]
    refine ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩
    · rw [div_le_iff₀ hKδ]
      calc P ≤ (m : ℝ) * k := h1
        _ ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ)) * k := by gcongr
        _ = _ := by ring
    · rw [le_div_iff₀ hK0]
      calc (k : ℝ) * K ≤ k * m := by gcongr
        _ = m * k := by ring
        _ ≤ _ := h2

theorem t2_sum_Ico_telescope (a : ℕ → ℕ) (ha : Monotone a) (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.Ico (a 0) (a n), f m =
      ∑ r ∈ Finset.range n, ∑ m ∈ Finset.Ico (a r) (a (r + 1)), f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f (ha (Nat.zero_le n)) (ha n.le_succ)).symm

/-- The left coefficients `μ_{>y}`. -/
noncomputable def t2_beta (P : ℝ) (m : ℕ) : ℂ := ((vB P m : ℝ) : ℂ)

/-- The right coefficients `1 * Λ_{>z}`, cut off beyond the window. -/
noncomputable def t2_gamma (P : ℝ) (k : ℕ) : ℂ :=
  if (k : ℝ) ≤ P + winLen P then ((vC P k : ℝ) : ℂ) else 0

/-- The block endpoints `K_r = y (1 + δ) ^ r`. -/
noncomputable def t2_K (P : ℝ) (r : ℕ) : ℝ := vY P * (1 + 1 / Real.log P ^ (100 : ℝ)) ^ r

theorem t2_K_succ (P : ℝ) (r : ℕ) :
    t2_K P (r + 1) = t2_K P r * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
  unfold t2_K; ring

theorem t2_vY_pos {P : ℝ} (hP : 0 < P) : 0 < vY P := Real.rpow_pos_of_pos hP _

theorem t2_vY_one_le {P : ℝ} (hP : 1 ≤ P) : 1 ≤ vY P :=
  Real.one_le_rpow hP (by norm_num)

theorem t2_vY_mul_vY {P : ℝ} (hP : 0 < P) : vY P * vY P = P ^ (2 / 3 : ℝ) := by
  unfold vY
  rw [← Real.rpow_add hP]; norm_num

theorem t2_vY_mul_rpow {P : ℝ} (hP : 0 < P) : P ^ (2 / 3 : ℝ) * vY P = P := by
  unfold vY
  rw [← Real.rpow_add hP]; norm_num

theorem t2_K_nonneg {P : ℝ} (hP : 1 ≤ P) (r : ℕ) : 0 ≤ t2_K P r := by
  have hδ : 0 ≤ 1 / Real.log P ^ (100 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hP) _)
  have := t2_vY_pos (lt_of_lt_of_le zero_lt_one hP)
  unfold t2_K; positivity

theorem t2_K_mono {P : ℝ} (hP : 1 ≤ P) : Monotone (t2_K P) := by
  have hδ : 0 ≤ 1 / Real.log P ^ (100 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hP) _)
  intro r s hrs
  have := t2_vY_pos (lt_of_lt_of_le zero_lt_one hP)
  unfold t2_K
  gcongr
  linarith

theorem t2_vY_le_K {P : ℝ} (hP : 1 ≤ P) (r : ℕ) : vY P ≤ t2_K P r := by
  have h := t2_K_mono hP (Nat.zero_le r)
  simpa [t2_K] using h

theorem t2_G_low {P N M : ℝ} {j m k : ℕ} (h : (m : ℝ) ≤ vY P) :
    t2_G P N M j (t2_beta P) (t2_gamma P) m k = 0 := by
  simp [t2_G, t2_beta, t2_vB_eq_zero h]

theorem t2_one_le_log {P : ℝ} (hP : 3 ≤ P) : 1 ≤ Real.log P := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem t2_winLen_le {P : ℝ} (hP : 3 ≤ P) : winLen P ≤ P :=
  div_le_self (by linarith) (Real.one_le_rpow (t2_one_le_log hP) (by norm_num))

theorem t2_G_high {P N M : ℝ} {j m k : ℕ} (hP : 3 ≤ P) (h : 2 * P ^ (2 / 3 : ℝ) ≤ m) :
    t2_G P N M j (t2_beta P) (t2_gamma P) m k = 0 := by
  have hL := winLen_nonneg (show 1 ≤ P by linarith)
  have hLP := t2_winLen_le hP
  by_cases hind : P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P
  swap
  · exact t2_G_eq_zero hind
  by_cases hk : (k : ℝ) ≤ vY P
  · have : t2_gamma P k = 0 := by
      unfold t2_gamma
      split_ifs
      · rw [t2_vC_eq_zero hk]; simp
      · rfl
    simp [t2_G, this]
  · exfalso
    rw [not_le] at hk
    have hq : 0 < P ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := t2_vY_mul_rpow (show 0 < P by linarith)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 2 * P ^ (2 / 3 : ℝ) * k ≤ m * k := by gcongr
    nlinarith [hind.2]

theorem t2_G_out {P N M : ℝ} {j m k : ℕ} (hP : 3 ≤ P) (hm : ⌊P + winLen P⌋₊ < m) (hk : 1 ≤ k) :
    t2_G P N M j (t2_beta P) (t2_gamma P) m k = 0 := by
  have hL := winLen_nonneg (show 1 ≤ P by linarith)
  refine t2_G_eq_zero fun ⟨_, h2⟩ => ?_
  have h1 : P + winLen P < ⌊P + winLen P⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : ((⌊P + winLen P⌋₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem t2_winSum_eq_blocks {P N M : ℝ} {j : ℕ} (hP : 3 ≤ P) {R : ℕ}
    (hR : 2 * P ^ (2 / 3 : ℝ) ≤ t2_K P R) :
    winSum P N M j (vB P * vC P) =
      ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊,
        ∑ k ∈ Finset.Icc ⌈P / (t2_K P r * (1 + 1 / Real.log P ^ (100 : ℝ)))⌉₊
          ⌊(P + winLen P) / t2_K P r⌋₊,
        t2_G P N M j (t2_beta P) (t2_gamma P) m k := by
  have hP1 : 1 ≤ P := by linarith
  set b := ⌊P + winLen P⌋₊ with hb
  rw [winSum_mul hP1]
  have h1 : ∑ m ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b, ((vB P m * vC P k : ℝ) : ℂ) *
      (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        eC (phaseF N M j ((m : ℝ) * k)) else 0) =
      ∑ m ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b, t2_G P N M j (t2_beta P) (t2_gamma P) m k := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k hk => ?_
    have hkb : (k : ℝ) ≤ P + winLen P :=
      le_trans (Nat.floor_le (by linarith [winLen_nonneg hP1])
        |> fun h => le_trans (by exact_mod_cast (Finset.mem_Icc.1 hk).2) h) le_rfl
    simp [t2_G, t2_beta, t2_gamma, hkb]
  rw [h1]
  set F : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 1 b,
    t2_G P N M j (t2_beta P) (t2_gamma P) m k with hF
  have hmono : Monotone (fun r => ⌈t2_K P r⌉₊) := fun r s h => Nat.ceil_mono (t2_K_mono hP1 h)
  have hy0 : 0 < vY P := t2_vY_pos (by linarith)
  have hFlow : ∀ m, m < ⌈t2_K P 0⌉₊ → F m = 0 := by
    intro m hm
    have : (m : ℝ) < t2_K P 0 := Nat.lt_ceil.1 hm
    simp only [t2_K, pow_zero, mul_one] at this
    exact Finset.sum_eq_zero fun k _ => t2_G_low this.le
  have hFhigh : ∀ m, ⌈t2_K P R⌉₊ ≤ m → F m = 0 := by
    intro m hm
    have : t2_K P R ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    exact Finset.sum_eq_zero fun k _ => t2_G_high hP (le_trans hR this)
  have hFout : ∀ m, m ∉ Finset.Icc 1 b → F m = 0 := by
    intro m hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm | hm
    · have : m = 0 := by omega
      subst this
      exact Finset.sum_eq_zero fun k _ => t2_G_low (by simpa using hy0.le)
    · exact Finset.sum_eq_zero fun k hk => t2_G_out hP hm (Finset.mem_Icc.1 hk).1
  have hmain : ∑ m ∈ Finset.Icc 1 b, F m = ∑ m ∈ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m := by
    have e1 : ∑ m ∈ Finset.Icc 1 b ∩ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m =
        ∑ m ∈ Finset.Icc 1 b, F m := by
      refine Finset.sum_subset Finset.inter_subset_left fun m hm hn => ?_
      rw [Finset.mem_inter, not_and, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      rcases hn hm with h | h
      · exact hFlow m h
      · exact hFhigh m h
    have e2 : ∑ m ∈ Finset.Icc 1 b ∩ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m =
        ∑ m ∈ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m := by
      refine Finset.sum_subset Finset.inter_subset_right fun m hm hn => ?_
      refine hFout m fun h => hn (Finset.mem_inter.2 ⟨h, hm⟩)
    rw [← e1, e2]
  rw [hmain, t2_sum_Ico_telescope (fun r => ⌈t2_K P r⌉₊) hmono F R]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hK1 : 1 ≤ t2_K P r := le_trans (t2_vY_one_le hP1) (t2_vY_le_K hP1 r)
  have hKm : t2_K P r ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast hm.1)
  have hmK : (m : ℝ) ≤ t2_K P r * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
    rw [← t2_K_succ]
    have h1 : ((m : ℕ) : ℝ) + 1 ≤ ⌈t2_K P (r + 1)⌉₊ := by exact_mod_cast hm.2
    have h2 := Nat.ceil_lt_add_one (t2_K_nonneg hP1 (r + 1))
    linarith
  exact t2_inner_eq hP1 hK1 hKm hmK

theorem t2_exists_R {P : ℝ} (hP : 3 ≤ P) : ∃ R : ℕ, 2 * P ^ (2 / 3 : ℝ) ≤ t2_K P R := by
  have hP1 : 1 ≤ P := by linarith
  have hD : 0 < Real.log P ^ (100 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith [t2_one_le_log hP]) _
  have hy := t2_vY_pos (show 0 < P by linarith)
  have h1 : (1 : ℝ) < 1 + 1 / Real.log P ^ (100 : ℝ) := by
    have : 0 < 1 / Real.log P ^ (100 : ℝ) := by positivity
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * P ^ (2 / 3 : ℝ) / vY P) h1
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hy] at hn
  unfold t2_K
  linarith

theorem t2_R_bound {P : ℝ} (hP : 3 ≤ P) {R : ℕ}
    (hmin : ∀ r < R, t2_K P r < 2 * P ^ (2 / 3 : ℝ)) :
    (R : ℝ) ≤ 4 * Real.log P * Real.log P ^ (100 : ℝ) := by
  have hl := t2_one_le_log hP
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow hl (by norm_num)
  have hlD : 1 ≤ Real.log P * Real.log P ^ (100 : ℝ) := by nlinarith
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero]
    positivity
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h1 := hmin R' (Nat.lt_succ_self R')
  have hP0 : 0 < P := by linarith
  have hy := t2_vY_pos hP0
  have hq := t2_vY_mul_vY hP0
  set D := Real.log P ^ (100 : ℝ) with hDdef
  set δ : ℝ := 1 / D with hδdef
  have hD0 : 0 < D := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one hD0]; exact hD1
  have h2 : (1 + δ) ^ R' < 2 * vY P := by
    unfold t2_K at h1
    rw [← hq] at h1
    have : vY P * (1 + δ) ^ R' < vY P * (2 * vY P) := by linarith
    exact lt_of_mul_lt_mul_left this hy.le
  have h3 : (R' : ℝ) * Real.log (1 + δ) ≤ Real.log 2 + Real.log P / 3 := by
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (by positivity) h2.le) ?_
    rw [Real.log_mul (by norm_num) hy.ne']
    unfold vY
    rw [Real.log_rpow hP0]
    linarith
  have h4 : δ / 2 ≤ Real.log (1 + δ) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + δ by positivity)
    have h5 : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
    rw [h5] at this
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have h6 : (R' : ℝ) * (δ / 2) ≤ 4 / 3 * Real.log P := by
    have := Real.log_two_lt_d9
    calc (R' : ℝ) * (δ / 2) ≤ R' * Real.log (1 + δ) := by gcongr
      _ ≤ _ := h3
      _ ≤ _ := by linarith
  have h7 : (R' : ℝ) = R' * (δ / 2) * (2 * D) := by
    rw [hδdef]; field_simp
  have h8 : (R' : ℝ) ≤ 4 / 3 * Real.log P * (2 * D) := by
    rw [h7]; gcongr
  push_cast
  nlinarith

theorem t2_norm_gamma_le {P : ℝ} (hP : 3 ≤ P) (k : ℕ) :
    ‖t2_gamma P k‖ ≤ 2 * Real.log P := by
  have hl := t2_one_le_log hP
  have hP0 : 0 < P := by linarith
  unfold t2_gamma
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (t2_vC_nonneg P k)]
    refine le_trans (t2_vC_le P k) ?_
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
      linarith
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 := Real.log_le_log hk' h
      have h2 : Real.log (P + winLen P) ≤ Real.log (2 * P) :=
        Real.log_le_log (by linarith [winLen_nonneg (show 1 ≤ P by linarith)])
          (by linarith [t2_winLen_le hP])
      rw [Real.log_mul (by norm_num) hP0.ne'] at h2
      have := Real.log_two_lt_d9
      linarith
  · simp
    linarith

theorem t2_norm_beta_le (P : ℝ) (m : ℕ) : ‖t2_beta P m‖ ≤ 1 := by
  unfold t2_beta
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact t2_abs_vB_le P m

theorem typeII_of_blockBound {ε A c B C₃ P₂ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hA : 1 ≤ A)
    (hbl : BlockBound ε A c B C₃ P₂) :
    ∃ C' P₃ : ℝ, 0 ≤ C' ∧ ∀ (P N M : ℝ) (j : ℕ), max P₂ P₃ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      1 ≤ sizeF P N M j →
      ‖winSum P N M j (vB P * vC P)‖ ≤
        C' * P * Real.log P ^ 3 *
          ((1 + sizeF P N M j) ^ (-(c / 2)) * Real.log P ^ (B * A) +
            1 / Real.log P ^ (A / 2)) := by
  have _ := hc
  have _ := hB
  have _ := hA
  refine ⟨4 * |C₃|, 3, by positivity, ?_⟩
  intro P N M j hP hj2 hj hN hM hF
  have hP3 : 3 ≤ P := le_trans (le_max_right _ _) hP
  have hP2 : P₂ ≤ P := le_trans (le_max_left _ _) hP
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hl := t2_one_le_log hP3
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow hl (by norm_num)
  classical
  have hex := t2_exists_R hP3
  set R := Nat.find hex with hRdef
  have hR : 2 * P ^ (2 / 3 : ℝ) ≤ t2_K P R := Nat.find_spec hex
  have hmin : ∀ r < R, t2_K P r < 2 * P ^ (2 / 3 : ℝ) := fun r hr => not_le.1 (Nat.find_min hex hr)
  have hRb := t2_R_bound hP3 hmin
  set ℓ := Real.log P with hℓ
  set D := ℓ ^ (100 : ℝ) with hD
  set E : ℝ := (1 + sizeF P N M j) ^ (-(c / 2)) * ℓ ^ (B * A) + 1 / ℓ ^ (A / 2) with hE
  have hE0 : 0 ≤ E := by
    have h1 : 0 ≤ 1 + sizeF P N M j := by linarith
    have h2 : 0 ≤ ℓ := by linarith
    positivity
  rw [t2_winSum_eq_blocks hP3 hR]
  have hblock : ∀ r ∈ Finset.range R,
      ‖∑ m ∈ Finset.Ico ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊,
        ∑ k ∈ Finset.Icc ⌈P / (t2_K P r * (1 + 1 / ℓ ^ (100 : ℝ)))⌉₊
          ⌊(P + winLen P) / t2_K P r⌋₊,
        t2_G P N M j (t2_beta P) (t2_gamma P) m k‖ ≤ C₃ * (P / D) * ℓ * E := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    refine hbl P N M (t2_K P r) j ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊ (t2_beta P) (t2_gamma P)
      hP2 hj2 hj hN hM hF (t2_vY_le_K hP1 r) (hmin r hr').le (Nat.le_ceil _) ?_
      (t2_norm_beta_le P) (t2_norm_gamma_le hP3)
    have h2 := Nat.ceil_lt_add_one (t2_K_nonneg hP1 (r + 1))
    rw [← t2_K_succ]
    linarith
  calc ‖∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊,
        ∑ k ∈ Finset.Icc ⌈P / (t2_K P r * (1 + 1 / ℓ ^ (100 : ℝ)))⌉₊
          ⌊(P + winLen P) / t2_K P r⌋₊,
        t2_G P N M j (t2_beta P) (t2_gamma P) m k‖
      ≤ ∑ r ∈ Finset.range R, C₃ * (P / D) * ℓ * E :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum hblock)
    _ = R * (C₃ * (P / D) * ℓ * E) := by simp
    _ ≤ R * (|C₃| * (P / D) * ℓ * E) := by
        have : 0 ≤ P / D * ℓ * E := by
          have : 0 ≤ ℓ := by linarith
          have : 0 < D := by linarith
          positivity
        have h2 : C₃ * (P / D) * ℓ * E ≤ |C₃| * (P / D) * ℓ * E := by
          have := mul_le_mul_of_nonneg_right (le_abs_self C₃) this
          linarith
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg R)
    _ ≤ (4 * ℓ * D) * (|C₃| * (P / D) * ℓ * E) := by
        refine mul_le_mul_of_nonneg_right hRb ?_
        have : 0 ≤ ℓ := by linarith
        have : 0 < D := by linarith
        positivity
    _ = 4 * |C₃| * P * ℓ ^ 2 * E := by
        have : D ≠ 0 := by linarith
        field_simp
    _ ≤ 4 * |C₃| * P * ℓ ^ 3 * E := by
        have h0 : 0 ≤ 4 * |C₃| * P * E := by positivity
        have h1 : 0 ≤ ℓ ^ 2 * (ℓ - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith [mul_nonneg h0 h1]

end Singmaster
