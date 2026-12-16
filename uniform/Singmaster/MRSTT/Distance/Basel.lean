-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The Basel step in Proposition 3.2 (iii) of MRSTT

The main term `∑_{κ ≠ 0, |κ| max(a,b) ≤ N₀} 1 / (4π²κ² a b)` is within `δ` of `1 / (12 a b)` as soon
as `N₀` is large enough, uniformly in `a, b ≥ 1`. This follows from `∑ 1/n² = π²/6` together with
the tail bound `∑_{n > K} 1/n² ≤ 1/K`.
-/

namespace Singmaster

/-- Sum of an even function vanishing at `0` over a symmetric interval of integers. -/
private lemma basel_sum_symm (g : ℤ → ℝ) (hg : ∀ k, g (-k) = g k) (h0 : g 0 = 0) (K : ℕ) :
    ∑ κ ∈ Finset.Icc (-(K : ℤ)) K, g κ = 2 * ∑ n ∈ Finset.range (K + 1), g n := by
  induction K with
  | zero => simp [h0]
  | succ K ih =>
    have hI : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih,
      Finset.sum_range_succ _ (K + 1), hg]
    ring

/-- Partial sums of the Basel series, including the (vanishing) term `n = 0`. -/
private noncomputable def baselP (K : ℕ) : ℝ := ∑ n ∈ Finset.range (K + 1), 1 / (n : ℝ) ^ 2

private lemma baselP_nonneg (K : ℕ) : 0 ≤ baselP K :=
  Finset.sum_nonneg fun n _ => by positivity

private lemma baselP_le (K : ℕ) : baselP K ≤ Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have := sum_le_hasSum (Finset.range (K + 1)) (fun n _ => by positivity) h
  exact this

private lemma baselP_step (K M : ℕ) (hK : 1 ≤ K) (hM : K ≤ M) :
    baselP M ≤ baselP K + 1 / (K : ℝ) - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => linarith
  | succ M hKM ih =>
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hK.trans hKM
    have hP : baselP (M + 1) = baselP M + 1 / ((M + 1 : ℕ) : ℝ) ^ 2 := by
      unfold baselP
      rw [Finset.sum_range_succ _ (M + 1)]
    have hle : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      have h0 : (0 : ℝ) < M := by linarith
      rw [div_sub_div _ _ h0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [hP]
    linarith

private lemma baselP_tail (K : ℕ) (hK : 1 ≤ K) : Real.pi ^ 2 / 6 ≤ baselP K + 1 / (K : ℝ) := by
  have hT : Filter.Tendsto baselP Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have := hasSum_zeta_two.tendsto_sum_nat
    exact this.comp (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto hT (Filter.eventually_atTop.2 ⟨K, fun M hM => ?_⟩)
  have := baselP_step K M hK hM
  have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

/-- Reduction of the filtered sum over `κ` to a partial Basel sum. -/
private lemma basel_sum_eq (N0 a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ κ ∈ (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0),
        1 / (4 * Real.pi ^ 2 * (κ : ℝ) ^ 2 * a * b)
      = 1 / (2 * Real.pi ^ 2 * a * b) * baselP (N0 / max a b) := by
  set s := max a b with hs
  have hspos : 0 < s := lt_of_lt_of_le ha (le_max_left a b)
  set K0 := N0 / s with hK0
  have hmem : ∀ κ : ℤ, (κ ∈ Finset.Icc (-(K0 : ℤ)) K0) ↔
      (|κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0) := by
    intro κ
    rw [Finset.mem_Icc, Int.abs_eq_natAbs]
    have h1 : κ.natAbs ≤ K0 ↔ κ.natAbs * s ≤ N0 := Nat.le_div_iff_mul_le hspos
    have h2 : (-(K0 : ℤ) ≤ κ ∧ κ ≤ K0) ↔ κ.natAbs ≤ K0 := by omega
    rw [h2, h1]
    have h3 : (κ.natAbs * a ≤ N0 ∧ κ.natAbs * b ≤ N0) ↔ κ.natAbs * s ≤ N0 := by
      rw [hs]
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact ⟨fun h => h.2, fun h' => ⟨(Nat.mul_le_mul_left _ h).trans h', h'⟩⟩
      · rw [max_eq_left h]
        exact ⟨fun h => h.1, fun h' => ⟨h', (Nat.mul_le_mul_left _ h).trans h'⟩⟩
    rw [← h3]
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
  have hK0N : K0 ≤ N0 := Nat.div_le_self _ _
  have hsub : (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0) ⊆
      Finset.Icc (-(K0 : ℤ)) K0 := by
    intro κ hκ
    rw [Finset.mem_filter] at hκ
    exact (hmem κ).2 hκ.2.2
  rw [Finset.sum_subset hsub]
  · rw [basel_sum_symm (fun κ : ℤ => 1 / (4 * Real.pi ^ 2 * (κ : ℝ) ^ 2 * a * b))
      (by intro k; simp) (by simp)]
    unfold baselP
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      field_simp
      ring
  · intro κ hκ hκ'
    by_cases h0 : κ = 0
    · subst h0; simp
    · exfalso
      apply hκ'
      rw [Finset.mem_filter]
      have := (hmem κ).1 hκ
      refine ⟨?_, h0, this⟩
      rw [Finset.mem_Icc] at hκ ⊢
      constructor <;> omega

open Real in
theorem basel_main (δ : ℝ) (hδ : 0 < δ) : ∃ N₁ : ℕ, ∀ N0 : ℕ, N₁ ≤ N0 → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    |(∑ κ ∈ (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0),
        1 / (4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b)) - 1 / (12 * (a : ℝ) * b)| ≤ δ := by
  set T : ℕ := ⌈1 / (12 * δ)⌉₊ + 1 with hT
  have hTpos : 0 < T := Nat.succ_pos _
  have hTR : 1 / (12 * δ) ≤ (T : ℝ) := by
    have := Nat.le_ceil (1 / (12 * δ))
    rw [hT]; push_cast; linarith
  set L : ℕ := ⌈1 / δ⌉₊ + 1 with hL
  have hLR : 1 / δ ≤ (L : ℝ) := by
    have := Nat.le_ceil (1 / δ)
    rw [hL]; push_cast; linarith
  refine ⟨L * T, fun N0 hN a b ha hb => ?_⟩
  rw [basel_sum_eq N0 a b ha hb]
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpi : 0 < π := Real.pi_pos
  have hab : (0 : ℝ) < a * b := by positivity
  set c : ℝ := 1 / (2 * π ^ 2 * a * b) with hc
  have hcpos : 0 < c := by positivity
  have hkey : 1 / (12 * (a : ℝ) * b) = c * (π ^ 2 / 6) := by
    rw [hc]; field_simp; ring
  rw [hkey, ← mul_sub, abs_mul, abs_of_pos hcpos, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (baselP_le _))]
  have hP0 := baselP_nonneg (N0 / max a b)
  by_cases hcase : T ≤ a * b
  · -- both quantities are small
    have h1 : c * (π ^ 2 / 6 - baselP (N0 / max a b)) ≤ c * (π ^ 2 / 6) := by
      apply mul_le_mul_of_nonneg_left (by linarith) hcpos.le
    rw [← hkey] at h1
    refine h1.trans ?_
    have hTab : (T : ℝ) ≤ a * b := by exact_mod_cast hcase
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ (T : ℝ) * (12 * δ) := by
      rw [div_le_iff₀ (by positivity)] at hTR
      exact hTR
    nlinarith
  · -- the Basel sum is nearly complete
    push Not at hcase
    have hs : max a b ≤ a * b := by
      rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact Nat.le_mul_of_pos_right _ hb
      · exact Nat.le_mul_of_pos_left _ ha
    have hspos : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
    have hsT : max a b ≤ T := (hs.trans hcase.le)
    have hK : L ≤ N0 / max a b := by
      refine (Nat.le_div_iff_mul_le hspos).2 ?_
      calc L * max a b ≤ L * T := Nat.mul_le_mul_left _ hsT
        _ ≤ N0 := hN
    have hLpos : 1 ≤ L := Nat.succ_pos _
    have hKR : (L : ℝ) ≤ ((N0 / max a b : ℕ) : ℝ) := by exact_mod_cast hK
    have hK1 : 1 ≤ N0 / max a b := hLpos.trans hK
    have htail := baselP_tail _ hK1
    have hinv : 1 / ((N0 / max a b : ℕ) : ℝ) ≤ δ := by
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
      have : 1 / δ ≤ ((N0 / max a b : ℕ) : ℝ) := hLR.trans hKR
      have hKpos : (0 : ℝ) < ((N0 / max a b : ℕ) : ℝ) := lt_of_lt_of_le hL0 hKR
      rw [div_le_iff₀ hδ] at this
      rw [div_le_iff₀ hKpos]
      linarith
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ a * b := by nlinarith
      have h3 : (3 : ℝ) < π := Real.pi_gt_three
      nlinarith [mul_pos hpi hpi]
    calc c * (π ^ 2 / 6 - baselP (N0 / max a b))
        ≤ c * (1 / ((N0 / max a b : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hcpos.le
      _ ≤ 1 * (1 / ((N0 / max a b : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ δ := by linarith

end Singmaster
