-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-!
# Real inequalities for the block estimate of the Type II sums

Sums of `(1 + s |d|)^{-c}` over integers and over the distances `|k - k'|` of a block
(`blk_sum_dist`), powers of logarithms against powers of `P` (`blk_log_rpow_le`), and the final
comparison of exponents (`blk_alg`), used in `Singmaster.MRSTT.PrimeSums.Block`.
-/

namespace Singmaster

/-- `x ^ (1 - c) ≤ ...`: the increment bound `x ^ (-c) ≤ 2 (x ^ (1 - c) - (x - 1) ^ (1 - c))`. -/
theorem blk_rpow_step {x c : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) :
    x ^ (-c) ≤ 2 * (x ^ (1 - c) - (x - 1) ^ (1 - c)) := by
  have hx0 : 0 < x := by linarith
  have h1 : (x - 1) ^ (1 - c) = x ^ (1 - c) * (1 + (-1 / x)) ^ (1 - c) := by
    rw [← Real.mul_rpow hx0.le]
    · congr 1
      field_simp
      ring
    · have : -1 / x ≥ -1 := by
        rw [ge_iff_le, le_div_iff₀ hx0]; linarith
      linarith
  have h2 : (1 + (-1 / x)) ^ (1 - c) ≤ 1 + (1 - c) * (-1 / x) := by
    apply rpow_one_add_le_one_add_mul_self
    · rw [le_div_iff₀ hx0]; linarith
    · linarith
    · linarith
  have h3 : x ^ (1 - c) = x ^ (-c) * x := by
    rw [sub_eq_add_neg, add_comm, Real.rpow_add_one hx0.ne']
  have hpos : 0 < x ^ (1 - c) := Real.rpow_pos_of_pos hx0 _
  have hxc : 0 < x ^ (-c) := Real.rpow_pos_of_pos hx0 _
  have h4 : (x - 1) ^ (1 - c) ≤ x ^ (1 - c) * (1 + (1 - c) * (-1 / x)) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hpos.le
  have h5 : x ^ (1 - c) * (1 + (1 - c) * (-1 / x)) = x ^ (1 - c) - (1 - c) * x ^ (-c) := by
    rw [h3]
    field_simp
    ring
  nlinarith

theorem blk_sum_rpow_le {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ((d : ℝ)) ^ (-c) ≤ 2 * (n : ℝ) ^ (1 - c) := by
  induction n with
  | zero =>
    simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty,
      CharP.cast_eq_zero, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]
    exact Real.rpow_nonneg le_rfl _
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := blk_rpow_step (x := ((n + 1 : ℕ) : ℝ)) (by simp) hc hc2
    have : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [this] at h
    linarith

/-- `(1 + s d) ^ (-c) ≤ s ^ (-c) d ^ (-c)`. -/
theorem blk_term_le {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {d : ℝ} (hd : 0 < d) :
    (1 + s * d) ^ (-c) ≤ s ^ (-c) * d ^ (-c) := by
  rw [← Real.mul_rpow hs.le hd.le]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

theorem blk_sum_icc_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hc2 : c ≤ 1 / 2) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 + s * (d : ℝ)) ^ (-c) ≤ 2 * s ^ (-c) * (n : ℝ) ^ (1 - c) := by
  calc ∑ d ∈ Finset.Icc 1 n, (1 + s * (d : ℝ)) ^ (-c)
      ≤ ∑ d ∈ Finset.Icc 1 n, s ^ (-c) * (d : ℝ) ^ (-c) := by
        apply Finset.sum_le_sum
        intro d hd
        have : (0 : ℝ) < d := by
          have := (Finset.mem_Icc.1 hd).1
          exact_mod_cast this
        exact blk_term_le hs hc.le this
    _ = s ^ (-c) * ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ (-c) := by rw [Finset.mul_sum]
    _ ≤ s ^ (-c) * (2 * (n : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_left (blk_sum_rpow_le hc.le hc2 n)
          (Real.rpow_nonneg hs.le _)
    _ = 2 * s ^ (-c) * (n : ℝ) ^ (1 - c) := by ring

/-- Sum of `(1 + s |k - k'|) ^ (-c)` over an interval `J = [a, b]` of integers containing `k`. -/
theorem blk_sum_dist {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hc2 : c ≤ 1 / 2) {a b k : ℕ}
    (hk : k ∈ Finset.Icc a b) :
    ∑ k' ∈ Finset.Icc a b, (1 + s * |(k : ℝ) - k'|) ^ (-c) ≤
      1 + 4 * s ^ (-c) * (((Finset.Icc a b).card : ℕ) : ℝ) ^ (1 - c) := by
  obtain ⟨hak, hkb⟩ := Finset.mem_Icc.1 hk
  set f : ℕ → ℝ := fun k' => (1 + s * |(k : ℝ) - k'|) ^ (-c) with hf
  set D := (Finset.Icc a b).card with hD
  have hDv : D = b + 1 - a := by simp [hD]
  have hsplit : Finset.Icc a b = Finset.Ico a k ∪ insert k (Finset.Ioc k b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_Ioc]; omega
  have hd1 : Disjoint (Finset.Ico a k) (insert k (Finset.Ioc k b)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hx hx'
    omega
  have hk1 : k ∉ Finset.Ioc k b := by simp
  rw [hsplit, Finset.sum_union hd1, Finset.sum_insert hk1]
  have hfk : f k = 1 := by simp [hf]
  have hL : ∑ x ∈ Finset.Ico a k, f x ≤ 2 * s ^ (-c) * (D : ℝ) ^ (1 - c) := by
    have : ∑ x ∈ Finset.Ico a k, f x = ∑ d ∈ Finset.Icc 1 (k - a), (1 + s * (d : ℝ)) ^ (-c) := by
      refine Finset.sum_nbij' (fun x => k - x) (fun d => k - d) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
        omega
      · intro d hd
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
        omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        omega
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        have : |(k : ℝ) - x| = ((k - x : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), abs_of_nonneg]
          have : (x : ℝ) ≤ k := by exact_mod_cast hx.2.le
          linarith
        simp only [hf, this]
    rw [this]
    calc _ ≤ 2 * s ^ (-c) * ((k - a : ℕ) : ℝ) ^ (1 - c) := blk_sum_icc_le hs hc hc2 _
      _ ≤ _ := by
        have h1 : ((k - a : ℕ) : ℝ) ≤ D := by
          rw [hDv]; exact_mod_cast (by omega : k - a ≤ b + 1 - a)
        have := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by linarith : (0 : ℝ) ≤ 1 - c)
        have h2 : 0 ≤ 2 * s ^ (-c) := by positivity
        exact mul_le_mul_of_nonneg_left this h2
  have hR : ∑ x ∈ Finset.Ioc k b, f x ≤ 2 * s ^ (-c) * (D : ℝ) ^ (1 - c) := by
    have : ∑ x ∈ Finset.Ioc k b, f x = ∑ d ∈ Finset.Icc 1 (b - k), (1 + s * (d : ℝ)) ^ (-c) := by
      refine Finset.sum_nbij' (fun x => x - k) (fun d => k + d) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hx ⊢
        omega
      · intro d hd
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
        omega
      · intro x hx
        simp only [Finset.mem_Ioc] at hx
        omega
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        omega
      · intro x hx
        simp only [Finset.mem_Ioc] at hx
        have : |(k : ℝ) - x| = ((x - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), abs_sub_comm, abs_of_nonneg]
          have : (k : ℝ) ≤ x := by exact_mod_cast hx.1.le
          linarith
        simp only [hf, this]
    rw [this]
    calc _ ≤ 2 * s ^ (-c) * ((b - k : ℕ) : ℝ) ^ (1 - c) := blk_sum_icc_le hs hc hc2 _
      _ ≤ _ := by
        have h1 : ((b - k : ℕ) : ℝ) ≤ D := by
          rw [hDv]; exact_mod_cast (by omega : b - k ≤ b + 1 - a)
        have := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by linarith : (0 : ℝ) ≤ 1 - c)
        have h2 : 0 ≤ 2 * s ^ (-c) := by positivity
        exact mul_le_mul_of_nonneg_left this h2
  rw [show (1 + s * |(k : ℝ) - k|) ^ (-c) = 1 by simp]
  simp only [hf] at hL hR
  linarith

/-- For `P` large, `log P ^ r ≤ P ^ (1/3) / 2`. -/
theorem blk_log_rpow_le (r : ℝ) : ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P →
    Real.log P ^ r ≤ P ^ (1 / 3 : ℝ) / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 3) r (by norm_num)).def
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop 1))
  refine ⟨P₀, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := hP₀ P hP
  have hl : 0 ≤ Real.log P := Real.log_nonneg h2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  linarith

theorem blk_four_rpow_le {c : ℝ} (hc2 : c ≤ 1 / 2) : (4 : ℝ) ^ c ≤ 2 := by
  have h1 : (4 : ℝ) ^ c ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
  have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

theorem blk_one_add_rpow {F c : ℝ} (hF : 1 ≤ F) (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) :
    F ^ (-c) ≤ 2 * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have h1 : (1 + F) ^ c ≤ 2 * F ^ c := by
    calc (1 + F) ^ c ≤ (2 * F) ^ c :=
          Real.rpow_le_rpow (by linarith) (by linarith) hc
      _ = 2 ^ c * F ^ c := Real.mul_rpow (by norm_num) hF0.le
      _ ≤ 2 * F ^ c := by
        have : (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hF0.le _)
  rw [Real.rpow_neg hF0.le, Real.rpow_neg (by linarith)]
  have h2 : 0 < F ^ c := Real.rpow_pos_of_pos hF0 _
  have h3 : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) _
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h2 h3]
  nlinarith

theorem blk_sum_bound2 {F N₀ nJ c : ℝ} (hF : 1 ≤ F) (hN : 0 < N₀) (hnJ0 : 0 ≤ nJ)
    (hnJ : nJ ≤ N₀) (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    4 * (F / 4 / N₀) ^ (-c) * nJ ^ (1 - c) ≤ 16 * N₀ * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have hs : (F / 4 / N₀) ^ (-c) = 4 ^ c * N₀ ^ c * F ^ (-c) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    rw [show (F / 4 / N₀)⁻¹ = 4 * N₀ / F by field_simp, Real.div_rpow (by positivity) hF0.le,
      Real.mul_rpow (by norm_num) hN.le, Real.rpow_neg hF0.le, div_eq_mul_inv]
  have h1 : nJ ^ (1 - c) ≤ N₀ ^ (1 - c) :=
    Real.rpow_le_rpow hnJ0 hnJ (by linarith)
  have h2 : N₀ ^ c * N₀ ^ (1 - c) = N₀ := by
    rw [← Real.rpow_add hN]; simp
  have h3 := blk_four_rpow_le hc2
  have h4 := blk_one_add_rpow hF hc.le hc2
  have h5 : 0 ≤ F ^ (-c) := Real.rpow_nonneg hF0.le _
  have h6 : 0 ≤ N₀ ^ c := Real.rpow_nonneg hN.le _
  have h7 : 0 ≤ nJ ^ (1 - c) := Real.rpow_nonneg hnJ0 _
  rw [hs]
  calc 4 * (4 ^ c * N₀ ^ c * F ^ (-c)) * nJ ^ (1 - c)
      ≤ 4 * (2 * N₀ ^ c * F ^ (-c)) * N₀ ^ (1 - c) := by
        have : 4 ^ c * N₀ ^ c ≤ 2 * N₀ ^ c := mul_le_mul_of_nonneg_right h3 h6
        have h8 : 4 ^ c * N₀ ^ c * F ^ (-c) ≤ 2 * N₀ ^ c * F ^ (-c) :=
          mul_le_mul_of_nonneg_right this h5
        have h9 : 0 ≤ 2 * N₀ ^ c * F ^ (-c) := by positivity
        have := mul_le_mul h8 h1 h7 h9
        linarith
    _ = 8 * (N₀ ^ c * N₀ ^ (1 - c)) * F ^ (-c) := by ring
    _ = 8 * N₀ * F ^ (-c) := by rw [h2]
    _ ≤ 16 * N₀ * (1 + F) ^ (-c) := by nlinarith

theorem blk_alg {X nB nJ ℓ K N₀ P D E e Q C : ℝ}
    (hX : X ^ 2 ≤ nB * (2 * ℓ) ^ 2 * (nJ * (C * (K * E * (1 + 16 * N₀ * Q) + K * nJ * e))))
    (hnB : nB ≤ 2 * K / D) (hnJ0 : 0 ≤ nJ) (hnJ : nJ ≤ 3 * N₀ / D)
    (hD : 4 ≤ D) (hE : 1 ≤ E) (he : 0 ≤ e) (hK : 0 < K) (hN : 0 < N₀) (hP : P = K * N₀)
    (hKE : K * E ≤ P * e) (hQ : 0 ≤ Q) (hC : 1 ≤ C) :
    X ^ 2 ≤ 384 * C * ((P / D) ^ 2 * ℓ ^ 2 * (Q * E + e)) := by
  have hD0 : 0 < D := by linarith
  have hPpos : 0 < P := by rw [hP]; positivity
  have h3D : 3 / D ≤ 1 := by rw [div_le_one hD0]; linarith
  have hKn : K * nJ * e ≤ P * e := by
    have : K * nJ ≤ K * (3 * N₀ / D) := mul_le_mul_of_nonneg_left hnJ hK.le
    have h2 : K * (3 * N₀ / D) = P * (3 / D) := by rw [hP]; ring
    have : K * nJ ≤ P := by
      calc K * nJ ≤ P * (3 / D) := by linarith
        _ ≤ P * 1 := mul_le_mul_of_nonneg_left h3D hPpos.le
        _ = P := mul_one _
    exact mul_le_mul_of_nonneg_right this he
  have hV : K * E * (1 + 16 * N₀ * Q) + K * nJ * e ≤ 16 * P * (Q * E + e) := by
    have h1 : K * E * (1 + 16 * N₀ * Q) = K * E + 16 * P * (Q * E) := by rw [hP]; ring
    have : 0 ≤ P * (Q * E) := by positivity
    have : 0 ≤ P * e := by positivity
    nlinarith
  have hV0 : 0 ≤ K * E * (1 + 16 * N₀ * Q) + K * nJ * e := by
    have : 0 ≤ K * E * (1 + 16 * N₀ * Q) := by
      have : 0 ≤ E := by linarith
      positivity
    have : 0 ≤ K * nJ * e := by positivity
    linarith
  have hnn : nB * nJ ≤ 6 * P / D ^ 2 := by
    have := mul_le_mul hnB hnJ hnJ0 (by positivity)
    calc nB * nJ ≤ 2 * K / D * (3 * N₀ / D) := this
      _ = 6 * P / D ^ 2 := by rw [hP]; field_simp; ring
  have hC0 : 0 ≤ C := by linarith
  calc X ^ 2 ≤ nB * (2 * ℓ) ^ 2 * (nJ * (C * (K * E * (1 + 16 * N₀ * Q) + K * nJ * e))) := hX
    _ = (nB * nJ) * (4 * ℓ ^ 2) * C * (K * E * (1 + 16 * N₀ * Q) + K * nJ * e) := by ring
    _ ≤ (6 * P / D ^ 2) * (4 * ℓ ^ 2) * C * (16 * P * (Q * E + e)) := by
        have h4 : 0 ≤ 4 * ℓ ^ 2 := by positivity
        gcongr
    _ = 384 * C * ((P / D) ^ 2 * ℓ ^ 2 * (Q * E + e)) := by field_simp; ring

end Singmaster
