-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Bound
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Selection of the scale (Lemma 3.1 of MRSTT)

Lemma 3.1 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture in the interior of
Pascal's triangle*: for `m' < m < n < n'` with `n'` large, and either `m - m'` or both `m'` and
`n' - n` at least `exp ((log n') ^ (2/3 + ε))`, there is a scale `P` with
`n' ≤ exp ((log P) ^ (3/2 - ε/10))` such that no small integer combination
`a m + a' m' + b n + b' n'` lies in the range `(P ^ j / log ^ 1000 P, P ^ j log ^ 1000 P)`, and
`P log ^ 100 P` is at most `m - m'` (or at most `m'` and `n' - n`).

The proof is a counting argument. With `L = log n'` and `X = L ^ (2/3 + ε/2)`, take `P = 2 ^ i`
for the `≥ X - 1` integers `i ∈ [X, 2 X]`. For `j ≥ 10 L / X` the combination is automatically
smaller than `P ^ j / log ^ 1000 P`. For each of the `≪ X ^ (1/25) (X ^ (1/2) + 1)` remaining
tuples `(a, a', b, b', j)` at most `3000 log (2 X) + 1` values of `i` are bad (they lie in an
interval of length `≪ log X / j`), and this is smaller than `X - 1` for `X` large.
-/

namespace Singmaster

open Filter

/-- A finite set of naturals within distance `ρ` of a real number has at most `2 ρ + 1`
elements. -/
theorem card_le_of_forall_abs_sub_lt (S : Finset ℕ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : ∀ i ∈ S, |(i : ℝ) - c| < ρ) : (S.card : ℝ) ≤ 2 * ρ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  · have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun i hi =>
      Finset.mem_Icc.2 ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hle : S.min' hne ≤ S.max' hne := S.min'_le _ (S.max'_mem hne)
    have hcard : S.card ≤ S.max' hne + 1 - S.min' hne := by
      simpa using Finset.card_le_card hsub
    have h1 := abs_lt.1 (h _ (S.max'_mem hne))
    have h2 := abs_lt.1 (h _ (S.min'_mem hne))
    have h3 : (S.card : ℝ) ≤ (S.max' hne : ℝ) + 1 - S.min' hne := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
    linarith [h1.2, h2.1]

/-- For fixed `v` with `|v| ≥ 1` and `j ≥ 1`, at most `3000 log (2 X) + 1` of the scales `2 ^ i`,
`i ≤ 2 X`, satisfy `P ^ j / log ^ 1000 P < |v| < P ^ j log ^ 1000 P`. -/
theorem card_bad_le (v : ℝ) (hv : 1 ≤ |v|) (j : ℕ) (hj : 1 ≤ j) (X : ℝ) (hX : 1 ≤ X)
    (I : Finset ℕ) (hI : ∀ i ∈ I, 1 ≤ i ∧ (i : ℝ) ≤ 2 * X) :
    ((I.filter fun i => ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) < |v| ∧
        |v| < ((2 : ℝ) ^ i) ^ j * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)).card : ℝ) ≤
      3000 * Real.log (2 * X) + 1 := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hLX : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hvpos : 0 < |v| := by linarith
  refine le_trans (card_le_of_forall_abs_sub_lt _ (Real.log |v| / (j * Real.log 2))
    (1500 * Real.log (2 * X)) (by positivity) ?_) (by linarith)
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  obtain ⟨hi3, hi4⟩ := hI i hi1
  have hi3' : (1 : ℝ) ≤ i := by exact_mod_cast hi3
  have hlogQ : Real.log ((2 : ℝ) ^ i) = i * Real.log 2 := by rw [Real.log_pow]
  have hpos : 0 < (i : ℝ) * Real.log 2 := by positivity
  have hQ : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hRpos : 0 < ((i : ℝ) * Real.log 2) ^ (1000 : ℝ) := Real.rpow_pos_of_pos hpos _
  rw [hlogQ] at hi2
  obtain ⟨hlo, hhi⟩ := hi2
  have hlogR : Real.log (((i : ℝ) * Real.log 2) ^ (1000 : ℝ)) = 1000 * Real.log (i * Real.log 2) :=
    Real.log_rpow hpos _
  have hlogQj : Real.log (((2 : ℝ) ^ i) ^ j) = j * (i * Real.log 2) := by
    rw [Real.log_pow, Real.log_pow]
  have hA := Real.log_lt_log (by positivity) hlo
  rw [Real.log_div (by positivity) hRpos.ne', hlogQj, hlogR] at hA
  have hB := Real.log_lt_log hvpos hhi
  rw [Real.log_mul (by positivity) hRpos.ne', hlogQj, hlogR] at hB
  have hle : Real.log (i * Real.log 2) ≤ Real.log (2 * X) :=
    Real.log_le_log hpos (by nlinarith)
  have hjl : (2 / 3 : ℝ) ≤ j * Real.log 2 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hjpos : 0 < (j : ℝ) * Real.log 2 := by linarith
  have key : ((i : ℝ) - Real.log |v| / (j * Real.log 2)) * (j * Real.log 2) =
      j * (i * Real.log 2) - Real.log |v| := by
    field_simp
  rw [abs_lt]
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    have : ((i : ℝ) - Real.log |v| / (j * Real.log 2)) * (j * Real.log 2) ≤
        -(1500 * Real.log (2 * X)) * (j * Real.log 2) :=
      mul_le_mul_of_nonneg_right hcon hjpos.le
    nlinarith
  · by_contra hcon
    rw [not_lt] at hcon
    have : (1500 * Real.log (2 * X)) * (j * Real.log 2) ≤
        ((i : ℝ) - Real.log |v| / (j * Real.log 2)) * (j * Real.log 2) :=
      mul_le_mul_of_nonneg_right hcon hjpos.le
    nlinarith

/-- The counting step: if `j ≥ J` is automatically good and the number of exceptional scales is
smaller than the number of scales, then some scale `2 ^ i`, `X ≤ i ≤ 2 X`, is good for all
tuples. -/
theorem exists_good_index (v : ℤ → ℤ → ℤ → ℤ → ℝ)
    (hv : ∀ a a' b b', v a a' b b' = 0 ∨ 1 ≤ |v a a' b b'|) (X : ℝ) (hX : 1 ≤ X) (k J : ℕ)
    (hJ : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, J ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(k : ℤ)) k → a' ∈ Finset.Icc (-(k : ℤ)) k →
      b ∈ Finset.Icc (-(k : ℤ)) k → b' ∈ Finset.Icc (-(k : ℤ)) k →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ))
    (hcount : (((2 * k + 1) ^ 4 * J : ℕ) : ℝ) * (3000 * Real.log (2 * X) + 1) < X - 1) :
    ∃ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, 1 ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(k : ℤ)) k → a' ∈ Finset.Icc (-(k : ℤ)) k →
      b ∈ Finset.Icc (-(k : ℤ)) k → b' ∈ Finset.Icc (-(k : ℤ)) k →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ∨
        ((2 : ℝ) ^ i) ^ j * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ≤ |v a a' b b'| := by
  classical
  set I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hIdef
  have hIm : ∀ i ∈ I, 1 ≤ i ∧ (i : ℝ) ≤ 2 * X := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    refine ⟨?_, ?_⟩
    · exact le_trans (Nat.one_le_iff_ne_zero.2 (by
        have := Nat.ceil_pos.2 (show 0 < X by linarith); omega)) h1
    · exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by linarith))
  have hIcard : X - 1 ≤ (I.card : ℝ) := by
    have h1 : ⌊2 * X⌋₊ + 1 ≤ (⌊2 * X⌋₊ + 1 - ⌈X⌉₊) + ⌈X⌉₊ := by omega
    have h2 : ((⌊2 * X⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊2 * X⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) + (⌈X⌉₊ : ℝ) := by
      exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one (2 * X)
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
    rw [hIdef, Nat.card_Icc]
    push_cast at h2
    linarith
  let T : Finset (ℤ × ℤ × ℤ × ℤ × ℕ) :=
    Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k ×ˢ
      Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Ico 1 J
  let bad : ℤ × ℤ × ℤ × ℤ × ℕ → Finset ℕ := fun t =>
    I.filter fun i => ((2 : ℝ) ^ i) ^ t.2.2.2.2 / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) <
        |v t.1 t.2.1 t.2.2.1 t.2.2.2.1| ∧ |v t.1 t.2.1 t.2.2.1 t.2.2.2.1| <
        ((2 : ℝ) ^ i) ^ t.2.2.2.2 * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)
  have hbad : ∀ t ∈ T, (bad t).card ≤ ⌊3000 * Real.log (2 * X) + 1⌋₊ := by
    rintro ⟨a, a', b, b', j⟩ ht
    have hj : 1 ≤ j := (Finset.mem_Ico.1 (Finset.mem_product.1 (Finset.mem_product.1
      (Finset.mem_product.1 (Finset.mem_product.1 ht).2).2).2).2).1
    apply Nat.le_floor
    rcases hv a a' b b' with h0 | h1
    · have : bad (a, a', b, b', j) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i hi hcon => ?_
        have hRpos : 0 < Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) :=
          Real.rpow_pos_of_pos (by
            rw [Real.log_pow]
            have := (hIm i hi).1
            have : (1 : ℝ) ≤ i := by exact_mod_cast this
            have := Real.log_pos (one_lt_two (α := ℝ))
            positivity) _
        have := hcon.1
        simp only [h0, abs_zero] at this
        have : 0 < ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) := by positivity
        linarith
      rw [this, Finset.card_empty, Nat.cast_zero]
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
      linarith
    · exact card_bad_le _ h1 j hj X hX I hIm
  have hB : (T.biUnion bad).card < I.card := by
    have h1 : (T.biUnion bad).card ≤ T.card * ⌊3000 * Real.log (2 * X) + 1⌋₊ :=
      Finset.card_biUnion_le_card_mul _ _ _ hbad
    have hTcard : T.card ≤ (2 * k + 1) ^ 4 * J := by
      simp only [T, Finset.card_product, Int.card_Icc, Nat.card_Ico]
      have : (((k : ℤ) + 1 - -(k : ℤ)).toNat) = 2 * k + 1 := by omega
      rw [this]
      calc _ = (2 * k + 1) ^ 4 * (J - 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hfl : (⌊3000 * Real.log (2 * X) + 1⌋₊ : ℝ) ≤ 3000 * Real.log (2 * X) + 1 :=
      Nat.floor_le (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
        linarith)
    have h2 : ((T.biUnion bad).card : ℝ) < I.card := by
      calc ((T.biUnion bad).card : ℝ) ≤ (T.card : ℝ) * ⌊3000 * Real.log (2 * X) + 1⌋₊ := by
            exact_mod_cast h1
        _ ≤ (((2 * k + 1) ^ 4 * J : ℕ) : ℝ) * (3000 * Real.log (2 * X) + 1) := by
            apply mul_le_mul (by exact_mod_cast hTcard) hfl (by positivity) (by positivity)
        _ < X - 1 := hcount
        _ ≤ I.card := hIcard
    exact_mod_cast h2
  obtain ⟨i, hiI, hiB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨i, hiI, fun j hj a a' b b' ha ha' hb hb' => ?_⟩
  by_cases hjJ : J ≤ j
  · exact Or.inl (hJ i hiI j hjJ a a' b b' ha ha' hb hb')
  · have hjT : (a, a', b, b', j) ∈ T := by
      simp only [T, Finset.mem_product]
      exact ⟨ha, ha', hb, hb', Finset.mem_Ico.2 ⟨hj, by omega⟩⟩
    have : i ∉ bad (a, a', b, b', j) := fun h =>
      hiB (Finset.mem_biUnion.2 ⟨_, hjT, h⟩)
    simp only [bad, Finset.mem_filter, not_and] at this
    rcases le_or_gt |v a a' b b'| (((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ))
      with h | h
    · exact Or.inl h
    · exact Or.inr (not_lt.1 (this hiI h))

/-- The number of exceptional scales is smaller than the number of scales, for `X` large. -/
theorem count_ineq (X L : ℝ) (hX1 : 1 ≤ X) (hL : L ≤ X ^ (3 / 2 : ℝ)) (hL0 : 0 ≤ L)
    (hbig : 4 * (81 * 11 * 300001) ≤ (2 * X) ^ (9 / 20 : ℝ)) (hY : 8 ≤ 2 * X) :
    (((2 * ⌊(2 * X) ^ (1 / 100 : ℝ)⌋₊ + 1) ^ 4 * ⌈10 * L / X⌉₊ : ℕ) : ℝ) *
      (3000 * Real.log (2 * X) + 1) < X - 1 := by
  set Y : ℝ := 2 * X with hYdef
  have hY0 : 0 < Y := by linarith
  have hXpos : 0 < X := by linarith
  set A : ℝ := Y ^ (1 / 100 : ℝ) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hk : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (by linarith)
  have h1 : (2 * (⌊A⌋₊ : ℝ) + 1) ^ 4 ≤ 81 * Y ^ (1 / 25 : ℝ) := by
    have h2 : 2 * (⌊A⌋₊ : ℝ) + 1 ≤ 3 * A := by linarith
    have h3 : (2 * (⌊A⌋₊ : ℝ) + 1) ^ 4 ≤ (3 * A) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2 4
    have h4 : A ^ 4 = Y ^ (1 / 25 : ℝ) := by
      rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    calc _ ≤ (3 * A) ^ 4 := h3
      _ = 81 * Y ^ (1 / 25 : ℝ) := by rw [mul_pow, h4]; norm_num
  have hsq : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have h5 : (⌈10 * L / X⌉₊ : ℝ) ≤ 11 * Y ^ (1 / 2 : ℝ) := by
    have h6 : (⌈10 * L / X⌉₊ : ℝ) < 10 * L / X + 1 := Nat.ceil_lt_add_one (by positivity)
    have h7 : L ≤ X * X ^ (1 / 2 : ℝ) := by
      have : X ^ (3 / 2 : ℝ) = X * X ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hXpos, Real.rpow_one]
      linarith
    have h8 : 10 * L / X ≤ 10 * X ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hXpos]; nlinarith
    have h9 : X ^ (1 / 2 : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hXpos.le (by linarith) (by norm_num)
    linarith
  have h10 : 3000 * Real.log Y + 1 ≤ 300001 * Y ^ (1 / 100 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 100 by norm_num)
    rw [← hA] at this ⊢
    have h : Real.log Y ≤ 100 * A := by linarith
    linarith
  have hprod : Y ^ (1 / 25 : ℝ) * Y ^ (1 / 2 : ℝ) * Y ^ (1 / 100 : ℝ) = Y ^ (11 / 20 : ℝ) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; norm_num
  have hsplit : Y ^ (11 / 20 : ℝ) * Y ^ (9 / 20 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]; norm_num
  have hpos1 : 0 < Y ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hpos2 : 0 < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hpos3 : 0 < Y ^ (11 / 20 : ℝ) := Real.rpow_pos_of_pos hY0 _
  push_cast
  calc (2 * (⌊A⌋₊ : ℝ) + 1) ^ 4 * ⌈10 * L / X⌉₊ * (3000 * Real.log Y + 1)
      ≤ (81 * Y ^ (1 / 25 : ℝ)) * (11 * Y ^ (1 / 2 : ℝ)) * (300001 * Y ^ (1 / 100 : ℝ)) := by
        have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
        apply mul_le_mul (mul_le_mul h1 h5 (by positivity) (by positivity)) h10
          (by linarith) (by positivity)
    _ = (81 * 11 * 300001) * Y ^ (11 / 20 : ℝ) := by rw [← hprod]; ring
    _ ≤ Y ^ (9 / 20 : ℝ) / 4 * Y ^ (11 / 20 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hpos3.le
        linarith
    _ = Y / 4 := by linear_combination (1 / 4) * hsplit
    _ < X - 1 := by rw [hYdef]; linarith

theorem eventually_log_le {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (1 : ℝ)] with x hx h1
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
  exact hx

theorem mem_Icc_of_abs_le (a : ℤ) (A : ℝ) (hA : 0 ≤ A) (h : |(a : ℝ)| ≤ A) :
    a ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ := by
  have h1 : (a : ℝ) ≤ A := (le_abs_self _).trans h
  have h2 : -A ≤ (a : ℝ) := by linarith [neg_abs_le (a : ℝ)]
  rw [Finset.mem_Icc, Int.natCast_floor_eq_floor hA]
  refine ⟨?_, Int.le_floor.2 h1⟩
  have : -a ≤ ⌊A⌋ := Int.le_floor.2 (by push_cast; linarith)
  omega

theorem abs_le_of_mem_Icc (a : ℤ) (k : ℕ) (h : a ∈ Finset.Icc (-(k : ℤ)) k) :
    |(a : ℝ)| ≤ k := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 h
  rw [abs_le]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem two_pow_pow_eq (i j : ℕ) :
    ((2 : ℝ) ^ i) ^ j = Real.exp (j * (i * Real.log 2)) := by
  have h : (2 : ℝ) ^ i = Real.exp (i * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h, ← Real.exp_nat_mul]

theorem exponent_ineq (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    1 + ε / 2 ≤ (2 / 3 + ε / 2) * (3 / 2 - ε / 10) := by
  nlinarith [mul_lt_mul_of_pos_left h1 h0]

/-- Lemma 3.1 with the "sufficiently large" conditions on `L = log n'` made into hypotheses. -/
theorem exists_good_scale_aux (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (L X : ℝ)
    (hX : X = L ^ (2 / 3 + ε / 2 : ℝ)) (hL1 : 1 ≤ L) (hL2 : 4 ≤ L ^ (ε / 2 : ℝ))
    (hbig : 4 * (81 * 11 * 300001) ≤ (2 * X) ^ (9 / 20 : ℝ)) (hY8 : 8 ≤ 2 * X)
    (hlogY : 100 * Real.log (2 * X) ≤ X) (hE4 : 1003 * Real.log (2 * X) ≤ 4 * L)
    (m m' n n' : ℕ) (hm' : m' < m) (hmn : m < n) (hnn : n < n') (hn : Real.log n' = L)
    (hyp : Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ (m : ℝ) - m' ∨
      (Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ m' ∧ Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ (n' : ℝ) - n)) :
    ∃ P : ℝ, 1 < P ∧
      ((n' : ℝ) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 10 : ℝ))) ∧
      (∀ a a' b b' : ℤ, ∀ j : ℕ, 1 ≤ j →
        |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a * m + a' * m' + b * n + b' * n' : ℝ)| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a * m + a' * m' + b * n + b' * n' : ℝ)|) ∧
      (P * Real.log P ^ (100 : ℝ) ≤ (m : ℝ) - m' ∨
        (P * Real.log P ^ (100 : ℝ) ≤ m' ∧ P * Real.log P ^ (100 : ℝ) ≤ (n' : ℝ) - n)) := by
  have hL0 : 0 < L := by linarith
  have hXge : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < 2 * X := by linarith
  have hn'pos : (0 : ℝ) < n' := by
    have : (n' : ℝ) ≠ 0 := by
      intro h
      rw [h, Real.log_zero] at hn
      linarith
    positivity
  have hexpL : Real.exp L = n' := by rw [← hn, Real.exp_log hn'pos]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set A : ℝ := (2 * X) ^ (1 / 100 : ℝ) with hAdef
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hA0 : 0 ≤ A := by linarith
  have hAY : A ≤ 2 * X := by
    calc A ≤ (2 * X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * X := Real.rpow_one _
  have hlog2h : 1 / 2 ≤ Real.log 2 := by linarith
  have hiprops : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, X ≤ i ∧ (i : ℝ) ≤ 2 * X ∧
      X / 2 ≤ i * Real.log 2 ∧ (i : ℝ) * Real.log 2 ≤ 2 * X ∧ (0 : ℝ) < i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have h1 : X ≤ i := (Nat.le_ceil X).trans (by exact_mod_cast hi1)
    have h2 : (i : ℝ) ≤ 2 * X := (Nat.cast_le.2 hi2).trans (Nat.floor_le hY0.le)
    have h3 : X * (1 / 2) ≤ X * Real.log 2 := mul_le_mul_of_nonneg_left hlog2h hXpos.le
    have h4 : X * Real.log 2 ≤ i * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : (i : ℝ) * Real.log 2 ≤ i * 1 := mul_le_mul_of_nonneg_left hlog2'.le (by linarith)
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  have hlogQ : ∀ i : ℕ, Real.log ((2 : ℝ) ^ i) = i * Real.log 2 := fun i => by
    rw [Real.log_pow]
  let v : ℤ → ℤ → ℤ → ℤ → ℝ := fun a a' b b' => (a : ℝ) * m + a' * m' + b * n + b' * n'
  have hv : ∀ a a' b b', v a a' b b' = 0 ∨ 1 ≤ |v a a' b b'| := by
    intro a a' b b'
    have h : v a a' b b' = ((a * m + a' * m' + b * n + b' * n' : ℤ) : ℝ) := by
      simp only [v]; push_cast; ring
    rw [h]
    by_cases h0 : (a * m + a' * m' + b * n + b' * n' : ℤ) = 0
    · left; rw [h0]; simp
    · right
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
  have hLX : L ≤ X ^ (3 / 2 : ℝ) := by
    rw [hX, ← Real.rpow_mul hL0.le]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
  have hcount := count_ineq X L hXge hLX hL0.le hbig hY8
  have hJ : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, ⌈10 * L / X⌉₊ ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → a' ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ →
      b ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → b' ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) := by
    intro i hi j hj a a' b b' ha ha' hb hb'
    obtain ⟨hiX, hiY, hQlo, hQhi, hi0⟩ := hiprops i hi
    have hQpos : 0 < Real.log ((2 : ℝ) ^ i) := by
      rw [hlogQ]; positivity
    have hQY : Real.log ((2 : ℝ) ^ i) ≤ 2 * X := by
      rw [hlogQ]; exact hQhi
    have hk : ∀ c : ℤ, c ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → |(c : ℝ)| ≤ A := fun c hc =>
      (abs_le_of_mem_Icc c _ hc).trans (Nat.floor_le hA0)
    have hm1 : (m : ℝ) ≤ n' := by exact_mod_cast (by omega : m ≤ n')
    have hm2 : (m' : ℝ) ≤ n' := by exact_mod_cast (by omega : m' ≤ n')
    have hm3 : (n : ℝ) ≤ n' := by exact_mod_cast (by omega : n ≤ n')
    have t1 : |(a : ℝ) * m| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk a ha) hm1 (by positivity) hA0
    have t2 : |(a' : ℝ) * m'| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk a' ha') hm2 (by positivity) hA0
    have t3 : |(b : ℝ) * n| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk b hb) hm3 (by positivity) hA0
    have t4 : |(b' : ℝ) * n'| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (hk b' hb') le_rfl (by positivity) hA0
    have e1 := abs_add_le ((a : ℝ) * m + a' * m' + b * n) (b' * n')
    have e2 := abs_add_le ((a : ℝ) * m + a' * m') (b * n)
    have e3 := abs_add_le ((a : ℝ) * m) (a' * m')
    have hvle : |v a a' b b'| ≤ (2 * X) ^ 3 * Real.exp L := by
      have h1 : |v a a' b b'| ≤ A * (4 * n') := by
        change |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ _
        linarith
      have h2 : A * (4 * n') ≤ (2 * X) ^ 3 * n' := by
        have hY2 : 4 ≤ (2 * X) ^ 2 := by nlinarith
        have h4 : 4 * A ≤ (2 * X) ^ 3 := by
          calc 4 * A ≤ 4 * (2 * X) := by linarith
            _ ≤ (2 * X) ^ 2 * (2 * X) := mul_le_mul_of_nonneg_right hY2 hY0.le
            _ = (2 * X) ^ 3 := by ring
        calc A * (4 * n') = (4 * A) * n' := by ring
          _ ≤ (2 * X) ^ 3 * n' := mul_le_mul_of_nonneg_right h4 hn'pos.le
      rw [hexpL]
      linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hQpos _), two_pow_pow_eq]
    have hR1 : Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ≤ Real.exp (Real.log (2 * X) * 1000) := by
      rw [← Real.rpow_def_of_pos hY0]
      exact Real.rpow_le_rpow hQpos.le hQY (by norm_num)
    have hY3 : (2 * X) ^ 3 = Real.exp (3 * Real.log (2 * X)) := by
      have := Real.exp_nat_mul (Real.log (2 * X)) 3
      rw [Real.exp_log hY0] at this
      push_cast at this
      exact this.symm
    have hjge : 5 * L ≤ j * (i * Real.log 2) := by
      have h1 : 10 * L / X ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      have h2 : X / 2 ≤ i * Real.log 2 := hQlo
      calc 5 * L = 10 * L / X * (X / 2) := by field_simp; ring
        _ ≤ j * (i * Real.log 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |v a a' b b'| * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)
        ≤ (Real.exp (3 * Real.log (2 * X)) * Real.exp L) * Real.exp (Real.log (2 * X) * 1000) := by
          rw [← hY3]
          apply mul_le_mul hvle hR1 (Real.rpow_pos_of_pos hQpos _).le (by positivity)
      _ = Real.exp (L + 1003 * Real.log (2 * X)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (j * (i * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨i, hiI, hi⟩ := exists_good_index v hv X hXge _ _ hJ hcount
  obtain ⟨hiX, hiY, hQlo, hQhi, hi0⟩ := hiprops i hiI
  have hQpos : 0 < Real.log ((2 : ℝ) ^ i) := by
    rw [hlogQ]; positivity
  have hQY : Real.log ((2 : ℝ) ^ i) ≤ 2 * X := by
    rw [hlogQ]; exact hQhi
  have hLeps : L ^ (2 / 3 + ε : ℝ) = X * L ^ (ε / 2 : ℝ) := by
    rw [hX, ← Real.rpow_add hL0]; congr 1; ring
  refine ⟨(2 : ℝ) ^ i, one_lt_pow₀ (by norm_num) (by
      have : (1 : ℝ) ≤ i := by linarith
      have : 1 ≤ i := by exact_mod_cast this
      omega), ?_, ?_, ?_⟩
  · -- (i)
    rw [← hexpL]
    apply Real.exp_le_exp.2
    set s : ℝ := 3 / 2 - ε / 10 with hs
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have h1 : X / 2 ≤ Real.log ((2 : ℝ) ^ i) := by rw [hlogQ]; exact hQlo
    have h2 : (X / 2) ^ s ≤ Real.log ((2 : ℝ) ^ i) ^ s :=
      Real.rpow_le_rpow (by positivity) h1 hs0
    have h3 : (X / 2) ^ s = X ^ s / 2 ^ s := Real.div_rpow hXpos.le (by norm_num) s
    have h4 : X ^ s = L ^ ((2 / 3 + ε / 2) * s) := by rw [hX, ← Real.rpow_mul hL0.le]
    have h5 : L ^ (1 + ε / 2 : ℝ) ≤ L ^ ((2 / 3 + ε / 2) * s) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (exponent_ineq ε hε0 hε1)
    have h6 : L ^ (1 + ε / 2 : ℝ) = L * L ^ (ε / 2 : ℝ) := by
      rw [Real.rpow_add hL0, Real.rpow_one]
    have h7 : (2 : ℝ) ^ s ≤ 4 := by
      calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hs]; linarith)
        _ = 4 := by norm_num
    have h8 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h9 : L * 2 ^ s ≤ X ^ s := by
      calc L * 2 ^ s ≤ L * 4 := mul_le_mul_of_nonneg_left h7 hL0.le
        _ ≤ L * L ^ (ε / 2 : ℝ) := mul_le_mul_of_nonneg_left hL2 hL0.le
        _ ≤ X ^ s := by rw [h4, ← h6]; exact h5
    have h10 : L ≤ (X / 2) ^ s := by rw [h3, le_div_iff₀ h8]; exact h9
    exact h10.trans h2
  · intro a a' b b' j hj ha ha' hb hb'
    have hle : Real.log ((2 : ℝ) ^ i) ^ (1 / 100 : ℝ) ≤ A :=
      Real.rpow_le_rpow hQpos.le hQY (by norm_num)
    exact hi j hj a a' b b' (mem_Icc_of_abs_le _ _ hA0 (ha.trans hle))
      (mem_Icc_of_abs_le _ _ hA0 (ha'.trans hle)) (mem_Icc_of_abs_le _ _ hA0 (hb.trans hle))
      (mem_Icc_of_abs_le _ _ hA0 (hb'.trans hle))
  · -- (iii)
    have hR1 : Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ Real.exp X := by
      calc Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ (2 * X) ^ (100 : ℝ) :=
            Real.rpow_le_rpow hQpos.le hQY (by norm_num)
        _ = Real.exp (Real.log (2 * X) * 100) := Real.rpow_def_of_pos hY0 _
        _ ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
    have hP : (2 : ℝ) ^ i ≤ Real.exp (2 * X) := by
      calc (2 : ℝ) ^ i = Real.exp (Real.log ((2 : ℝ) ^ i)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * X) := Real.exp_le_exp.2 hQY
    have key : (2 : ℝ) ^ i * Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤
        Real.exp (L ^ (2 / 3 + ε : ℝ)) := by
      calc (2 : ℝ) ^ i * Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ Real.exp (2 * X) * Real.exp X :=
            mul_le_mul hP hR1 (Real.rpow_pos_of_pos hQpos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * X + X) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by
          rw [hLeps]; linarith [mul_le_mul_of_nonneg_left hL2 hXpos.le])
    rcases hyp with h | ⟨h1, h2⟩
    · exact Or.inl (key.trans h)
    · exact Or.inr ⟨key.trans h1, key.trans h2⟩

/-- **Selection of the scale** (MRSTT, Lemma 3.1). Condition (i) of the paper for `m, m', n, n'`
follows from the one for `n'`, since `m' < m < n < n'`. -/
theorem exists_good_scale : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ m m' n n' : ℕ,
    m' < m → m < n → n < n' → N₀ ≤ n' →
    (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (m : ℝ) - m' ∨
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' ∧
        Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (n' : ℝ) - n)) →
    ∃ P : ℝ, 1 < P ∧
      ((n' : ℝ) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 10))) ∧
      (∀ a a' b b' : ℤ, ∀ j : ℕ, 1 ≤ j →
        |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a * m + a' * m' + b * n + b' * n' : ℝ)| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a * m + a' * m' + b * n + b' * n' : ℝ)|) ∧
      (P * Real.log P ^ (100 : ℝ) ≤ (m : ℝ) - m' ∨
        (P * Real.log P ^ (100 : ℝ) ≤ m' ∧ P * Real.log P ^ (100 : ℝ) ≤ (n' : ℝ) - n)) := by
  intro ε hε0 hε1
  have hX : Tendsto (fun L : ℝ => L ^ (2 / 3 + ε / 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hY : Tendsto (fun L : ℝ => 2 * L ^ (2 / 3 + ε / 2 : ℝ)) atTop atTop :=
    hX.const_mul_atTop two_pos
  have hy : ∀ᶠ y : ℝ in atTop, 4 * (81 * 11 * 300001) ≤ y ^ (9 / 20 : ℝ) ∧ 8 ≤ y ∧
      Real.log y ≤ 1 / 200 * y :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop _).and
      ((eventually_ge_atTop 8).and (eventually_log_le (by norm_num)))
  have hE : ∀ᶠ L : ℝ in atTop, (1003 ≤ L ∧ Real.log L ≤ 1 / 10000 * L) ∧
      4 ≤ L ^ (ε / 2 : ℝ) ∧ (4 * (81 * 11 * 300001) ≤ (2 * L ^ (2 / 3 + ε / 2 : ℝ)) ^ (9 / 20 : ℝ) ∧
        8 ≤ 2 * L ^ (2 / 3 + ε / 2 : ℝ) ∧
        Real.log (2 * L ^ (2 / 3 + ε / 2 : ℝ)) ≤ 1 / 200 * (2 * L ^ (2 / 3 + ε / 2 : ℝ))) :=
    ((eventually_ge_atTop (1003 : ℝ)).and (eventually_log_le (by norm_num))).and
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 2)).eventually_ge_atTop 4).and
        (hY.eventually hy))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hE
  refine ⟨Real.exp L₀, fun m m' n n' hm' hmn hnn hN hyp => ?_⟩
  have hn'pos : (0 : ℝ) < n' := lt_of_lt_of_le (Real.exp_pos _) hN
  have hLL : L₀ ≤ Real.log n' := (Real.le_log_iff_exp_le hn'pos).2 hN
  obtain ⟨⟨hL1, hLlog⟩, hL2, hbig, hY8, hlogY⟩ := hL₀ _ hLL
  set L : ℝ := Real.log n' with hLdef
  set X : ℝ := L ^ (2 / 3 + ε / 2 : ℝ) with hXdef
  have hL0 : 0 < L := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX : Real.log X = (2 / 3 + ε / 2) * Real.log L := Real.log_rpow hL0 _
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE4 : 1003 * Real.log (2 * X) ≤ 4 * L := by
    rw [Real.log_mul (by norm_num) hXpos.ne', hlogX]
    have h1 : (2 / 3 + ε / 2) * Real.log L ≤ 7 / 6 * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) hlogL0
    linarith
  exact exists_good_scale_aux ε hε0 hε1 L X hXdef (by linarith) hL2 hbig hY8 (by linarith) hE4
    m m' n n' hm' hmn hnn rfl hyp

end Singmaster
