-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.Defs

/-!
# The left half of Pascal's triangle and Singmaster's bound `N t ≤ 2 log₂ t`

Elementary facts used by both main theorems.

* Monotonicity: entries of a row increase up to the middle (`choose_le_choose_of_le_half`) and
  entries of a column increase strictly (`choose_lt_choose_of_lt`, `choose_left_injective`).
* A value `t ≥ 2` occurs only strictly inside a row (`pos_lt_of_choose_eq`) and only in rows
  `n ≤ t` (`le_of_choose_eq`), so the finite search box of `reps` is complete (`mem_reps`).
* By the symmetry `C(n, k) = C(n, n - k)` it is enough to count the occurrences with `2 k ≤ n`,
  the set `halfReps t` (the set `S(t)` of Whitmore, hexagon:2611.00106, §1.3):
  `N t ≤ 2 |halfReps t|` (`N_le_two_mul_card_halfReps`). In that half an occurrence is determined
  by its column (`halfReps_injOn_snd`), and `2 ^ k ≤ C(n, k)`, which gives Singmaster's bound
  `N t ≤ 2 log₂ t` (Amer. Math. Monthly 78 (1971) 385–386; `N_le_two_mul_log`).
-/

namespace Singmaster

/-- Entries of a row increase up to the middle. -/
theorem choose_le_choose_of_le_half {n r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ n) :
    n.choose r ≤ n.choose s := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Entries of a column increase strictly. -/
theorem choose_lt_choose_of_lt {n n' k : ℕ} (hk : 0 < k) (hkn : k ≤ n + 1) (h : n < n') :
    n.choose k < n'.choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h' : n + 1 ≤ n' := h
  induction n', h' using Nat.le_induction with
  | base =>
    rw [Nat.choose_succ_succ']
    have := Nat.choose_pos (show j ≤ n by omega)
    omega
  | succ n' _ ih =>
    rw [Nat.choose_succ_succ']
    have := ih (by omega)
    omega

/-- A column of Pascal's triangle never repeats a value. -/
theorem choose_left_injective {n n' k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hn' : k ≤ n')
    (h : n.choose k = n'.choose k) : n = n' := by
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd h (choose_lt_choose_of_lt hk (by omega) hlt).ne
  · exact heq
  · exact absurd h (choose_lt_choose_of_lt hk (by omega) hgt).ne'

/-- A value `t ≥ 2` only occurs strictly inside a row. -/
theorem pos_lt_of_choose_eq {n k t : ℕ} (ht : 2 ≤ t) (h : n.choose k = t) : 0 < k ∧ k < n := by
  refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    simp at h
    omega
  · by_contra hkn
    rcases (not_lt.1 hkn).lt_or_eq with hlt | heq
    · rw [Nat.choose_eq_zero_of_lt hlt] at h
      omega
    · subst heq
      simp at h
      omega

/-- A value `t ≥ 2` only occurs in rows `n ≤ t`. -/
theorem le_of_choose_eq {n k t : ℕ} (ht : 2 ≤ t) (h : n.choose k = t) : n ≤ t := by
  obtain ⟨hk0, hkn⟩ := pos_lt_of_choose_eq ht h
  have h1 : n.choose 1 ≤ n.choose (min k (n - k)) :=
    choose_le_choose_of_le_half (by omega) (by omega)
  have h2 : n.choose (min k (n - k)) = n.choose k := by
    rcases le_total k (n - k) with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', Nat.choose_symm hkn.le]
  rw [Nat.choose_one_right, h2, h] at h1
  exact h1

/-- For `t ≥ 2` the search box of `reps` is complete. -/
theorem mem_reps {t : ℕ} (ht : 2 ≤ t) {p : ℕ × ℕ} : p ∈ reps t ↔ p.1.choose p.2 = t := by
  simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have h1 := le_of_choose_eq ht h
  have h2 := pos_lt_of_choose_eq ht h
  omega

/-- Occurrences of `t` in the left half `2 k ≤ n` of the triangle. -/
def halfReps (t : ℕ) : Finset (ℕ × ℕ) := (reps t).filter fun p => 2 * p.2 ≤ p.1

theorem mem_halfReps {t : ℕ} (ht : 2 ≤ t) {p : ℕ × ℕ} :
    p ∈ halfReps t ↔ p.1.choose p.2 = t ∧ 2 * p.2 ≤ p.1 := by
  rw [halfReps, Finset.mem_filter, mem_reps ht]

/-- A left-half occurrence is determined by its column. -/
theorem halfReps_injOn_snd {t : ℕ} (ht : 2 ≤ t) :
    Set.InjOn Prod.snd (halfReps t : Set (ℕ × ℕ)) := by
  rintro ⟨n, k⟩ hp ⟨n', k'⟩ hp' (rfl : k = k')
  rw [Finset.mem_coe, mem_halfReps ht] at hp hp'
  dsimp only at hp hp'
  obtain ⟨hk0, hkn⟩ := pos_lt_of_choose_eq ht hp.1
  obtain ⟨-, hkn'⟩ := pos_lt_of_choose_eq ht hp'.1
  rw [choose_left_injective hk0 hkn.le hkn'.le (hp.1.trans hp'.1.symm)]

/-- Every occurrence is a left-half occurrence or the mirror image of one. -/
theorem N_le_two_mul_card_halfReps {t : ℕ} (ht : 2 ≤ t) : N t ≤ 2 * (halfReps t).card := by
  have hsub : reps t ⊆ halfReps t ∪ (halfReps t).image fun p => (p.1, p.1 - p.2) := by
    rintro ⟨n, k⟩ hp
    rw [mem_reps ht] at hp
    obtain ⟨hk0, hkn⟩ := pos_lt_of_choose_eq ht hp
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h : 2 * k ≤ n
    · exact Or.inl ((mem_halfReps ht).2 ⟨hp, h⟩)
    · refine Or.inr ⟨(n, n - k), (mem_halfReps ht).2 ⟨?_, ?_⟩, ?_⟩
      · change n.choose (n - k) = t
        rw [Nat.choose_symm hkn.le]
        exact hp
      · change 2 * (n - k) ≤ n
        omega
      · change (n, n - (n - k)) = (n, k)
        rw [Nat.sub_sub_self hkn.le]
  calc N t = (reps t).card := rfl
    _ ≤ (halfReps t ∪ (halfReps t).image fun p => (p.1, p.1 - p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (halfReps t).card + ((halfReps t).image fun p => (p.1, p.1 - p.2)).card :=
        Finset.card_union_le _ _
    _ ≤ (halfReps t).card + (halfReps t).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (halfReps t).card := by ring

/-- `2 ^ k ≤ C(n, k)` in the left half. -/
theorem two_pow_le_choose : ∀ {k n : ℕ}, 2 * k ≤ n → 2 ^ k ≤ n.choose k
  | 0, _, _ => by simp
  | _ + 1, 0, h => by omega
  | k + 1, n + 1, h => by
    have ih : 2 ^ k ≤ n.choose k := two_pow_le_choose (by omega)
    have h2 : 2 * (k + 1) * 2 ^ k ≤ (n + 1) * n.choose k := Nat.mul_le_mul (by omega) ih
    rw [Nat.add_one_mul_choose_eq] at h2
    have h3 : 2 ^ (k + 1) * (k + 1) ≤ (n + 1).choose (k + 1) * (k + 1) := by
      calc 2 ^ (k + 1) * (k + 1) = 2 * (k + 1) * 2 ^ k := by ring
        _ ≤ _ := h2
    exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-- A value `t ≥ 2` occurs in at most `log₂ t` columns of the left half. -/
theorem card_halfReps_le_log {t : ℕ} (ht : 2 ≤ t) : (halfReps t).card ≤ Nat.log 2 t := by
  have hsub : (halfReps t).image Prod.snd ⊆ Finset.Icc 1 (Nat.log 2 t) := by
    intro k hk
    obtain ⟨⟨n, k'⟩, hp, rfl⟩ := Finset.mem_image.1 hk
    rw [mem_halfReps ht] at hp
    obtain ⟨hk0, -⟩ := pos_lt_of_choose_eq ht hp.1
    have h2 : 2 ^ k' ≤ t := hp.1 ▸ two_pow_le_choose hp.2
    exact Finset.mem_Icc.2 ⟨hk0, Nat.le_log_of_pow_le (by norm_num) h2⟩
  calc (halfReps t).card = ((halfReps t).image Prod.snd).card :=
        (Finset.card_image_of_injOn (halfReps_injOn_snd ht)).symm
    _ ≤ (Finset.Icc 1 (Nat.log 2 t)).card := Finset.card_le_card hsub
    _ = Nat.log 2 t := by simp

/-- **Singmaster's bound** (1971): `N t ≤ 2 log₂ t`. -/
theorem N_le_two_mul_log {t : ℕ} (ht : 2 ≤ t) : N t ≤ 2 * Nat.log 2 t :=
  (N_le_two_mul_card_halfReps ht).trans (Nat.mul_le_mul_left 2 (card_halfReps_le_log ht))

end Singmaster
