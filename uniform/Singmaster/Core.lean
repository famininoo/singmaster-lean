import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card

/-!
# Counting the two halves of Pascal's triangle

The predicate `solutions` and the target `Statement` have the same mathematical content
as the Formal Conjectures Singmaster target. No unresolved theorem is postulated here.
-/

set_option autoImplicit false

namespace Singmaster

def solutions (t : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.2 ∧ x.2 < x.1 ∧ x.1.choose x.2 = t}

def Statement : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, t > 1 → (solutions t).Finite ∧ (solutions t).ncard ≤ C

def half (t : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1 ∧ x.1.choose x.2 = t}

def mirror (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.1 - x.2)

theorem choose_strict_row {a b k : ℕ} (hk : 0 < k) (ha : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  have h : a.choose k < (a+1).choose k := by
    rw [Nat.choose_succ_left a k hk]
    have hp : 0 < a.choose (k-1) := Nat.choose_pos (by omega)
    omega
  exact h.trans_le (Nat.choose_le_choose k hab)

theorem row_le_choose {a k : ℕ} (hk : 1 ≤ k) (ha : 2 * k ≤ a) :
    a ≤ a.choose k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem column_inj (t : ℕ) : Set.InjOn Prod.snd (half t) := by
  rintro ⟨a,k⟩ ⟨hk,ha,he⟩ ⟨b,l⟩ ⟨_,hb,hf⟩ h
  change k = l at h
  subst l
  change 1 ≤ k at hk
  change 2 * k ≤ a at ha
  change 2 * k ≤ b at hb
  change a.choose k = t at he
  change b.choose k = t at hf
  have hrow : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact False.elim ((choose_strict_row hk (by omega) hlt).ne (he.trans hf.symm))
    · exact heq
    · exact False.elim ((choose_strict_row hk (by omega) hgt).ne (hf.trans he.symm))
  exact Prod.ext hrow rfl

theorem bounded_columns {t m : ℕ} {s : Set (ℕ × ℕ)} (hs : s ⊆ half t)
    (hm : ∀ x ∈ s, x.2 < m) : s.Finite ∧ s.ncard ≤ m := by
  have hmap : Set.MapsTo Prod.snd s (Finset.range m : Set ℕ) := by
    intro x hx
    exact Finset.mem_range.mpr (hm x hx)
  have hi := (column_inj t).mono hs
  have hf := (Finset.range m).finite_toSet
  refine ⟨Set.Finite.of_injOn hmap hi hf, ?_⟩
  simpa only [Set.ncard_coe_finset, Finset.card_range] using (Set.ncard_le_ncard_of_injOn Prod.snd (fun x hx => hmap hx) hi hf)

theorem half_finite_bound (t : ℕ) : (half t).Finite ∧ (half t).ncard ≤ t := by
  refine bounded_columns (Set.Subset.rfl) ?_
  intro x hx
  obtain ⟨hk,ha,ht⟩ := hx
  have hb := row_le_choose hk ha
  omega

theorem solution_cover (t : ℕ) :
    solutions t ⊆ (half t) ∪ mirror '' (half t) := by
  rintro ⟨a,k⟩ ⟨hk,ha,ht⟩
  change 1 ≤ k at hk
  change k < a at ha
  change a.choose k = t at ht
  by_cases h : 2 * k ≤ a
  · exact Or.inl ⟨hk,h,ht⟩
  · right
    refine ⟨(a,a-k),?_,?_⟩
    · change 1 ≤ a-k ∧ 2 * (a-k) ≤ a ∧ a.choose (a-k) = t
      exact ⟨by omega,by omega,(Nat.choose_symm ha.le).trans ht⟩
    · exact Prod.ext rfl (Nat.sub_sub_self ha.le)

theorem solutions_finite_bound (t : ℕ) :
    (solutions t).Finite ∧ (solutions t).ncard ≤ 2 * (half t).ncard := by
  have hf := (half_finite_bound t).1
  have hu := hf.union (hf.image mirror)
  have hle := Set.ncard_le_ncard (solution_cover t) hu
  have hsum := Set.ncard_union_le (half t) (mirror '' half t)
  have him := Set.ncard_image_le (f := mirror) hf
  exact ⟨hu.subset (solution_cover t), by omega⟩

end Singmaster
