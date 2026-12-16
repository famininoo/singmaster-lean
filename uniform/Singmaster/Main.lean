import Singmaster.Outer
import Singmaster.Inner

/-! Bounded multiplicity in Pascal's triangle.
The last theorem is written without abbreviating the solution set.
All pairs of natural numbers are counted, with reflection included.
The uniform bound is existential, not an assertion that 8 suffices. -/

set_option autoImplicit false
namespace Singmaster

/-- The interior input used by the arithmetic reduction is literally MRSTT. -/
theorem same_interior : InteriorInput = MRSTT := rfl

theorem interior_theorem : InteriorInput := mrstt

/-- Singmaster's conjecture, in the formulation of
FormalConjectures/Wikipedia/Singmaster.lean. -/
theorem singmaster : ∃ C : ℕ, ∀ t : ℕ, t > 1 →
    (solutions t).Finite ∧ (solutions t).ncard ≤ C :=
  singmaster_of_inner interior_theorem

/-- The same conclusion in the finite-list notation of SingmasterBounds. -/
theorem bounded_N : ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → N t ≤ C := by
  obtain ⟨C,hC⟩ := singmaster
  refine ⟨C, ?_⟩
  intro t ht
  have he : (reps t : Set (ℕ × ℕ)) = solutions t := by
    ext u
    rw [Finset.mem_coe, mem_reps ht]
    exact ⟨fun hu => ⟨(pos_lt_of_choose_eq ht hu).1,
      (pos_lt_of_choose_eq ht hu).2, hu⟩, fun hu => hu.2.2⟩
  simpa only [← he,Set.ncard_coe_finset,N] using (hC t ht).2

theorem singmaster_explicit : ∃ C : ℕ, ∀ t : ℕ, t > 1 →
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.Finite ∧
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.ncard ≤ C :=
  singmaster

end Singmaster
