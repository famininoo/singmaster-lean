import Singmaster.PairFinal
import Singmaster.Exact3003
import Singmaster.Joined
import Singmaster.WittNarrow

/-! The full left/right result, with the witnesses counted as ordered
row-column pairs. The threshold is not claimed to be explicit. -/
set_option autoImplicit false
namespace Singmaster

theorem eventual_eight_of_fixed_pairs (h : FixedPairFinite) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.Finite ∧
      {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.ncard ≤ 8 := by
  obtain ⟨T,hT,hm⟩ := joined Sharp08.coordinated_scales h
  exact ⟨T,hT,fun t ht => ⟨(solutions_finite_bound t).1,(hm t ht).1⟩⟩

theorem eventual_eight :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t ≥ T, (solutions t).ncard ≤ 8 ∧ N t ≤ 8 :=
  joined Sharp08.coordinated_scales fixed_pair

/-- Two assertions: the eventual bound, and an exact finite example.
No explicit threshold and no bound in the entire finite gap are asserted. -/
theorem eventual_eight_and_3003 :
  (∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.Finite ∧
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.ncard ≤ 8) ∧
  {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = 3003}.ncard = 8 :=
  ⟨eventual_eight_of_fixed_pairs fixed_pair, exactly_eight.1⟩

end Singmaster
