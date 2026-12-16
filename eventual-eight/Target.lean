import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/- Standalone target without any imported project modules. This does not
claim a bound on all t>1. The threshold T is existential. -/
set_option autoImplicit false
def IndependentTarget : Prop :=
  (∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.Finite ∧
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.ncard ≤ 8) ∧
  {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = 3003}.ncard = 8
