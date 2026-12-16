import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/- External target, elaborated without loading the proof or any project modules. -/
set_option autoImplicit false
def IndependentTarget : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, t > 1 →
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.Finite ∧
    {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 < x.1 ∧ Nat.choose x.1 x.2 = t}.ncard ≤ C
