import Target

/-!
# Left to Solve target comparison

The source formulation below is transcribed from the statement in
FormalConjectures/Wikipedia/Singmaster.lean at commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53, as used by the
Left to Solve task Singmaster.singmaster. This file does not import
or use any proof from Formal Conjectures or from this release.
-/
set_option autoImplicit false

namespace Board

def solutions (t : ℕ) : Set (ℕ × ℕ) :=
  {(n, k) | 1 ≤ k ∧ k < n ∧ Nat.choose n k = t}

def statement : Prop :=
  ∃ (C : ℕ), ∀ (t : ℕ), t > 1 →
    (solutions t).Finite ∧ (solutions t).ncard ≤ C

theorem matchesIndependentTarget : statement = IndependentTarget := by
  rfl

#print axioms matchesIndependentTarget

end Board
