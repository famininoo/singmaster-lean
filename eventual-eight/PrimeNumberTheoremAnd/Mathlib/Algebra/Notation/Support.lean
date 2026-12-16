-- Port for Lean 4.34.1 from PrimeNumberTheoremAnd 471f10c8 (2026-12-16).
-- Architect markup removed; compatibility adjustments only. See LICENSE and PORT.txt.
module

public import Mathlib.Algebra.Notation.Support

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
