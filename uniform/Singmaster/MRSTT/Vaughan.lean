-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.LinearCombination

/-!
# Vaughan's identity

Iwaniec–Kowalski, Proposition 13.4, the decomposition of the von Mangoldt function used in the
proof of Proposition 1.12 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen. With `μ_{≤y}` and
`Λ_{≤z}` the truncations of `μ` and `Λ` to arguments `≤ y` and `≤ z`, and `*` the Dirichlet
convolution,

  `Λ = Λ_{≤z} + μ_{≤y} * log - μ_{≤y} * 1 * Λ_{≤z} + μ_{>y} * 1 * Λ_{>z}`.

For `n > z` the first term vanishes (`vonMangoldt_eq_vaughan`).
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The truncation of an arithmetic function to arguments `n ≤ y`. -/
noncomputable def truncLE (f : ArithmeticFunction ℝ) (y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ y then f n else 0, by simp⟩

@[simp]
theorem truncLE_apply (f : ArithmeticFunction ℝ) (y : ℝ) (n : ℕ) :
    truncLE f y n = if (n : ℝ) ≤ y then f n else 0 :=
  rfl

/-- **Vaughan's identity**, as an identity of arithmetic functions. -/
theorem vaughan_identity (y z : ℝ) :
    (Λ : ArithmeticFunction ℝ) = truncLE Λ z + truncLE (μ : ArithmeticFunction ℝ) y * log -
      truncLE (μ : ArithmeticFunction ℝ) y * (ζ : ArithmeticFunction ℝ) * truncLE Λ z +
      ((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) y) *
        (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ z) := by
  have h1 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  rw [← vonMangoldt_mul_zeta]
  linear_combination (truncLE Λ z - Λ) * h1

/-- **Vaughan's identity at `n > z`**: `Λ(n) = (μ_{≤y} * log)(n) - (μ_{≤y} * 1 * Λ_{≤z})(n)
+ (μ_{>y} * 1 * Λ_{>z})(n)`. -/
theorem vonMangoldt_eq_vaughan (y z : ℝ) {n : ℕ} (hn : z < n) :
    Λ n = (truncLE (μ : ArithmeticFunction ℝ) y * log) n -
      (truncLE (μ : ArithmeticFunction ℝ) y * (ζ : ArithmeticFunction ℝ) * truncLE Λ z) n +
      (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) y) *
        (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ z)) n := by
  conv_lhs => rw [vaughan_identity y z]
  simp only [ArithmeticFunction.add_apply, sub_eq_add_neg, ArithmeticFunction.neg_apply,
    truncLE_apply, ite_eq_right (not_le.2 hn), zero_add]

end Singmaster
