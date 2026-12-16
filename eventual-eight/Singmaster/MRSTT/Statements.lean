-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.VanDerCorput
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Interface statements for the MRSTT formalization

Statements that are proved in one module and used in another, fixed here so that both sides can
be developed independently. Each is a `Prop`; the theorem proving it lives in the module named
in its docstring.

* `PrimeEquidistribution`: MRSTT (3.7), the averaged form of Proposition 1.12(i) used in
  Section 3. Its proof (from Vaughan's identity, the PNT and the exponential sums of Section 4)
  belongs to `Singmaster.MRSTT.PrimeSums`; its use, to `Singmaster.MRSTT.Distance`.
* `DistanceBound`: MRSTT Proposition 1.9 in the form proved in Section 3. Proved in
  `Singmaster.MRSTT.Distance` from `PrimeEquidistribution`; used in the deduction of
  Theorem 1.3 (`Singmaster.MRSTT.Interior`).
* `VinogradovEstimate`: Vinogradov's exponential sum estimate, MRSTT Lemma 4.1. Proved in
  `Singmaster.MRSTT.Vinogradov`; used to prove Proposition 4.2 in
  `Singmaster.MRSTT.ExpSumIntegers`.
* `ExpSumIntegersEstimate`: the conclusion of MRSTT Proposition 4.2. Proved in
  `Singmaster.MRSTT.ExpSumIntegers` (from `VinogradovEstimate`); used to prove
  `PrimeEquidistribution` in `Singmaster.MRSTT.PrimeSums`.
-/

namespace Singmaster

open scoped Real

/-- **MRSTT Lemma 4.1** (Vinogradov's exponential sum estimate, Iwaniec–Kowalski Theorem 8.25),
with existential constants, for analytic phases (`⊤ : WithTop ℕ∞` is `ω`), which is all that the
application in Proposition 4.2 needs. -/
def VinogradovEstimate : Prop :=
  ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2)

/-- The primes in `[P, P + P / log^{100} P]`, the sampling set of MRSTT Section 3. -/
noncomputable def primeWindow (P : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈P⌉₊ ⌊P + P / Real.log P ^ (100 : ℝ)⌋₊).filter Nat.Prime

/-- **MRSTT (3.7)**: for `ε > 0` and `P` large, `j ≥ 1` and `|N|, |M| ≤ exp(log^{3/2-ε} P)`, the
average of `e(N/p + M/p^j)` over the primes `p ∈ I = [P, P + P/log^{100} P]` equals the average
of `e(N/t + M/t^j)` over `t ∈ I` up to `log^{-99} P`. -/
def PrimeEquidistribution : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ P₀ : ℝ, ∀ (P N M : ℝ) (j : ℕ), P₀ ≤ P → 1 ≤ j →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (N / p + M / (p : ℝ) ^ j) -
        ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ *
          ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), eC (N / t + M / t ^ j)‖ ≤
      1 / Real.log P ^ (99 : ℝ)

/-- **MRSTT Proposition 1.9** (distance estimate), as proved in Section 3: two left-half solutions
`(n, m)`, `(n', m')` of `C(n, m) = C(n', m')` with `m' < m` satisfy
`m - m' < exp(log^{2/3+ε} n')`, and also `n' - n < exp(log^{2/3+ε} n')` once
`m' ≥ exp(log^{2/3+ε} n')`, provided `n'` is large. -/
def DistanceBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ n m n' m' : ℕ,
    1 ≤ m' → m' < m → 2 * m ≤ n → 2 * m' ≤ n' → n.choose m = n'.choose m' →
    N₀ ≤ n' →
    (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε)) ∧
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' →
        (n' : ℝ) - n < Real.exp (Real.log n' ^ (2 / 3 + ε)))

/-- **MRSTT Proposition 4.2** (exponential sums over integers), the conclusion of
`norm_sum_eC_inv_pow_le`. -/
def ExpSumIntegersEstimate : Prop :=
  ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
      (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
          X / Real.log X ^ A)

end Singmaster
