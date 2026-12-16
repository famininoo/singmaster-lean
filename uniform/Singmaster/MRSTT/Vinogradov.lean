-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Statements
import Singmaster.MRSTT.Vinogradov.Padic
import Singmaster.MRSTT.Vinogradov.MeanValue
import Singmaster.MRSTT.Vinogradov.Holder
import Singmaster.MRSTT.Vinogradov.LinearSums
import Singmaster.MRSTT.Vinogradov.Assembly

/-!
# Vinogradov's exponential sum estimate (MRSTT Lemma 4.1 = Iwaniec–Kowalski Theorem 8.25)

Let `X ≥ 2`, `F ≥ X^4`, `α ≥ 1`, `[a, b] ⊂ [X, 2X]`, and let `f` be smooth near `[a, b]` with
`α^(-r³) F ≤ t^r |f⁽ʳ⁾(t)| / r! ≤ α^(r³) F` for `t ∈ [a, b]` and `1 ≤ r ≤ 10 ⌈log F / log X⌉ + 1`.
If `log α (log F)² / (log X)³ < δ` then `∑_{a ≤ n ≤ b} e(f(n)) ≪ α X exp (-c (log X)³ / (log F)²)`.

The proof follows Iwaniec–Kowalski, §8.5, and is split over the files `Vinogradov/*.lean`:

* `Reduction`: Taylor expansion and averaging over `q = x y` (IK Steps I–II);
* `Holder`: Hölder's inequality and the reduction to linear sums (IK Steps III–IV);
* `MeanValue`, `Padic`: Vinogradov's mean value theorem (IK Step V);
* `LinearSums`: the linear sums (IK Step VI);
* `Pointwise`, `Assembly`: the choice of parameters (IK Step VII).

`vinogradov_expSum` is stated for `C^∞` phases, `ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` (in Mathlib
`⊤ : WithTop ℕ∞` means analytic). `vinogradovEstimate` is the weaker form `VinogradovEstimate`
for analytic phases, which is the one used in Proposition 4.2.
-/

namespace Singmaster

open scoped Real

/-- **Vinogradov's exponential sum estimate** (MRSTT Lemma 4.1, IK Theorem 8.25). -/
theorem vinogradov_expSum :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2) :=
  vinogradov_expSum_of_poly
    (vinogradovPoly_of (vino_mvt_of_padic vino_padic) vino_holder vino_dBound)

/-- MRSTT Lemma 4.1 in the form `VinogradovEstimate` (analytic phases). -/
theorem vinogradovEstimate : VinogradovEstimate := by
  obtain ⟨c, hc, δ, hδ, C, hC, h⟩ := vinogradov_expSum
  exact ⟨c, hc, δ, hδ, C, hC, fun X F α a b f hX hF hα hXa hab hb hf hr hδ' =>
    h X F α a b f hX hF hα hXa hab hb (hf.of_le le_top) hr hδ'⟩

end Singmaster
