-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplicities in Pascal's triangle and the main statement of MRSTT Theorem 1.3

* `reps t`: the positions `(n, k)` of Pascal's triangle with `C(n, k) = t`, and `N t`, their
  number. Singmaster's conjecture (1971) asserts that `N t` is bounded for `t ≥ 2`.
* `MRSTT`: the main statement of Theorem 1.3 of Matomäki, Radziwiłł, Shao, Tao, Teräväinen,
  *Singmaster's conjecture in the interior of Pascal's triangle*, Q. J. Math. 73 (2022)
  1137–1177 (arXiv:2106.03335): at most two solutions with `exp((log n)^(2/3+ε)) ≤ m ≤ n/2`.
  The definition is identical, up to the `Real.` prefix, to the hypothesis `Singmaster.MRSTT` of
  B. Whitmore's Lean repository (github.com/benwh1/singmaster-bound), so that the two can be
  compared directly. It is proved in `Singmaster.Main` as `Singmaster.mrstt`.
-/

namespace Singmaster

/-- All positions `(n, k)` of Pascal's triangle holding the value `t`.
For `t ≥ 2`, every such position has `k ≤ n ≤ t` (because `Nat.choose n 1 = n`), so the
search box `[0, t] × [0, t]` is complete (`mem_reps`). -/
def reps (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (t + 1)) ×ˢ (Finset.range (t + 1))).filter fun p => Nat.choose p.1 p.2 = t

/-- Number of occurrences of `t` in Pascal's triangle. -/
def N (t : ℕ) : ℕ := (reps t).card

/-- **MRSTT Theorem 1.3, main statement** (Singmaster's conjecture in the interior of Pascal's
triangle): for
`0 < ε < 1` and `t` large enough in terms of `ε`, at most two solutions of `C(n, m) = t` satisfy
`exp ((log n) ^ (2/3 + ε)) ≤ m ≤ n / 2`. -/
def MRSTT : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      2 * p.2 ≤ p.1}.ncard ≤ 2

end Singmaster
