-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `p`-adic valuations of binomial coefficients through fractional parts

Equations (1.12) and (1.13) of Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture
in the interior of Pascal's triangle*: for a prime `p` and `k ≤ n`,

  `v_p(C(n, k)) = ∑_{j ≥ 1} ({k / p^j} + {(n - k) / p^j} - {n / p^j})`,

so two solutions of `C(n, k) = C(n', k')` give equal sums for every prime `p`. Mathlib's
`Nat.factorization_choose` counts the carries; each carry is one of the fractional-part terms
(`fract_add_fract_sub_fract`).
-/

namespace Singmaster

open Finset

/-- `{a/q} + {c/q} - {(a+c)/q}` is the carry of `a + c` in base `q > 0`. -/
theorem fract_add_fract_sub_fract (a c : ℕ) {q : ℕ} (hq : 0 < q) :
    Int.fract ((a : ℝ) / q) + Int.fract ((c : ℝ) / q) - Int.fract (((a + c : ℕ) : ℝ) / q) =
      if q ≤ a % q + c % q then 1 else 0 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [Int.fract_div_natCast_eq_div_natCast_mod]
  have h := Nat.add_mod_add_ite a c q
  rw [← add_div, ← sub_div, div_eq_iff hq'.ne']
  split_ifs with hc
  · rw [ite_eq_left hc] at h
    have h' : (((a + c) % q : ℕ) : ℝ) + q = ((a % q : ℕ) : ℝ) + ((c % q : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  · rw [ite_eq_right hc, add_zero] at h
    have h' : (((a + c) % q : ℕ) : ℝ) = ((a % q : ℕ) : ℝ) + ((c % q : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith

/-- **Legendre's formula with fractional parts** (MRSTT (1.12)): for a prime `p`, `k ≤ n` and
`log_p n < b`, `v_p(C(n, k)) = ∑_{1 ≤ j < b} ({k/p^j} + {(n-k)/p^j} - {n/p^j})`. -/
theorem factorization_choose_eq_sum_fract {p n k b : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hnb : Nat.log p n < b) :
    ((n.choose k).factorization p : ℝ) = ∑ j ∈ Ico 1 b,
      (Int.fract ((k : ℝ) / (p ^ j : ℕ)) + Int.fract (((n - k : ℕ) : ℝ) / (p ^ j : ℕ)) -
        Int.fract ((n : ℝ) / (p ^ j : ℕ))) := by
  rw [Nat.factorization_choose hp hkn hnb, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := fract_add_fract_sub_fract k (n - k) (pow_pos hp.pos j)
  rw [Nat.add_sub_cancel' hkn] at h
  rw [h]
  split_ifs <;> simp

/-- **Equal binomial coefficients have equal fractional-part sums** (MRSTT (1.13)): if
`C(n, k) = C(n', k')` with `k ≤ n`, `k' ≤ n'`, then for every prime `p` and every `b` with
`log_p n < b` and `log_p n' < b`, the sums of `factorization_choose_eq_sum_fract` agree. -/
theorem sum_fract_eq_of_choose_eq {p n k n' k' b : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hkn' : k' ≤ n') (hnb : Nat.log p n < b) (hnb' : Nat.log p n' < b)
    (h : n.choose k = n'.choose k') :
    ∑ j ∈ Ico 1 b, (Int.fract ((k : ℝ) / (p ^ j : ℕ)) +
        Int.fract (((n - k : ℕ) : ℝ) / (p ^ j : ℕ)) - Int.fract ((n : ℝ) / (p ^ j : ℕ))) =
      ∑ j ∈ Ico 1 b, (Int.fract ((k' : ℝ) / (p ^ j : ℕ)) +
        Int.fract (((n' - k' : ℕ) : ℝ) / (p ^ j : ℕ)) - Int.fract ((n' : ℝ) / (p ^ j : ℕ))) := by
  rw [← factorization_choose_eq_sum_fract hp hkn hnb,
    ← factorization_choose_eq_sum_fract hp hkn' hnb', h]

end Singmaster
