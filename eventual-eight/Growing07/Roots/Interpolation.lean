import Growing07.Roots.Lift
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic

/-! Integer Lagrange interpolation on the translated consecutive nodes in
Singmaster v2.4, tables.tex. The clearing multiplier is exactly divisible by
each signed derivative, no extra per-node powers. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

theorem left_factorial (a u : ℕ) :
    ∏ j ∈ range u, (node a u - node a j) = (u.factorial : ℤ) := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
    ← prod_range_reflect (fun j : ℕ => node a u - node a j) u]
  apply prod_congr rfl
  intro j hj
  have h := mem_range.mp hj
  simp only [node]
  omega

theorem num_factorial (a u U : ℕ) (hu : u < U) :
    (∏ j ∈ (range U).erase u, (node a u - node a j)).natAbs =
      u.factorial * (U - 1 - u).factorial := by
  induction U with
  | zero => omega
  | succ n ih =>
    rw [range_add_one]
    by_cases he : n = u
    · subst n
      rw [erase_insert notMem_range_self,left_factorial,Int.natAbs_natCast]
      simp
    · have hlu : u < n := by omega
      have hn : n ∉ (range n).erase u := by simp
      rw [erase_insert_of_ne he,prod_insert hn,Int.natAbs_mul,ih hlu]
      have hab : (node a u - node a n).natAbs = n-u := by unfold node; omega
      rw [hab,Nat.add_sub_cancel,show n-u=(n-1-u)+1 by omega,Nat.factorial_succ]
      ring

theorem denominator_dvd (a : ℕ) {u U : ℕ} (hu : u < U) :
    (derivative (grid a U)).eval (node a u) ∣ ((U-1).factorial : ℤ) := by
  rw [derivative_grid a hu, ← Int.natAbs_dvd_natAbs,
    num_factorial a u U hu, Int.natAbs_natCast]
  exact Nat.factorial_mul_factorial_dvd_factorial (by omega)

/-- The numerator of the Lagrange polynomial for node `u`. -/
def omitNode (a U u : ℕ) : ℤ[X] :=
  ∏ j ∈ (range U).erase u, (X - C (node a j))

theorem omit_degree (a : ℕ) {u U : ℕ} (hu : u < U) :
    (omitNode a U u).natDegree = U - 1 := by
  unfold omitNode
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem (mem_range.mpr hu),card_range]

theorem omit_own (a : ℕ) {u U : ℕ} (hu : u < U) :
    (omitNode a U u).eval (node a u) = (derivative (grid a U)).eval (node a u) := by
  rw [derivative_grid a hu,omitNode,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem omit_other (a : ℕ) {u U j : ℕ} (hu : u < U) (hne : u ≠ j) :
    (omitNode a U j).eval (node a u) = 0 := by
  rw [omitNode, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hne,mem_range.mpr hu⟩) (by simp)

/-- Interpolate arbitrary integral data multiplied by `c` on the entire axis. -/
def interpolate (a U : ℕ) (c : ℤ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ u ∈ range U,
    C (c / (derivative (grid a U)).eval (node a u) * f u) * omitNode a U u

theorem degree_interpolate (a U : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    (interpolate a U c f).natDegree ≤ U-1 := by
  apply natDegree_sum_le_of_forall_le
  intro u hu
  exact (natDegree_C_mul_le _ _).trans (omit_degree a (mem_range.mp hu)).le

theorem eval_interpolate (a : ℕ) {u U : ℕ} (hu : u < U) {c : ℤ}
    (hc : ((U-1).factorial:ℤ) ∣ c) (f : ℕ → ℤ) :
    (interpolate a U c f).eval (node a u) = c * f u := by
  rw [interpolate,eval_finsetSum,sum_eq_single_of_mem u (mem_range.mpr hu)]
  · rw [eval_mul,eval_C,omit_own a hu,mul_comm (_ * f u),← mul_assoc,
      Int.mul_ediv_cancel' ((denominator_dvd a hu).trans hc)]
  · intro j _ hj
    rw [eval_mul,omit_other a hu (Ne.symm hj),mul_zero]

end Singmaster.Growing.Roots
