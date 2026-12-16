import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Singmaster candidate v2.4, paper/tables.tex, "A monic table with a short
perturbation".  Only the prescribed nodes need be simple.  We do not
impose any separability condition on the unused roots of the quotient. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

/-- Consecutive integral nodes. -/
def node (a u : ℕ) : ℤ := (a : ℤ) + u

/-- A translated falling factorial; `grid 0 n` is the usual (X)_n. -/
def grid (a U : ℕ) : ℤ[X] := ∏ u ∈ range U, (X - C (node a u))

theorem monic_grid (a U : ℕ) : (grid a U).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

@[simp] theorem natDegree_grid (a U : ℕ) : (grid a U).natDegree = U := by
  unfold grid
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem node_inj (a : ℕ) : Function.Injective (node a) := by
  intro u v h
  simp only [node, add_right_inj, Nat.cast_inj] at h
  exact h

@[simp] theorem eval_grid {u U : ℕ} (a : ℕ) (hu : u < U) :
    (grid a U).eval (node a u) = 0 := by
  unfold grid
  rw [eval_prod]
  exact prod_eq_zero (mem_range.mpr hu) (by simp)

theorem derivative_grid {u U : ℕ} (a : ℕ) (hu : u < U) :
    (derivative (grid a U)).eval (node a u) =
      ∏ j ∈ (range U).erase u, (node a u - node a j) := by
  unfold grid
  rw [← mul_prod_erase _ _ (mem_range.mpr hu), derivative_mul]
  simp [eval_prod]

theorem derivative_grid_ne_zero {u U : ℕ} (a : ℕ) (hu : u < U) :
    (derivative (grid a U)).eval (node a u) ≠ 0 := by
  rw [derivative_grid a hu]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 ((node_inj a h).symm))

theorem grid_dvd_grid (a : ℕ) {n m : ℕ} (h : n ≤ m) : grid a n ∣ grid a m :=
  prod_dvd_prod_of_subset _ _ _ (range_mono h)

theorem map_falling_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) (x : R) (n : ℕ) :
    ((grid 0 n).map φ).eval x = ∏ j : Fin n, (x - (j.val : R)) := by
  simp only [grid, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod,
    eval_sub, eval_X, eval_C]
  simp only [node, Nat.cast_zero, zero_add, map_natCast]
  exact (Fin.prod_univ_eq_prod_range (fun j : ℕ => x - (j : R)) n).symm

theorem exists_shift (a U : ℕ) (P : ℤ[X]) :
    ∃ t : ℕ, t ≤ U ∧ ∀ u < U, (P + C (t:ℤ)).eval (node a u) ≠ 0 := by
  let bad := (range U).image (fun u => (P.eval (node a u)).natAbs)
  have h : bad.card < (range (U + 1)).card := by
    have hb : bad.card ≤ (range U).card := card_image_le
    rw [card_range] at hb ⊢
    omega
  obtain ⟨t, ht, hbad⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),?_⟩
  intro u hu he
  rw [eval_add, eval_C] at he
  apply hbad
  refine mem_image.mpr ⟨u,mem_range.mpr hu,?_⟩
  rw [eq_neg_of_add_eq_zero_left he, Int.natAbs_neg, Int.natAbs_natCast]

/-- One integer table per axis, before the simulation prime is chosen. -/
structure Star (a U : ℕ) where
  V : ℤ[X]
  t : ℕ
  small : t ≤ U
  defn : V = grid 0 (3*U) /ₘ grid a U + C (t:ℤ)
  good : ∀ u < U, V.eval (node a u) ≠ 0

def makeStar (a U : ℕ) : Star a U :=
  let h := exists_shift a U (grid 0 (3*U) /ₘ grid a U)
  ⟨_,h.choose,h.choose_spec.1,rfl,h.choose_spec.2⟩

namespace Star
variable {a U : ℕ} (S : Star a U)

def F : ℤ[X] := grid a U * S.V

theorem short : (S.F - grid 0 (3*U)).natDegree ≤ U := by
  have id : S.F - grid 0 (3*U) =
      grid a U * C (S.t:ℤ) - (grid 0 (3*U) %ₘ grid a U) := by
    rw [F,S.defn,modByMonic_eq_sub_mul_div]
    ring
  rw [id]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
  · simp
  · simpa only [natDegree_grid] using
      natDegree_modByMonic_le (grid 0 (3*U)) (monic_grid a U)

theorem degree_V (hU : 0 < U) : S.V.natDegree = 2*U := by
  have hd : (grid 0 (3*U) /ₘ grid a U).natDegree = 2*U := by
    rw [natDegree_divByMonic _ (monic_grid a U),natDegree_grid,natDegree_grid]
    omega
  rw [S.defn,natDegree_add_eq_left_of_natDegree_lt (by rw [hd,natDegree_C]; omega),hd]

theorem monic_V (hU : 0 < U) : S.V.Monic := by
  rw [S.defn]
  apply Monic.add_of_left
  · have d : (grid a U).degree ≤ (grid 0 (3*U)).degree :=
      (degree_lt_degree (by simp; omega)).le
    exact (leadingCoeff_divByMonic_of_monic (monic_grid a U) d).trans (monic_grid 0 (3*U))
  · apply degree_lt_degree
    rw [natDegree_C, natDegree_divByMonic _ (monic_grid a U), natDegree_grid,natDegree_grid]
    omega

theorem monic_F (hU : 0 < U) : S.F.Monic := (monic_grid _ _).mul (S.monic_V hU)

theorem degree_F (hU : 0 < U) : S.F.natDegree = 3*U := by
  rw [F,natDegree_mul (monic_grid a U).ne_zero (S.monic_V hU).ne_zero,
    natDegree_grid,S.degree_V hU]
  omega

@[simp] theorem eval_F {u : ℕ} (hu : u < U) : S.F.eval (node a u) = 0 := by
  rw [F,eval_mul,eval_grid a hu,zero_mul]

theorem derivative_F {u : ℕ} (hu : u < U) :
    (derivative S.F).eval (node a u) =
      (derivative (grid a U)).eval (node a u) * S.V.eval (node a u) := by
  rw [F,derivative_mul,eval_add,eval_mul,eval_mul,eval_grid a hu,zero_mul,add_zero]

theorem simple {u : ℕ} (hu : u < U) : (derivative S.F).eval (node a u) ≠ 0 := by
  rw [S.derivative_F hu]
  exact mul_ne_zero (derivative_grid_ne_zero a hu) (S.good u hu)

end Star

end Singmaster.Growing.Roots
