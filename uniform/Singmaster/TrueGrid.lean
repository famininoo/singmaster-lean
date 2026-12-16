import Singmaster.GridIdeal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Singmaster
open MvPolynomial
open scoped BigOperators

/-- The integral ordinate corresponding to a translated binomial row. -/
def trueY (a k U u : ℕ) : ℕ :=
  k.factorial * (a+u).descFactorial u * (a-k).descFactorial (U-u)

theorem trueGrid_factorization {a k U t u : ℕ} (hu : u ≤ U)
    (ht : a.choose k = t) :
    (a+u).descFactorial (k+U) = t * trueY a k U u := by
  have h1 := Nat.descFactorial_mul_descFactorial
    (n := a+u) (k := u) (m := k+U) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial
    (n := a) (k := k) (m := k+U-u) (by omega)
  rw [show a+u-u = a by omega] at h1
  rw [show k+U-u-k = U-u by omega, Nat.descFactorial_eq_factorial_mul_choose a k, ht] at h2
  rw [← h1, ← h2, trueY]
  ring

theorem trueY_pos {a k U u : ℕ} (ha : k+U ≤ a) :
    0 < trueY a k U u := by
  unfold trueY
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
    (Nat.descFactorial_pos.mpr (by omega))) (Nat.descFactorial_pos.mpr (by omega))

theorem trueY_le {a k U u : ℕ} (hu : u ≤ U) :
    trueY a k U u ≤ k^k*(a+U)^U := by
  have h1 : (a+u).descFactorial u ≤ (a+U)^u :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : (a-k).descFactorial (U-u) ≤ (a+U)^(U-u) :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  unfold trueY
  calc
    _ ≤ k^k * (a+U)^u * (a+U)^(U-u) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le_pow _) h1) h2
    _ = k^k * (a+U)^U := by
      rw [mul_assoc, ← pow_add, show u+(U-u) = U by omega]

/-- Adjacent ordinates satisfy the division-free ratio of falling products. -/
theorem trueY_succ_mul {a k U u : ℕ} (hu : u < U) :
    trueY a k U (u+1) * ((a-k) - (U-(u+1))) =
      trueY a k U u * (a+u+1) := by
  have he : U-u = (U-(u+1))+1 := by omega
  unfold trueY
  rw [show a+(u+1) = a+u+1 by omega, Nat.succ_descFactorial_succ, he,
    Nat.descFactorial_succ]
  ring

/-- Evaluation of the axis product at a natural row agrees with the cast of
its descending factorial, even in positive characteristic. -/
theorem eval_gridFactor_nat {K : Type*} [Field K] (i : Fin 2) (m a : ℕ)
    (h : m ≤ a) (x : Fin 2 → K) (hx : x i = (a:K)) :
    MvPolynomial.eval x (gridFactor K i m) = (a.descFactorial m : K) := by
  rw [gridFactor, map_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hja : j ≤ a := (Finset.mem_range.mp hj).le.trans h
  rw [map_sub, eval_X, eval_C, hx, Nat.cast_sub hja]

theorem eval_gridFactor_true {K : Type*} [Field K] (i : Fin 2)
    {a k U t u : ℕ} (ha : k+U ≤ a) (hu : u < U) (ht : a.choose k = t)
    (x : Fin 2 → K) (hx : x i = ((a+u : ℕ):K)) :
    MvPolynomial.eval x (gridFactor K i (k+U)) = (t:K) * (trueY a k U u : K) := by
  rw [eval_gridFactor_nat i (k+U) (a+u) (by omega) x hx, trueGrid_factorization hu.le ht, Nat.cast_mul]

end Singmaster
