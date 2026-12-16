import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace Singmaster
open Polynomial

variable {K : Type*} [Field K]

/-- Finite expansion in powers of a positive-degree univariate polynomial,
with all coefficients below that polynomial's degree. -/
theorem exists_poly_power_expansion (F V : Polynomial K) (hF : 0 < F.natDegree)
    (B : ℕ) (hV : V.natDegree < (B+1)*F.natDegree) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < F.natDegree) ∧
      V = ∑ j ∈ Finset.range (B+1), F^j * U j := by
  have hF0 : F ≠ 0 := by
    intro h; simp [h] at hF
  induction B generalizing V with
  | zero =>
    have h : V.natDegree < F.natDegree := by simpa using hV
    exact ⟨fun _ => V, fun _ _ => h, by simp⟩
  | succ B ih =>
    have hq : (V/F).natDegree < (B+1)*F.natDegree := by
      by_cases hz : V/F = 0
      · simpa [hz] using Nat.mul_pos (Nat.succ_pos B) hF
      · have hVF : F.degree ≤ V.degree := not_lt.mp (fun h =>
          hz ((Polynomial.div_eq_zero_iff hF0).mpr h))
        have hV0 : V ≠ 0 := by
          intro h
          exact hz (by simp [h])
        have hd := Polynomial.degree_add_div hF0 hVF
        rw [Polynomial.degree_eq_natDegree hF0, Polynomial.degree_eq_natDegree hz,
          Polynomial.degree_eq_natDegree hV0, ← Nat.cast_add] at hd
        have hdn : F.natDegree + (V/F).natDegree = V.natDegree := by exact_mod_cast hd
        rw [show B+1+1 = B+1+1 from rfl, Nat.add_mul, Nat.one_mul] at hV
        omega
    obtain ⟨U,hU,he⟩ := ih (V/F) hq
    let T : ℕ → Polynomial K
      | 0 => V % F
      | j+1 => U j
    refine ⟨T,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact Polynomial.natDegree_mod_lt V hF.ne'
      | succ j => exact hU j (by omega)
    · rw [Finset.sum_range_succ']
      simp only [T, pow_zero, one_mul, pow_succ' F, mul_assoc, ← Finset.mul_sum, ← he]
      simpa [mul_comm] using (EuclideanDomain.div_add_mod V F).symm

theorem exists_X_pow_expansion (F : Polynomial K) (hF : 0 < F.natDegree)
    (h B : ℕ) (hb : h < (B+1)*F.natDegree) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < F.natDegree) ∧
      X^h = ∑ j ∈ Finset.range (B+1), F^j * U j := by
  exact exists_poly_power_expansion F (X^h) hF B (by simpa using hb)

def gridPoly (K : Type*) [Field K] (m : ℕ) : Polynomial K :=
  ∏ j : Fin m, (X - C (j.val:K))

theorem gridPoly_natDegree (K : Type*) [Field K] (m : ℕ) :
    (gridPoly K m).natDegree = m := by
  rw [gridPoly, Polynomial.natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_one]

theorem gridPoly_pow_natDegree (K : Type*) [Field K] (m P : ℕ) :
    ((gridPoly K m)^P).natDegree = m*P := by
  rw [Polynomial.natDegree_pow,gridPoly_natDegree,Nat.mul_comm]

theorem exists_gridPoly_pow_expansion (m P h B : ℕ) (hm : 0 < m) (hP : 0 < P)
    (hb : h < (B+1)*(m*P)) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < m*P) ∧
      X^h = ∑ j ∈ Finset.range (B+1), ((gridPoly K m)^P)^j * U j := by
  have hh : 0 < ((gridPoly K m)^P).natDegree := by
    rw [gridPoly_pow_natDegree]
    exact Nat.mul_pos hm hP
  simpa only [gridPoly_pow_natDegree] using
    exists_X_pow_expansion ((gridPoly K m)^P) hh h B (by simpa only [gridPoly_pow_natDegree] using hb)

theorem exists_eval_X_pow_expansion {R : Type*} [CommRing R] [Algebra K R]
    (x : R) (F : Polynomial K) (hF : 0 < F.natDegree)
    (h B : ℕ) (hb : h < (B+1)*F.natDegree) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < F.natDegree) ∧
      x^h = ∑ j ∈ Finset.range (B+1), (Polynomial.aeval x F)^j * Polynomial.aeval x (U j) := by
  obtain ⟨U,hU,he⟩ := exists_X_pow_expansion F hF h B hb
  refine ⟨U,hU,?_⟩
  simpa only [map_sum,map_mul,map_pow,Polynomial.aeval_X] using (congrArg (Polynomial.aeval x) he)

theorem exists_eval_gridPoly_pow_expansion {R : Type*} [CommRing R] [Algebra K R]
    (x : R) (m P h B : ℕ) (hm : 0 < m) (hP : 0 < P)
    (hb : h < (B+1)*(m*P)) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < m*P) ∧
      x^h = ∑ j ∈ Finset.range (B+1),
        ((∏ l : Fin m, (x - algebraMap K R (l.val:K)))^P)^j * Polynomial.aeval x (U j) := by
  obtain ⟨U,hU,he⟩ := exists_gridPoly_pow_expansion (K := K) m P h B hm hP hb
  refine ⟨U,hU,?_⟩
  simpa only [gridPoly,map_sum,map_prod,map_sub,map_mul,map_pow,
    Polynomial.aeval_X,Polynomial.aeval_C] using (congrArg (Polynomial.aeval x) he)

end Singmaster
