import OAI.NumberTheory.ABC.Witt.Weight
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]

theorem det_eq_one_of_weight_triangular (d : α → ℝ) (A : Matrix α α K)
    (hd : ∀ i, A i i = 1) (hz : ∀ i j, i ≠ j → d i ≤ d j → A i j = 0) :
    A.det = 1 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (Equiv.refl α)]
  · simp [hd]
  · intro e _ he
    have hx : ∃ i, e i ≠ i ∧ d (e i) ≤ d i := by
      by_contra! h
      have hle (i : α) : d i ≤ d (e i) := by
        by_cases hi : e i = i
        · simp [hi]
        · exact (h i hi).le
      have hne : ∃ i, e i ≠ i := by
        by_contra! hall
        apply he
        exact Equiv.ext hall
      obtain ⟨i, hi⟩ := hne
      have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i)
        ⟨i, Finset.mem_univ i, h i hi⟩
      rw [Equiv.sum_comp] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨i, hi, hdi⟩ := hx
    have hp : (∏ j, A (e j) j) = 0 :=
      Finset.prod_eq_zero (f := fun j => A (e j) j) (Finset.mem_univ i) (hz _ _ hi hdi)
    rw [hp, smul_zero]
  · simp

theorem mulVec_bijective_of_det_eq_one (A : Matrix α α K) (hA : A.det = 1) :
    Function.Bijective A.mulVec := by
  let h : Invertible A := A.invertibleOfIsUnitDet (hA ▸ isUnit_one)
  exact (A.toLinearEquiv' h).bijective

theorem mulVec_bijective_of_weight_triangular (d : α → ℝ) (A : Matrix α α K)
    (hd : ∀ i, A i i = 1) (hz : ∀ i j, i ≠ j → d i ≤ d j → A i j = 0) :
    Function.Bijective A.mulVec :=
  mulVec_bijective_of_det_eq_one A (det_eq_one_of_weight_triangular d A hd hz)

theorem coeffMatrix_det_eq_one {τ : Type*}
    (m : α → τ →₀ ℕ) (hm : Function.Injective m) (v : τ → ℝ)
    (F : α → MvPolynomial τ K)
    (hf : ∀ i, Deg v (Finsupp.weight v (m i)-1) (F i-monomial (m i) 1)) :
    (Matrix.of (fun i j => (F i).coeff (m j))).det = 1 := by
  classical
  have h (i j : α) (hij : Finsupp.weight v (m i) ≤ Finsupp.weight v (m j)) :
      (F i).coeff (m j) = (monomial (m i) (1:K)).coeff (m j) := by
    by_contra hne
    have hs : m j ∈ (F i-monomial (m i) 1).support := by
      apply mem_support_iff.mpr
      simp only [coeff_sub, sub_ne_zero]
      exact hne
    have hd := hf i (m j) hs
    linarith
  apply det_eq_one_of_weight_triangular (fun i => Finsupp.weight v (m i))
  · intro i
    change (F i).coeff (m i) = 1
    rw [h i i le_rfl, coeff_monomial, ite_eq_left rfl]
  · intro i j hn hd
    change (F i).coeff (m j) = 0
    rw [h i j hd, coeff_monomial, ite_eq_right (fun he => hn (hm he))]

theorem coeffMatrix_mulVec_bijective {τ : Type*}
    (m : α → τ →₀ ℕ) (hm : Function.Injective m) (v : τ → ℝ)
    (F : α → MvPolynomial τ K)
    (hf : ∀ i, Deg v (Finsupp.weight v (m i)-1) (F i-monomial (m i) 1)) :
    Function.Bijective (Matrix.of (fun i j => (F i).coeff (m j))).mulVec :=
  mulVec_bijective_of_det_eq_one _ (coeffMatrix_det_eq_one m hm v F hf)

end Singmaster.Growing.Graph
