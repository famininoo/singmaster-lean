import Singmaster.GridIdeal
import Singmaster.Bidegree

set_option autoImplicit false

namespace Singmaster
open MvPolynomial

private theorem grid_linear_degree (K : Type*) [Field K] (i : Fin 2) (a : K) :
    (X i - C a).degreeOf i = 1 := by
  rw [sub_eq_add_neg, ← map_neg]
  exact (degreeOf_add_eq_of_degreeOf_lt (q := C (-a))
    (p := (X i : MvPolynomial (Fin 2) K)) (i := i) (by simp)).trans (by simp)

theorem gridFactor_ne_zero (K : Type*) [Field K] (i : Fin 2) (m : ℕ) :
    gridFactor K i m ≠ 0 := by
  rw [gridFactor]
  apply Finset.prod_ne_zero_iff.mpr
  intro r _ h
  have hh := grid_linear_degree K i (r : K)
  rw [h, degreeOf_zero] at hh
  omega

theorem gridFactor_degree_self (K : Type*) [Field K] (i : Fin 2) (m : ℕ) :
    (gridFactor K i m).degreeOf i = m := by
  rw [gridFactor, degreeOf_prod_eq _ _]
  · simp only [grid_linear_degree, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  · intro r _ h
    have hh := grid_linear_degree K i (r : K)
    rw [h, degreeOf_zero] at hh
    omega

theorem gridFactor_degree_other (K : Type*) [Field K] (i j : Fin 2) (m : ℕ)
    (hij : i ≠ j) : (gridFactor K i m).degreeOf j = 0 := by
  rw [gridFactor]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_prod_le _ _ _).trans ?_
  have h (r : ℕ) : (X i - C (r : K)).degreeOf j = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_sub_le _ _ _).trans (by simp only [degreeOf_X_of_ne hij.symm, degreeOf_C, max_self, le_refl])
  simp only [h, Finset.sum_const_zero, le_refl]



private theorem finOne_constant {K : Type*} [Field K] (A : MvPolynomial (Fin 1) K)
    (h : A.degreeOf 0 = 0) : A = C (A.coeff 0) := by
  classical
  apply totalDegree_eq_zero_iff_eq_C.mp
  apply Nat.eq_zero_of_le_zero
  rw [totalDegree]
  apply Finset.sup_le
  intro s hs
  have h0 := degreeOf_le_iff.mp h.le s hs
  have he : s = 0 := by
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact Nat.eq_zero_of_le_zero h0
  simp [he]

private theorem finSucc_rename (K : Type*) [Field K] (A : MvPolynomial (Fin 1) K) :
    finSuccEquiv K 1 (rename Fin.succ A) = Polynomial.C A := by
  have h : (finSuccEquiv K 1).toAlgHom.comp (rename Fin.succ) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 1) K)
        (Polynomial (MvPolynomial (Fin 1) K))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [finSuccEquiv_X_succ, Polynomial.algebraMap_eq]
  exact DFunLike.congr_fun h A

private theorem axis_division_zero {K : Type*} [Field K]
    (F P : MvPolynomial (Fin 2) K) (hF0 : F ≠ 0) (hF : F.degreeOf 1 = 0) :
    ∃ Q R, P = F * Q + R ∧ (R = 0 ∨ R.degreeOf 0 < F.degreeOf 0) ∧
      R.degreeOf 1 ≤ P.degreeOf 1 := by
  classical
  let E := finSuccEquiv K 1
  let A := E F
  have hA : A ≠ 0 := by
    exact fun h => hF0 (E.injective (h.trans E.map_zero.symm))
  let a := A.leadingCoeff.coeff 0
  have hAc : A.leadingCoeff = C a := by
    apply finOne_constant
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_coeff_finSuccEquiv F 0 A.natDegree).trans (show F.degreeOf (Fin.succ (0 : Fin 1)) ≤ 0 from hF.le)
  have ha : a ≠ 0 := by
    intro hz
    exact Polynomial.leadingCoeff_ne_zero.mpr hA (hAc.trans (by simp [hz]))
  let goal (P : MvPolynomial (Fin 2) K) :=
    ∃ Q R, P = F * Q + R ∧ (R = 0 ∨ R.degreeOf 0 < F.degreeOf 0) ∧
      R.degreeOf 1 ≤ P.degreeOf 1
  suffices hall : ∀ P, goal P from hall P
  intro P
  induction P using (measure (degreeOf (0 : Fin 2))).wf.induction with
  | h P ih =>
    by_cases hp : P = 0
    · exact ⟨0,0,by simp [hp],Or.inl rfl,by simp [hp]⟩
    by_cases hlt : P.degreeOf 0 < F.degreeOf 0
    · exact ⟨0,P,by simp,Or.inr hlt,le_rfl⟩
    let U := E P
    have hU : U ≠ 0 := by exact fun h => hp (E.injective (h.trans E.map_zero.symm))
    let d := U.natDegree - A.natDegree
    have hd : A.natDegree + d = U.natDegree := by
      have h : A.natDegree ≤ U.natDegree := by
        simpa only [A,U,E,natDegree_finSuccEquiv] using Nat.le_of_not_gt hlt
      dsimp [d]
      omega
    let c := C a⁻¹ * U.leadingCoeff
    have hc : c ≠ 0 := mul_ne_zero (by simpa using inv_ne_zero ha)
      (Polynomial.leadingCoeff_ne_zero.mpr hU)
    let M : MvPolynomial (Fin 2) K := rename Fin.succ c * X 0 ^ d
    have hM : E M = Polynomial.C c * Polynomial.X ^ d := by
      simp only [E,M,map_mul,map_pow,finSucc_rename,finSuccEquiv_X_zero]
    have he : (E (F*M)).natDegree = U.natDegree := by
      rw [map_mul, hM, Polynomial.natDegree_mul hA
        (mul_ne_zero (by simpa using hc) (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul (by simpa using hc) (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_C, zero_add]
      exact hd
    have hlc : (E (F*M)).leadingCoeff = U.leadingCoeff := by
      rw [map_mul, hM, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow, mul_one]
      change A.leadingCoeff * c = _
      rw [hAc, show c = C a⁻¹ * U.leadingCoeff from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ ha, map_one, one_mul]
    let P' := P - F*M
    have hdec : (E P').degree < (U.natDegree : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      change (E (P - F*M)).coeff n = 0
      rw [map_sub, Polynomial.coeff_sub]
      change U.coeff n - (E (F*M)).coeff n = 0
      rcases eq_or_lt_of_le hn with hh | hh
      · rw [← hh, Polynomial.coeff_natDegree, ← he, Polynomial.coeff_natDegree, hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hh,
          Polynomial.coeff_eq_zero_of_natDegree_lt (he ▸ hh), sub_self]
    have hMdeg : M.degreeOf 1 ≤ P.degreeOf 1 := by
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_X_pow_of_ne (i := (1 : Fin 2)) (j := 0) d (by decide), add_zero]
      change degreeOf (Fin.succ (0 : Fin 1)) (rename Fin.succ c) ≤ _
      rw [degreeOf_rename_of_injective (Fin.succ_injective 1)]
      refine (degreeOf_C_mul_le _ _ _).trans ?_
      exact degreeOf_coeff_finSuccEquiv P 0 U.natDegree
    have hP'deg : P'.degreeOf 1 ≤ P.degreeOf 1 := by
      refine (degreeOf_sub_le _ _ _).trans (max_le le_rfl ?_)
      exact (degreeOf_mul_le _ _ _).trans (by simpa [hF] using hMdeg)
    by_cases hP' : P' = 0
    · exact ⟨M,0, by simpa [P', sub_eq_zero] using hP', Or.inl rfl, by simp⟩
    have hP'0 : E P' ≠ 0 := fun h => hP' (E.injective (h.trans E.map_zero.symm))
    have hdec' : P'.degreeOf 0 < P.degreeOf 0 := by
      have hh := (Polynomial.degree_eq_natDegree hP'0).symm
      rw [← hh] at hdec
      have hd' : (E P').natDegree < U.natDegree := by exact_mod_cast hdec
      simpa only [E,U,natDegree_finSuccEquiv] using hd'
    obtain ⟨Q,R,hh,hr,hbound⟩ := ih P' hdec'
    refine ⟨M+Q,R,?_,hr,hbound.trans hP'deg⟩
    rw [mul_add, add_assoc, ← hh]
    dsimp [P']
    abel

theorem axis_division {K : Type*} [Field K] (i j : Fin 2) (hij : i ≠ j)
    (F P : MvPolynomial (Fin 2) K) (hF0 : F ≠ 0) (hF : F.degreeOf j = 0) :
    ∃ Q R, P = F * Q + R ∧ (R = 0 ∨ R.degreeOf i < F.degreeOf i) ∧
      R.degreeOf j ≤ P.degreeOf j := by
  let e := Equiv.swap i (0 : Fin 2)
  let E := renameEquiv K e
  have hi : e i = 0 := Equiv.swap_apply_left _ _
  have hj : e j = 1 := by
    have hne : e j ≠ (0 : Fin 2) := fun h => hij (e.injective (hi.trans h.symm))
    apply Fin.ext
    have hlt := (e j).isLt
    have h' : (e j).val ≠ 0 := fun h => hne (Fin.ext h)
    change (e j).val = 1
    omega
  have hdeg (A : MvPolynomial (Fin 2) K) (z : Fin 2) : (E A).degreeOf (e z) = A.degreeOf z :=
    degreeOf_rename_of_injective e.injective z
  have hF1 : (E F).degreeOf 1 = 0 := by rw [← hj,hdeg,hF]
  have hFE : E F ≠ 0 := fun h => hF0 (E.injective (h.trans E.map_zero.symm))
  obtain ⟨Q,R,he,hr,hd⟩ := axis_division_zero (E F) (E P) hFE hF1
  refine ⟨E.symm Q,E.symm R,?_,?_,?_⟩
  · have h := congrArg E.symm he
    simpa only [AlgEquiv.symm_apply_apply, map_add, map_mul] using h
  · rcases hr with rfl | hh
    · exact Or.inl E.symm.map_zero
    · have he' := hdeg (E.symm R) i
      rw [hi,E.apply_symm_apply] at he'
      rw [← he',← hdeg F i,hi]
      exact Or.inr hh
  · have he' := hdeg (E.symm R) j
    rw [hj,E.apply_symm_apply] at he'
    rw [← he',← hdeg P j,hj]
    exact hd

end Singmaster
