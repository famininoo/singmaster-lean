import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.CharP.Lemmas

set_option autoImplicit false

namespace Singmaster
open MvPolynomial

variable {K : Type*} [Field K]

private noncomputable def shiftHom (u v : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun i => X i + C (if i = 0 then u else v))

private theorem shiftHom_X (u v : K) (i : Fin 2) :
    shiftHom u v (X i) = X i + C (if i = 0 then u else v) := by
  simp [shiftHom]

private theorem shiftHom_C (u v a : K) : shiftHom u v (C a) = C a := by
  simp [shiftHom, algebraMap_eq]

private theorem shiftHom_add (x y u v : K) :
    (shiftHom x y).comp (shiftHom u v) = shiftHom (x+u) (y+v) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, shiftHom_X, map_add, shiftHom_C]
  split <;> simp [add_assoc, map_add, *]

private theorem shiftHom_zero : shiftHom (0 : K) 0 = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [shiftHom_X]

/-- Translate the two variables independently by constants. -/
noncomputable def shift₂ (u v : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (shiftHom u v) (shiftHom (-u) (-v))
    (by rw [shiftHom_add]; simpa using (shiftHom_zero (K := K)))
    (by rw [shiftHom_add]; simpa using (shiftHom_zero (K := K)))

private theorem shift₂_X (u v : K) (i : Fin 2) :
    shift₂ u v (X i) = X i + C (if i = 0 then u else v) :=
  shiftHom_X u v i

@[simp] theorem shift₂_X_zero (u v : K) : shift₂ u v (X 0) = X 0 + C u := by
  simp [shift₂_X]

@[simp] theorem shift₂_X_one (u v : K) : shift₂ u v (X 1) = X 1 + C v := by
  simp [shift₂_X]

@[simp] theorem shift₂_C (u v c : K) : shift₂ u v (C c) = C c :=
  shiftHom_C u v c

theorem shift₂_add (x y u v : K) (P : MvPolynomial (Fin 2) K) :
    shift₂ x y (shift₂ u v P) = shift₂ (x+u) (y+v) P :=
  DFunLike.congr_fun (shiftHom_add x y u v) P

@[simp] theorem shift₂_zero : shift₂ (0 : K) 0 = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro P
  exact DFunLike.congr_fun shiftHom_zero P

@[simp] theorem shift₂_symm (u v : K) : (shift₂ u v).symm = shift₂ (-u) (-v) := by
  apply AlgEquiv.ext
  intro P
  rfl

private theorem shift₂_degreeOf_le (u v : K) (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (shift₂ u v P).degreeOf i ≤ P.degreeOf i := by
  classical
  have hp : shift₂ u v P = ∑ s ∈ P.support, shift₂ u v (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hp]
  refine (degreeOf_sum_le _ _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  have ht : (shift₂ u v (monomial s (P.coeff s))).degreeOf i ≤ s i := by
    rw [monomial_eq, map_mul, shift₂_C, Finsupp.prod, map_prod]
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    calc
      _ ≤ ∑ j ∈ s.support, (if i = j then s j else 0) := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_pow]
        refine (degreeOf_pow_le _ _ _).trans ?_
        have hh := (degreeOf_add_le i (X j : MvPolynomial (Fin 2) K)
          (C (if j = 0 then u else v)))
        rw [degreeOf_C, max_zero, degreeOf_X] at hh
        rw [shift₂_X]
        exact (Nat.mul_le_mul_left (s j) hh).trans (by split <;> simp_all)
      _ = s i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · intro hi
          simp [Finsupp.notMem_support_iff.mp hi]
  exact ht.trans (by rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun z => z i) hs)

theorem shift₂_degreeOf (u v : K) (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (shift₂ u v P).degreeOf i = P.degreeOf i := by
  apply le_antisymm (shift₂_degreeOf_le u v P i)
  have h := shift₂_degreeOf_le (-u) (-v) (shift₂ u v P) i
  simpa [shift₂_add] using h

private theorem unit_eq_C (U : (MvPolynomial (Fin 2) K)ˣ) :
    (U : MvPolynomial (Fin 2) K) = C ((U : MvPolynomial (Fin 2) K).coeff 0) := by
  classical
  let P := (U : MvPolynomial (Fin 2) K)
  have hdeg (i : Fin 2) : P.degreeOf i = 0 := by
    have h := degreeOf_mul_eq (n := i) U.ne_zero (U⁻¹).ne_zero
    rw [Units.mul_inv, degreeOf_one] at h
    change 0 = P.degreeOf i + _ at h
    omega
  change P = C (P.coeff 0)
  apply MvPolynomial.ext
  intro s
  rw [coeff_C]
  split
  · rename_i hs
    simp [hs]
  · rename_i hs
    by_contra hn
    have hmem : s ∈ P.support := mem_support_iff.mpr hn
    apply hs
    ext i
    have hle : s i ≤ P.degreeOf i := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun z => z i) hmem
    exact (Nat.eq_zero_of_le_zero (by simpa only [hdeg i] using hle)).symm

/-- In characteristic (p), a nonzero polynomial associated to its translate is fixed. -/
theorem shift₂_eq_of_associated (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v : K) (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (h : Associated (shift₂ u v P) P) : shift₂ u v P = P := by
  obtain ⟨U, hU⟩ := h.symm
  let c := (U : MvPolynomial (Fin 2) K).coeff 0
  have htrans : shift₂ u v P = P * C c := by
    rw [← hU, unit_eq_C U]
  have hiter (n : ℕ) : shift₂ (n • u) (n • v) P = P * C (c^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ← shift₂_add, htrans, map_mul, shift₂_C, ih]
      rw [mul_assoc, ← map_mul, pow_succ]
  have hp : shift₂ (p • u) (p • v) P = P * C (c^p) := hiter p
  rw [nsmul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, zero_mul,
    shift₂_zero] at hp
  change P = P * C (c^p) at hp
  have hcp : c^p = 1 := by
    have he : P * C (c^p) = P * C 1 := by simpa using hp.symm
    exact C_injective (Fin 2) K (mul_left_cancel₀ hP he)
  have hz : (c-1)^p = 0 := by rw [sub_pow_char, hcp, one_pow, sub_self]
  have hc : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  simpa [hc] using htrans

end Singmaster
