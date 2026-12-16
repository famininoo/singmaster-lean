import Singmaster.Bidegree
import Singmaster.Avoidance
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith

open Module MvPolynomial
set_option autoImplicit false
namespace Singmaster

/-!
# An affine bidegree Bézout estimate

This works in the polynomial ring itself. The intersection of the two
filtered ranges consists of multiples of the product, by coprimality.
The upper bound on every filtered piece then bounds the whole quotient.
-/

variable {K : Type*} [Field K]

theorem filtered_finrank {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V)
    [Module.Finite K S] :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

theorem finite_of_exhaustion {V : Type*} [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) [∀ n, Module.Finite K (S n)]
    (hmono : Monotone S) (hex : ∀ v : V, ∃ n, v ∈ S n) (B : ℕ)
    (hB : ∀ n, finrank K (S n) ≤ B) : Module.Finite K V ∧ finrank K V ≤ B := by
  classical
  let P : ℕ → Prop := fun m => ∃ n, finrank K (S n) = m
  have hmax : P (Nat.findGreatest P B) := Nat.findGreatest_spec (hB 0) ⟨0,rfl⟩
  obtain ⟨n,hn⟩ := hmax
  have hle (m : ℕ) : finrank K (S m) ≤ finrank K (S n) := by
    rw [hn]
    exact Nat.le_findGreatest (hB m) (show P _ from ⟨m,rfl⟩)
  have hsurj : Function.Surjective (S n).subtype := by
    intro v
    obtain ⟨m,hm⟩ := hex v
    have hs : S n = S (max n m) :=
      Submodule.eq_of_le_of_finrank_le (hmono (le_max_left _ _)) (hle _)
    have hv : v ∈ S n := hs.symm ▸ (hmono (le_max_right n m) hm)
    exact ⟨⟨v,hv⟩,rfl⟩
  exact ⟨Module.Finite.of_surjective _ hsurj,
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans (hB n)⟩

variable {P Q : MvPolynomial (Fin 2) K}

theorem intersection_multiples_le (hp : P ≠ 0) (hq : Q ≠ 0)
    (hrel : IsRelPrime P Q) (u v : ℕ) :
    multiples P (Q.degreeOf 0+u) (Q.degreeOf 1+v) ⊓
      multiples Q (P.degreeOf 0+u) (P.degreeOf 1+v) ≤ multiples (P*Q) u v := by
  intro H hH
  have hbox := multiples_le_box P _ _ hH.1
  obtain ⟨R,_,hR⟩ := mem_multiples_iff.mp hH.1
  obtain ⟨S,_,hS⟩ := mem_multiples_iff.mp hH.2
  obtain ⟨T,hT⟩ := hrel.mul_dvd (show P ∣ H from ⟨R,hR.symm⟩)
    (show Q ∣ H from ⟨S,hS.symm⟩)
  refine mem_multiples_iff.mpr ⟨T,box_of_mul_mem (mul_ne_zero hp hq) ?_,hT.symm⟩
  rw [← hT,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq,add_assoc,add_assoc]
  exact hbox

theorem multiples_le_ker {I : Ideal (MvPolynomial (Fin 2) K)} (hP : P ∈ I)
    (u v : ℕ) : multiples P u v ≤ LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap := by
  intro H hH
  obtain ⟨R,_,rfl⟩ := mem_multiples_iff.mp hH
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right R hP)

set_option maxHeartbeats 500000 in
theorem filtered_bezout {I : Ideal (MvPolynomial (Fin 2) K)}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hP : P ∈ I) (hQ : Q ∈ I) (u v : ℕ) :
    finrank K ((box K (P.degreeOf 0+(Q.degreeOf 0+u))
      (P.degreeOf 1+(Q.degreeOf 1+v))).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
      P.degreeOf 0 * Q.degreeOf 1 + P.degreeOf 1 * Q.degreeOf 0 := by
  let A := multiples P (Q.degreeOf 0+u) (Q.degreeOf 1+v)
  let B := multiples Q (P.degreeOf 0+u) (P.degreeOf 1+v)
  let S := box K (P.degreeOf 0+(Q.degreeOf 0+u)) (P.degreeOf 1+(Q.degreeOf 1+v))
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hab : A ⊔ B ≤ S ⊓ LinearMap.ker f := by
    apply sup_le
    · exact le_inf (multiples_le_box P _ _) (multiples_le_ker hP _ _)
    · apply le_inf _ (multiples_le_ker hQ _ _)
      dsimp [S]
      rw [add_left_comm (P.degreeOf 0),add_left_comm (P.degreeOf 1)]
      exact multiples_le_box Q _ _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hmeet : finrank K ↥(A ⊓ B) ≤ (u+1)*(v+1) :=
    (Submodule.finrank_mono (intersection_multiples_le hp hq hrel u v)).trans_eq
      (finrank_multiples (mul_ne_zero hp hq) u v)
  have hsup := Submodule.finrank_mono hab
  have hmain := filtered_finrank f S
  have hA : finrank K A = (Q.degreeOf 0+u+1)*(Q.degreeOf 1+v+1) :=
    finrank_multiples hp _ _
  have hB : finrank K B = (P.degreeOf 0+u+1)*(P.degreeOf 1+v+1) :=
    finrank_multiples hq _ _
  have hS : finrank K S =
      (P.degreeOf 0+(Q.degreeOf 0+u)+1)*(P.degreeOf 1+(Q.degreeOf 1+v)+1) :=
    finrank_box K _ _
  change finrank K (S.map f) ≤ _
  nlinarith only [hsum,hmeet,hsup,hmain,hA,hB,hS]

theorem affine_bezout {I : Ideal (MvPolynomial (Fin 2) K)}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hP : P ∈ I) (hQ : Q ∈ I) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) ∧
    finrank K (MvPolynomial (Fin 2) K ⧸ I) ≤
      P.degreeOf 0 * Q.degreeOf 1 + P.degreeOf 1 * Q.degreeOf 0 := by
  let S (n : ℕ) := (box K (P.degreeOf 0+(Q.degreeOf 0+n))
    (P.degreeOf 1+(Q.degreeOf 1+n))).map (Ideal.Quotient.mkₐ K I).toLinearMap
  apply finite_of_exhaustion S _ _ _ (fun n => filtered_bezout hp hq hrel hP hQ n n)
  · intro m n hmn
    exact Submodule.map_mono (box_mono (by omega) (by omega))
  · intro x
    obtain ⟨H,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    refine ⟨H.degreeOf 0 + H.degreeOf 1, Submodule.mem_map.mpr ⟨H,?_,rfl⟩⟩
    exact mem_box_iff.mpr ⟨by omega,by omega⟩

/-- The residual ideal of a family without a common irreducible factor
has colength at most twice the product of the separate degrees. -/
theorem residual_colength [Infinite K] {ι : Type*} [Nonempty ι] (u v : ℕ)
    (G : ι → MvPolynomial (Fin 2) K) (hg : ∀ i, G i ≠ 0)
    (hb : ∀ i, G i ∈ box K u v)
    (hr : ∀ r, Irreducible r → ∃ i, ¬ r ∣ G i) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ∧
    finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ≤ 2*u*v := by
  let I := Ideal.span (Set.range G)
  let W := box K u v ⊓ (I.restrictScalars K)
  have hmem (i : ι) : G i ∈ W :=
    ⟨hb i, Ideal.subset_span (Set.mem_range_self i)⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Q,hQ,hq,hrel⟩ := exists_nonzero_isRelPrime_in_submodule (hg i) (hmem i)
    (by
      intro r hir _
      obtain ⟨j,hj⟩ := hr r hir
      exact ⟨G j,hmem j,hj⟩)
  have hI : G i ∈ I := (hmem i).2
  have hJ : Q ∈ I := hQ.2
  obtain ⟨hfin,hbound⟩ := affine_bezout (hg i) hq hrel hI hJ
  obtain ⟨hi₁,hi₂⟩ := mem_box_iff.mp (hb i)
  obtain ⟨hq₁,hq₂⟩ := mem_box_iff.mp hQ.1
  refine ⟨hfin,hbound.trans ?_⟩
  calc
    _ ≤ u*v + v*u := Nat.add_le_add (Nat.mul_le_mul hi₁ hq₂) (Nat.mul_le_mul hi₂ hq₁)
    _ = 2*u*v := by ring

/-- Extract a common factor and control the residual colength simultaneously. -/
theorem factor_and_bound [Infinite K] {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ℕ)
    (F : ι → MvPolynomial (Fin 2) K) (hf : ∀ i, F i ≠ 0)
    (hb : ∀ i, F i ∈ box K u v) :
    ∃ D : MvPolynomial (Fin 2) K, ∃ G : ι → MvPolynomial (Fin 2) K,
      (∀ i, F i = D * G i) ∧
      Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ∧
      finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ≤ 2*u*v := by
  obtain ⟨D,G,hG,hr⟩ := exists_common_factor_and_primitive_family F hf
  refine ⟨D,G,hG, residual_colength u v G ?_ ?_ hr⟩
  · intro i hi
    exact hf i (by rw [hG,hi,mul_zero])
  · intro i
    exact box_of_dvd (hf i) ⟨D,(hG i).trans (mul_comm _ _)⟩ (hb i)

end Singmaster
