import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Set.Finite.Lattice

namespace Singmaster

private theorem exists_avoid_submodules {K M ι : Type*} [Field K] [Infinite K]
    [AddCommGroup M] [Module K M] (W : Submodule K M)
    (U : ι → Submodule K M) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ x ∈ W, x ∉ U i) :
    ∃ x ∈ W, ∀ i ∈ s, x ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx, hxs⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, hya⟩ := h a (Finset.mem_insert_self a s)
    let B (i : ι) : Set K := {t | x + t • y ∈ U i}
    have hB : ∀ i ∈ insert a s, (B i).Finite := by
      intro i hi
      by_cases hyi : y ∈ U i
      · have hi' : i ∈ s := by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact (hya hyi).elim
          · exact hi'
        have h0 : B i = ∅ := by
          ext t
          refine ⟨fun ht => ?_, fun ht => ht.elim⟩
          have hm := (U i).sub_mem ht ((U i).smul_mem t hyi)
          rw [add_sub_cancel_right] at hm
          exact (hxs i hi' hm).elim
        simp [h0]
      · apply Set.Subsingleton.finite
        intro t ht u hu
        by_contra htu
        have H := (U i).sub_mem ht hu
        change (x + t • y) - (x + u • y) ∈ U i at H
        rw [add_sub_add_left_eq_sub, ← sub_smul] at H
        have H' := (U i).smul_mem (t-u)⁻¹ H
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr htu), one_smul] at H'
        exact hyi H'
    have hF : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), B i).Finite :=
      (Finset.finite_toSet _).biUnion hB
    obtain ⟨t, ht⟩ := hF.exists_notMem
    refine ⟨x + t • y, W.add_mem hx (W.smul_mem t hy), ?_⟩
    intro i hi hm
    exact ht (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hm⟩⟩)

section Avoidance
variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A]
    [UniqueFactorizationMonoid A]

/-- Avoid all irreducible factors of a nonzero reference element at once. -/
theorem exists_isRelPrime_in_submodule {P : A} (h0 : P ≠ 0) {W : Submodule K A}
    (h : ∀ r : A, Irreducible r → r ∣ P → ∃ q ∈ W, ¬ r ∣ q) :
    ∃ Q ∈ W, IsRelPrime P Q := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  let U (r : A) : Submodule K A := (Ideal.span ({r} : Set A)).restrictScalars K
  have hU (r q : A) : q ∈ U r ↔ r ∣ q := Ideal.mem_span_singleton
  obtain ⟨Q,hQ,havoid⟩ := exists_avoid_submodules W U s (fun r hr => by
    have hm : r ∈ UniqueFactorizationMonoid.normalizedFactors P := Multiset.mem_toFinset.mp hr
    obtain ⟨q,hq,hnot⟩ := h r (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hm)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm)
    exact ⟨q,hq,fun hu => hnot ((hU r q).mp hu)⟩)
  refine ⟨Q,hQ,(UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h0).mpr ?_⟩
  intro r hrP hrQ hr
  obtain ⟨q,hq,ha⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
    h0 hr.irreducible hrP
  exact havoid q (Multiset.mem_toFinset.mpr hq) ((hU q Q).mpr (ha.dvd'.trans hrQ))

theorem exists_nonzero_isRelPrime_in_submodule {P : A} (h0 : P ≠ 0) {W : Submodule K A}
    (hP : P ∈ W) (h : ∀ r : A, Irreducible r → r ∣ P → ∃ q ∈ W, ¬ r ∣ q) :
    ∃ Q ∈ W, Q ≠ 0 ∧ IsRelPrime P Q := by
  obtain ⟨Q,hQ,hrel⟩ := exists_isRelPrime_in_submodule h0 h
  by_cases hq : Q = 0
  · subst Q
    exact ⟨P,hP,h0,(isRelPrime_zero_right.mp hrel).isRelPrime_left⟩
  · exact ⟨Q,hQ,hq,hrel⟩
end Avoidance

/-- Splitting a finite nonempty family by its gcd leaves no common
irreducible divisor. -/
theorem exists_common_factor_and_primitive_family {A ι : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Fintype ι] [Nonempty ι] (F : ι → A)
    (hF : ∀ i, F i ≠ 0) :
    ∃ D : A, ∃ G : ι → A, (∀ i, F i = D * G i) ∧
      (∀ r, Irreducible r → ∃ i, ¬ r ∣ G i) := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let D := Finset.univ.gcd F
  have hD (i : ι) : D ∣ F i := Finset.gcd_dvd (Finset.mem_univ i)
  have hD0 : D ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ne_zero_of_dvd_ne_zero (hF i) (hD i)
  choose G hG using hD
  refine ⟨D,G,hG,?_⟩
  intro r hr
  by_contra! hall
  have hd : D * r ∣ D := by
    apply Finset.dvd_gcd_iff.mpr
    intro i _
    rw [hG i, mul_dvd_mul_iff_left hD0]
    exact hall i
  have he : D*r ∣ D*1 := by simpa using hd
  rw [mul_dvd_mul_iff_left hD0] at he
  exact hr.not_isUnit (isUnit_of_dvd_one he)

end Singmaster
