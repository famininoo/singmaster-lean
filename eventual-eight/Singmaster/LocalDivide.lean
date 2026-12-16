import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Ideal.Operations

namespace Singmaster

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

private theorem exists_dvd_mul_outside {I : Ideal A} (hI : I.IsPrime) {D V : A}
    (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V) :
    ∃ H : A, H ∉ I ∧ D ∣ H * V := by
  classical
  by_cases hV : V = 0
  · exact ⟨1, (fun h1 => hI.ne_top ((Ideal.eq_top_iff_one I).mpr h1)), by simp [hV]⟩
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := UniqueFactorizationMonoid.normalizedFactors D
  let a := s.filter (fun r => r ∈ I)
  let b := s.filter (fun r => r ∉ I)
  have ha : ∀ r ∈ a, r ∈ s := fun _ hr => (Multiset.mem_filter.mp hr).1
  have hapos : ∀ r ∈ a, Irreducible r := fun r hr =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor r (ha r hr)
  have hb : b.prod ∉ I := by
    have hh (m : Multiset A) : (∀ r ∈ m, r ∉ I) → m.prod ∉ I := by
      induction m using Multiset.induction_on with
      | empty =>
        intro _ h1
        exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr (by simpa using h1))
      | cons q m ih =>
        rw [Multiset.prod_cons]
        intro hb' ht
        rcases hI.mem_or_mem ht with hq | hbmem
        · exact hb' q (Multiset.mem_cons_self _ _) hq
        · exact ih (fun r hr => hb' r (Multiset.mem_cons_of_mem hr)) hbmem
    exact hh b (fun _ hr => (Multiset.mem_filter.mp hr).2)
  have hadd : a + b = s := by
    exact Multiset.filter_add_not (fun r => r ∈ I) s
  have ha0 : a.prod ≠ 0 := Multiset.prod_ne_zero fun hz => (hapos 0 hz).ne_zero rfl
  have hfac : UniqueFactorizationMonoid.normalizedFactors a.prod = a := by
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq a hapos]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id a)
    intro r hr
    exact UniqueFactorizationMonoid.normalize_normalized_factor r (ha r hr)
  have had : a.prod ∣ V := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors ha0 hV,
      hfac, Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ a
    · have hir := hapos r hr
      have hn := UniqueFactorizationMonoid.normalize_normalized_factor r (ha r hr)
      have hrs : r ∈ s := ha r hr
      have hrI := (Multiset.mem_filter.mp hr).2
      have hcount : a.count r = s.count r := Multiset.count_filter_of_pos hrI
      have hd : r ^ (a.count r) ∣ D := by
        apply pow_dvd_iff_le_emultiplicity.mpr
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hir hD, hn, hcount]
      have hv := h r hir hrI (a.count r) (Multiset.count_pos.mpr hr) hd
      have hv' := pow_dvd_iff_le_emultiplicity.mp hv
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hir hV, hn] at hv'
      exact ENat.natCast_le_natCast.mp hv'
    · simp [Multiset.count_eq_zero_of_notMem hr]
  refine ⟨b.prod,hb,?_⟩
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hD
  change Associated s.prod D at hassoc
  rw [← hadd, Multiset.prod_add, mul_comm] at hassoc
  exact hassoc.dvd'.trans (mul_dvd_mul_left _ had)

/-- Factors of the denominator outside the selected maximal ideal can
be canceled to any finite order at that ideal. -/
theorem mem_span_singleton_sup_pow_of_local_divisibility (I : Ideal A) (hI : I.IsMaximal)
    {D V : A} (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V)
    (M : ℕ) : V ∈ Ideal.span ({D} : Set A) ⊔ I^M := by
  obtain ⟨H,hH,hHV⟩ := exists_dvd_mul_outside hI.isPrime hD h
  have ht : Ideal.span ({H} : Set A) ⊔ I = ⊤ := by
    by_contra hne
    have he := hI.eq_of_le hne (show I ≤ Ideal.span ({H} : Set A) ⊔ I from le_sup_right)
    apply hH
    rw [he]
    exact (show Ideal.span ({H} : Set A) ≤ Ideal.span ({H} : Set A) ⊔ I from le_sup_left)
      (Ideal.subset_span (by simp))
  have htM := Ideal.sup_pow_eq_top (n := M) ht
  have h1 : (1 : A) ∈ Ideal.span ({H} : Set A) ⊔ I^M := by rw [htM]; simp
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp h1
  have hAV : a * V ∈ Ideal.span ({D} : Set A) := by
    rw [Ideal.mem_span_singleton] at ha ⊢
    exact hHV.trans (mul_dvd_mul_right ha V)
  have hBV : b * V ∈ I^M := Ideal.mul_mem_right V _ hb
  have he : a * V + b * V = V := by rw [← add_mul, hab, one_mul]
  exact Submodule.mem_sup.mpr ⟨_,hAV,_,hBV,he⟩

/-- Multiplying by a factor of sufficiently high local order puts the
product in the desired ideal modulo the truncation. -/
theorem mul_mem_span_mul_sup_pow_of_local_divisibility (I J : Ideal A) (hI : I.IsMaximal)
    {D V W : A} (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V)
    {c M : ℕ} (hW : W ∈ I^c) (hJ : I^c ≤ J ⊔ I^M) :
    W * V ∈ Ideal.span ({D} : Set A) * J ⊔ I^M := by
  have hv := mem_span_singleton_sup_pow_of_local_divisibility I hI hD h M
  have hp := Ideal.mul_mem_mul hv (hJ hW)
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup] at hp
  have he : (Ideal.span ({D} : Set A) * J ⊔ Ideal.span ({D} : Set A) * I^M) ⊔
      (I^M * J ⊔ I^M * I^M) ≤ Ideal.span ({D} : Set A) * J ⊔ I^M :=
    sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  simpa [mul_comm V W] using he hp

end Singmaster
