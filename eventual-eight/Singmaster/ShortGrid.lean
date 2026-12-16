import Singmaster.ShortGridCommon

set_option autoImplicit false

open Module MvPolynomial
namespace Singmaster
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-!
# Short-axis universal grid multiplier

This is the finite-grid CRT assembly of `GridProof` and `GridFinite`
with `short_common_line` as its local factor estimate. The multiplier
and certificate formats are unchanged.
-/

private theorem short_map_box {m n : ℕ} {B : MvPolynomial (Fin 2) K} (hB : B ∈ box K m n) :
    MvPolynomial.map (algebraMap K E) B ∈ box E m n := by
  obtain ⟨hx,hy⟩ := mem_box_iff.mp hB
  exact mem_box_iff.mpr
    ⟨degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hx a (support_map_subset _ _ ha)),
     degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hy a (support_map_subset _ _ ha))⟩

theorem short_local_common_divisibility {m n A : ℕ} {D B : MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (hD : ∀ i : Fin m × Fin n, D ∣ shift₂ (i.1.val:K) (i.2.val:K) B)
    (r : Fin m × Fin n) (R : MvPolynomial (Fin 2) K) (hirr : Irreducible R)
    (hz : R ∈ pointIdeal (r.1.val:K) (r.2.val:K))
    (e : ℕ) (he : 0 < e) (hdvd : R^e ∣ D) : R^e ∣ allLines K m n A := by
  obtain ⟨he',b,d,hbd,hassoc⟩ := short_common_line p ha hm hl hmn hp he hB hbox hirr
    (fun i => hdvd.trans (hD i)) _ _ hz
  let t : ℤ := b*(r.1.val:ℤ)+d*(r.2.val:ℤ)
  have ht : t ∈ normalValues m n b d :=
    Finset.mem_image.mpr ⟨(r.1.val,r.2.val),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr r.1.isLt,Finset.mem_range.mpr r.2.isLt⟩,rfl⟩
  apply hassoc.pow_pow.dvd_iff_dvd_left.mpr
  simpa only [t,Int.cast_add,Int.cast_mul,Int.cast_natCast] using
    (admissible_power_dvd K hbd ht he')

theorem short_multiplier_local {m n A M : ℕ} {D B : MvPolynomial (Fin 2) K}
    {G : Fin m × Fin n → MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (hG : ∀ i, shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B) = D * G i)
    (z r : Fin m × Fin n)
    (hJ : (pointIdeal (z.1.val:K) (z.2.val:K))^truncOrder A ≤
      Ideal.span (Set.range G) ⊔ (pointIdeal (z.1.val:K) (z.2.val:K))^M) :
    multiplier K m n A ∈ Ideal.span (Set.range (gridShifts m n B)) ⊔
      (pointIdeal (r.1.val:K) (r.2.val:K))^M := by
  let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
  let T := shift₂ (m:K) (n:K) B
  have hT : T ≠ 0 := (map_ne_zero_iff _ (shift₂ (m:K) (n:K)).injective).mpr hB
  have hQT : Q T ≠ 0 := (map_ne_zero_iff _ Q.injective).mpr hT
  have hQD (i : Fin m × Fin n) : Q D ∣ shift₂ (i.1.val:K) (i.2.val:K) (Q T) := by
    have h := congrArg Q (hG i)
    rw [map_mul] at h
    have he : Q (shift₂ (i.1.val:K) (i.2.val:K) T) =
        shift₂ (i.1.val:K) (i.2.val:K) (Q T) := by
      simp only [Q,T,shift₂_add,add_assoc,add_left_comm,add_comm]
    exact ⟨Q (G i),he.symm.trans h⟩
  have hD : Q D ≠ 0 := fun h =>
    (map_ne_zero_iff _ (shift₂ (r.1.val:K) (r.2.val:K)).injective).mpr hQT
      (zero_dvd_iff.mp (h ▸ hQD r))
  obtain ⟨J,hJ',hspan⟩ := exists_shifted_residual_ideal hG z r hJ
  have hlocal := short_local_common_divisibility p ha hm hl hmn hp hQT
    (shift₂_box _ _ (shift₂_box _ _ hbox)) hQD r
  have hW := Ideal.pow_mem_pow (gridFactor_mem_pointIdeal r.1 (r.2.val:K)) (truncOrder A)
  have hmem := mul_mem_span_mul_sup_pow_of_local_divisibility _ J
    (pointIdeal_isMaximal _ _) hD hlocal hW hJ'
  exact (sup_le_sup_right hspan _) hmem

set_option maxHeartbeats 500000 in
theorem short_multiplier_membership [Infinite K] {m n A : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (M : ℕ) :
    multiplier K m n A ∈ Ideal.span (Set.range (gridShifts m n B)) ⊔
      (Ideal.span ({gridFactor K 0 m,gridFactor K 1 n} : Set _))^M := by
  have hnp : n ≤ p := by
    have h₁ := Nat.le_mul_of_pos_right n (show 0 < n by omega)
    rw [Nat.pow_two] at hp
    omega
  have hmp := hmn.trans hnp
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  let F : Fin m × Fin n → MvPolynomial (Fin 2) K :=
    fun i => shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B)
  have hF (i : Fin m × Fin n) : F i ≠ 0 := by
    simp [F,hB]
  have hb (i : Fin m × Fin n) : F i ∈ box K (A*m) (A*n) :=
    shift₂_box _ _ (shift₂_box _ _ hbox)
  obtain ⟨D,G,hG,hfin,hdeg⟩ := factor_and_bound _ _ F hF hb
  let I := Ideal.span (Set.range G)
  let V : Fin m × Fin n → Ideal (MvPolynomial (Fin 2) K) :=
    fun r => pointIdeal (r.1.val:K) (r.2.val:K)
  have : Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) := hfin
  have hcol : finrank K (MvPolynomial (Fin 2) K ⧸ I) ≤
      truncOrder A * Fintype.card (Fin m × Fin n) := by
    apply hdeg.trans
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,truncOrder]
    calc
      _ = 2*A^2*(m*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hpair : Pairwise fun i j => V i ⊔ V j = ⊤ :=
    grid_pointIdeals_pairwise p m n hmp hnp
  obtain ⟨z,hz⟩ := exists_truncation_bound K I V hpair (truncOrder A) hcol
  rw [←grid_pointIdeal_iInf p m n hmp hnp]
  apply crt_truncated_membership V hpair
  intro r
  exact short_multiplier_local p ha hm hl hmn hp hB hbox hG z r (hz M)

/-- An explicit bounded-degree certificate for every nonzero input in the
given rectangle. No genericity is required of the input polynomial. -/
theorem short_certificate [Infinite K] {m n A : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (M : ℕ) :
    ∃ (U : Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K)
      (Z : ℕ → MvPolynomial (Fin 2) K),
      (∀ i, U i ∈ box K (M*m) (M*n)) ∧
      (∀ j ≤ M, Z j ∈ box K ((cost A+A+M)*m) ((cost A+A+M)*n)) ∧
      multiplier K m n A = (∑ i, U i * gridShifts m n B i) +
        ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(M-j) * Z j := by
  exact exists_grid_box_ideal_lift m n A (cost A) M (gridShifts m n B) (multiplier K m n A)
    (fun _ => shift₂_box _ _ hbox) (multiplier_mem K m n A)
    (short_multiplier_membership p ha hm hl hmn hp B hB hbox M)

/-- The universal certificate holds over every field of the stated characteristic,
without increasing the finite-field size hypothesis. -/
theorem short_certificate_finite {m n A : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (M : ℕ) : Certificate m n A M (multiplier K m n A) B := by
  let E := RatFunc K
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K))
    (RatFunc.algebraMap_injective K)
  let _ : CharP E p := charP_of_injective_algebraMap' K p
  let B' := MvPolynomial.map (algebraMap K E) B
  have hB' : B' ≠ 0 := by
    intro he
    apply hB
    exact MvPolynomial.map_injective _ (RingHom.injective (algebraMap K E)) (he.trans (map_zero _).symm)
  have hh : Certificate m n A M (multiplier E m n A) B' :=
    short_certificate p ha hm hl hmn hp B' hB' (short_map_box hbox) M
  apply Certificate.descend (E := E)
  rw [map_multiplier]
  exact hh

end Singmaster

