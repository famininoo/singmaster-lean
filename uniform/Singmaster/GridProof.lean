import Singmaster.Multiplier
import Singmaster.Bezout
import Singmaster.ShiftLift
import Singmaster.LocalDivide
import Singmaster.IdealLift

set_option autoImplicit false

open Module MvPolynomial
namespace Singmaster
variable {K : Type*} [Field K]

/-!
# Universal multiplier: assembly of the local and global ideal computations

The translated denominator can be tested for common factors *after* the
chosen translation. This lets every line be treated at the actual grid
point, without introducing coordinates on a local ring.
-/

theorem shift₂_box {u v : ℕ} (x y : K) {B : MvPolynomial (Fin 2) K}
    (h : B ∈ box K u v) : shift₂ x y B ∈ box K u v := by
  rw [mem_box_iff,shift₂_degreeOf,shift₂_degreeOf]
  exact mem_box_iff.mp h

theorem local_common_divisibility {m n A : ℕ} {D B : MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (hD : ∀ i : Fin m × Fin n, D ∣ shift₂ (i.1.val:K) (i.2.val:K) B)
    (r : Fin m × Fin n) (R : MvPolynomial (Fin 2) K) (hirr : Irreducible R)
    (hz : R ∈ pointIdeal (r.1.val:K) (r.2.val:K))
    (e : ℕ) (he : 0 < e) (hdvd : R^e ∣ D) : R^e ∣ allLines K m n A := by
  obtain ⟨he',b,d,hbd,hassoc⟩ := common_power_line p ha hm hmn hp he hB hbox hirr
    (fun i => hdvd.trans (hD i)) _ _ hz
  let t : ℤ := b*(r.1.val:ℤ)+d*(r.2.val:ℤ)
  have ht : t ∈ normalValues m n b d :=
    Finset.mem_image.mpr ⟨(r.1.val,r.2.val),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr r.1.isLt,Finset.mem_range.mpr r.2.isLt⟩,rfl⟩
  apply hassoc.pow_pow.dvd_iff_dvd_left.mpr
  simpa only [t,Int.cast_add,Int.cast_mul,Int.cast_natCast] using
    (admissible_power_dvd K hbd ht he')

theorem multiplier_local {m n A M : ℕ} {D B : MvPolynomial (Fin 2) K}
    {G : Fin m × Fin n → MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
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
  have hlocal := local_common_divisibility p ha hm hmn hp hQT
    (shift₂_box _ _ (shift₂_box _ _ hbox)) hQD r
  have hW := Ideal.pow_mem_pow (gridFactor_mem_pointIdeal r.1 (r.2.val:K)) (truncOrder A)
  have hmem := mul_mem_span_mul_sup_pow_of_local_divisibility _ J
    (pointIdeal_isMaximal _ _) hD hlocal hW hJ'
  exact (sup_le_sup_right hspan _) hmem

set_option maxHeartbeats 500000 in
theorem multiplier_membership [Infinite K] {m n A : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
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
  exact multiplier_local p ha hm hmn hp hB hbox hG z r (hz M)

/-- An explicit bounded-degree certificate for every nonzero input in the
given rectangle. No genericity is required of the input polynomial. -/
theorem universal_certificate [Infinite K] {m n A : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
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
    (multiplier_membership p ha hm hmn hp B hB hbox M)

end Singmaster
