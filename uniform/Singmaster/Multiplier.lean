import Singmaster.Common
import Singmaster.AxisDivision
import Singmaster.Separation

open MvPolynomial
open scoped Classical
set_option autoImplicit false
namespace Singmaster

/-!
# One integral multiplier for every polynomial on the grid

The allowable normals are computed from the side lengths alone. The same
integer expression may be reduced into a field of any characteristic.
-/

def normalBox (A : ℕ) : Finset ℤ :=
  (Finset.range (2*A+1)).image (fun i : ℕ => (i:ℤ) - (A:ℤ))

noncomputable def normals (m n A : ℕ) : Finset (ℤ × ℤ) :=
  ((normalBox A) ×ˢ (normalBox A)).filter (fun z => Admissible m n A z.1 z.2)

theorem normalBox_mem {A : ℕ} {b : ℤ} (h : b.natAbs ≤ A) : b ∈ normalBox A := by
  refine Finset.mem_image.mpr ⟨(b+(A:ℤ)).toNat,Finset.mem_range.mpr ?_,?_⟩ <;> omega

theorem mem_normals {m n A : ℕ} {b d : ℤ} :
    (b,d) ∈ normals m n A ↔ Admissible m n A b d := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨normalBox_mem h.1,normalBox_mem h.2.1⟩,h⟩⟩

theorem normals_card_le (m n A : ℕ) :
    (normals m n A).card ≤ (2*A+1)^2 := by
  have h : (normalBox A).card ≤ 2*A+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  rw [normals,Nat.pow_two]
  exact (Finset.card_filter_le ..).trans
    ((Finset.card_product ..).trans_le (Nat.mul_le_mul h h))

def truncOrder (A : ℕ) : ℕ := 2*A^2 + 1

def cost (A : ℕ) : ℕ := truncOrder A + (2*A+1)^2 * (A*A)

noncomputable def lineBlock (R : Type*) [CommRing R] (m n A : ℕ) (b d : ℤ) :
    MvPolynomial (Fin 2) R :=
  ∏ t ∈ normalValues m n b d,
    ((C (b:R) * X 0 + C (d:R) * X 1 - C (t:R)) ^ A)

noncomputable def allLines (R : Type*) [CommRing R] (m n A : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∏ z ∈ normals m n A, lineBlock R m n A z.1 z.2

noncomputable def multiplier (R : Type*) [CommRing R] (m n A : ℕ) :
    MvPolynomial (Fin 2) R :=
  (∏ r ∈ Finset.range m, (X 0 - C (r:R))) ^ truncOrder A * allLines R m n A

theorem map_multiplier {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R)
    (m n A : ℕ) :
    MvPolynomial.map f (multiplier S m n A) = multiplier R m n A := by
  simp only [multiplier,allLines,lineBlock,map_mul,map_prod,map_pow,map_sub,map_add,
    MvPolynomial.map_X,map_natCast,map_intCast]

variable (K : Type*) [Field K]

theorem lineBlock_eq (m n A : ℕ) (b d : ℤ) :
    lineBlock K m n A b d =
      ∏ t ∈ normalValues m n b d, line₂ (b:K) (d:K) (t:K) ^ A := rfl

theorem lineBlock_mem {m n A : ℕ} {b d : ℤ} (h : Admissible m n A b d) :
    lineBlock K m n A b d ∈ box K ((A*A)*m) ((A*A)*n) := by
  rw [lineBlock_eq]
  apply mem_box_iff.mpr
  constructor
  · apply (degreeOf_prod_le ..).trans
    by_cases hb : b = 0
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0 ≤ 0 := by
        apply (degreeOf_pow_le ..).trans
        simp [line₂_degree_left,hb]
      have hh := Finset.sum_le_card_nsmul (normalValues m n b d)
        (fun t => (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0) 0 (fun t _ => hdeg t)
      exact hh.trans (by simp)
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0 ≤ A := by
        apply (degreeOf_pow_le ..).trans
        rw [line₂_degree_left]
        split <;> simp
      apply (Finset.sum_le_card_nsmul _ _ A (fun t _ => hdeg t)).trans
      rw [smul_eq_mul, Nat.mul_comm _ A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.2.2.2.1 hb)
  · apply (degreeOf_prod_le ..).trans
    by_cases hd : d = 0
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1 ≤ 0 := by
        apply (degreeOf_pow_le ..).trans
        simp [line₂_degree_right,hd]
      have hh := Finset.sum_le_card_nsmul (normalValues m n b d)
        (fun t => (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1) 0 (fun t _ => hdeg t)
      exact hh.trans (by simp)
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1 ≤ A := by
        apply (degreeOf_pow_le ..).trans
        rw [line₂_degree_right]
        split <;> simp
      apply (Finset.sum_le_card_nsmul _ _ A (fun t _ => hdeg t)).trans
      rw [smul_eq_mul, Nat.mul_comm _ A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.2.2.2.2 hd)

theorem allLines_mem (m n A : ℕ) :
    allLines K m n A ∈ box K (((2*A+1)^2*(A*A))*m) (((2*A+1)^2*(A*A))*n) := by
  have hh (z : ℤ × ℤ) (hz : z ∈ normals m n A) :=
    mem_box_iff.mp (lineBlock_mem K (mem_normals.mp hz))
  rw [allLines]
  apply mem_box_iff.mpr
  constructor
  · apply (degreeOf_prod_le ..).trans
    apply (Finset.sum_le_card_nsmul _ _ ((A*A)*m) (fun z hz => (hh z hz).1)).trans
    rw [smul_eq_mul, Nat.mul_assoc ((2*A+1)^2)]
    exact Nat.mul_le_mul_right _ (normals_card_le m n A)
  · apply (degreeOf_prod_le ..).trans
    apply (Finset.sum_le_card_nsmul _ _ ((A*A)*n) (fun z hz => (hh z hz).2)).trans
    rw [smul_eq_mul, Nat.mul_assoc ((2*A+1)^2)]
    exact Nat.mul_le_mul_right _ (normals_card_le m n A)

theorem multiplier_mem (m n A : ℕ) :
    multiplier K m n A ∈ box K (cost A*m) (cost A*n) := by
  have h : (gridFactor K 0 m) ^ truncOrder A ∈ box K (truncOrder A*m) (truncOrder A*n) := by
    apply mem_box_iff.mpr
    constructor
    · apply (degreeOf_pow_le ..).trans
      rw [gridFactor_degree_self]
    · apply (degreeOf_pow_le ..).trans
      rw [gridFactor_degree_other K 0 1 m (by decide),Nat.mul_zero]
      exact Nat.zero_le _
  rw [cost,Nat.add_mul,Nat.add_mul]
  exact box_mul h (allLines_mem K m n A)

theorem multiplier_integral_degree (m n A : ℕ) :
    (multiplier ℤ m n A).degreeOf 0 ≤ cost A*m ∧
    (multiplier ℤ m n A).degreeOf 1 ≤ cost A*n := by
  have h := mem_box_iff.mp (multiplier_mem ℚ m n A)
  rw [← map_multiplier (Int.castRingHom ℚ),degreeOf_def,degreeOf_def,
    degrees_map_of_injective _ (Int.cast_injective (α := ℚ))] at h
  rw [degreeOf_def, degreeOf_def]
  exact h

theorem admissible_power_dvd {m n A e : ℕ} {b d t : ℤ}
    (h : Admissible m n A b d) (ht : t ∈ normalValues m n b d) (he : e ≤ A) :
    line₂ (b:K) (d:K) (t:K) ^ e ∣ allLines K m n A := by
  have h₁ : line₂ (b:K) (d:K) (t:K) ^ A ∣ lineBlock K m n A b d := by
    rw [lineBlock_eq]
    exact Finset.dvd_prod_of_mem (fun t : ℤ => line₂ (b:K) (d:K) (t:K) ^ A) ht
  have h₂ := Finset.dvd_prod_of_mem (fun z : ℤ × ℤ => lineBlock K m n A z.1 z.2)
    (mem_normals.mpr h)
  rw [allLines]
  exact (pow_dvd_pow (line₂ (b:K) (d:K) (t:K)) he).trans (h₁.trans h₂)

end Singmaster
