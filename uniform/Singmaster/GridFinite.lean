import Singmaster.Grid
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false

noncomputable section
namespace Singmaster
open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private def retractCoeff : E →ₗ[K] K := (Algebra.linearMap K E).leftInverse

private theorem retractCoeff_map (a : K) :
    retractCoeff (algebraMap K E a) = a := by
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K E))) a

private def retractPoly {σ : Type*} : MvPolynomial σ E →+ MvPolynomial σ K :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (retractCoeff (K := K) (E := E)).toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private theorem retractPoly_coeff {σ : Type*} (F : MvPolynomial σ E) (a : σ →₀ ℕ) :
    (retractPoly F : MvPolynomial σ K).coeff a = retractCoeff (F.coeff a) := rfl

private theorem retractPoly_map {σ : Type*} (F : MvPolynomial σ K) :
    retractPoly (MvPolynomial.map (algebraMap K E) F) = F := by
  apply MvPolynomial.ext
  intro a
  rw [retractPoly_coeff,coeff_map,retractCoeff_map]

private theorem retractPoly_mul_map {σ : Type*} (F : MvPolynomial σ E) (G : MvPolynomial σ K) :
    retractPoly (F * MvPolynomial.map (algebraMap K E) G) = retractPoly F * G := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [retractPoly_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map,retractPoly_coeff,mul_comm (F.coeff i.1),← Algebra.smul_def,map_smul]
  exact mul_comm _ _

private theorem map_gridFactor (i : Fin 2) (n : ℕ) :
    MvPolynomial.map (algebraMap K E) (gridFactor K i n) = gridFactor E i n := by
  simp only [gridFactor,map_prod,map_sub,MvPolynomial.map_X,map_natCast]

private theorem map_shift₂ (x y : K) (B : MvPolynomial (Fin 2) K) :
    MvPolynomial.map (algebraMap K E) (shift₂ x y B) =
      shift₂ (algebraMap K E x) (algebraMap K E y) (MvPolynomial.map (algebraMap K E) B) := by
  let H : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) E := MvPolynomial.map (algebraMap K E)
  have he : H.comp (shift₂ x y).toRingEquiv.toRingHom =
      (shift₂ (algebraMap K E x) (algebraMap K E y)).toRingEquiv.toRingHom.comp H := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [H]
    · intro i
      fin_cases i <;> simp [H]
  exact DFunLike.congr_fun he B

private theorem map_gridShifts (m n : ℕ) (B : MvPolynomial (Fin 2) K)
    (i : Fin (3*m) × Fin (3*n)) :
    MvPolynomial.map (algebraMap K E) (gridShifts m n B i) =
      gridShifts m n (MvPolynomial.map (algebraMap K E) B) i := by
  simp [gridShifts,map_shift₂]

private theorem map_box {m n : ℕ} {B : MvPolynomial (Fin 2) K} (hB : B ∈ box K m n) :
    MvPolynomial.map (algebraMap K E) B ∈ box E m n := by
  obtain ⟨hx,hy⟩ := mem_box_iff.mp hB
  exact mem_box_iff.mpr
    ⟨degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hx a (support_map_subset _ _ ha)),
     degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hy a (support_map_subset _ _ ha))⟩

private theorem retract_box {m n : ℕ} {B : MvPolynomial (Fin 2) E} (hB : B ∈ box E m n) :
    retractPoly B ∈ box K m n := by
  obtain ⟨hx,hy⟩ := mem_box_iff.mp hB
  have hs : (retractPoly B : MvPolynomial (Fin 2) K).support ⊆ B.support := by
    intro a ha
    apply mem_support_iff.mpr
    intro hzero
    exact mem_support_iff.mp ha (by rw [retractPoly_coeff,hzero,map_zero])
  exact mem_box_iff.mpr
    ⟨degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hx a (hs ha)),
     degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hy a (hs ha))⟩

/-- Descent along a field extension preserves the rectangular bounds and
all coefficients of the ordinary certificate. -/
theorem Certificate.descend {m n A M : ℕ} {V B : MvPolynomial (Fin 2) K}
    (h : Certificate m n A M (MvPolynomial.map (algebraMap K E) V)
      (MvPolynomial.map (algebraMap K E) B)) : Certificate m n A M V B := by
  obtain ⟨U,Z,hU,hZ,he⟩ := h
  refine ⟨fun i => retractPoly (U i), fun j => retractPoly (Z j),
    fun i => retract_box (hU i), fun j hj => retract_box (hZ j hj), ?_⟩
  have h' := congrArg (retractPoly (K:=K) (E:=E)) he
  rw [retractPoly_map,map_add,map_sum,map_sum] at h'
  rw [h']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← map_gridShifts, retractPoly_mul_map]
  · apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm _ (Z j), ← map_gridFactor (K:=K) (E:=E), ← map_gridFactor (K:=K) (E:=E), ← map_pow, ← map_pow, ← map_mul,
      retractPoly_mul_map, mul_comm]

/-- The universal certificate holds over every field of the stated characteristic,
without increasing the finite-field size hypothesis. -/
theorem universal_certificate_finite {m n A : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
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
    universal_certificate p ha hm hmn hp B' hB' (map_box hbox) M
  apply Certificate.descend (E := E)
  rw [map_multiplier]
  exact hh

theorem universal_grid_finite
    {w t a b k l A m n D : ℕ}
    (h : Conflict w t (a,k) (b,l)) (ha : 0 < A)
    (hm : 2*A < m) (hmn : m ≤ n) (hn : n ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w) :
    ∃ V : MvPolynomial (Fin 2) ℤ,
      (V.degreeOf 0 ≤ cost A*m ∧ V.degreeOf 1 ≤ cost A*n) ∧
      (∀ M : ℕ, 2*cost A < M → WeightedMargin m n M V) ∧
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        eval (fun i : Fin 2 => if i=0 then (a:ℤ)+u else (b:ℤ)+v) V ≠ 0) ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p],
      10*n^2 < p → A*(a+b+4*(D*l)) < p →
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        MvPolynomial.map (Int.castRingHom K) V ∉ pointIdeal ((a:K)+u) ((b:K)+v)) ∧
      ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K (A*m) (A*n) →
        ∀ M : ℕ, Certificate m n A M (MvPolynomial.map (Int.castRingHom K) V) B := by
  refine ⟨multiplier ℤ m n A,multiplier_integral_degree m n A,
    fun _ hM => multiplier_margin hM,
    fun _ _ hu hv => multiplier_eval_int_ne_zero h ha hmn hn hu hv hw,?_⟩
  intro p _ K _ _ hp hp'
  rw [map_multiplier]
  exact ⟨fun _ _ hu hv => multiplier_not_mem_pointIdeal h ha hmn hn hu hv hw hp',
    fun B hB hbox M => universal_certificate_finite p ha hm hmn hp B hB hbox M⟩

end Singmaster
