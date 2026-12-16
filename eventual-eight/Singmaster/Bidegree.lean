import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Module MvPolynomial
namespace Singmaster

/-!
Rectangular filtrations on the affine polynomial ring. All bounds include
the bidegree on their boundary. We compute the intersection of filtered
principal ideals directly, without introducing homogenizing variables.
-/

def boxIndices (u v : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {s | s 0 ≤ u ∧ s 1 ≤ v}

noncomputable def boxEquiv (u v : ℕ) : boxIndices u v ≃ Fin (u+1) × Fin (v+1) where
  toFun s := (⟨s.val 0,Nat.lt_succ_of_le s.property.1⟩,
    ⟨s.val 1,Nat.lt_succ_of_le s.property.2⟩)
  invFun p := ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin 2 =>
    if i = 0 then p.1.val else p.2.val), by
      simp only [boxIndices, Set.mem_ofPred_eq, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact ⟨by simpa using (Nat.le_of_lt_succ p.1.isLt),
        by simpa using (Nat.le_of_lt_succ p.2.isLt)⟩⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp

variable (K : Type*) [Field K]

noncomputable def box (u v : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  restrictSupport K (boxIndices u v)

noncomputable def boxBasis (u v : ℕ) : Basis (Fin (u+1) × Fin (v+1)) K (box K u v) :=
  (basisRestrictSupport K (boxIndices u v)).reindex (boxEquiv u v)

instance finite_box (u v : ℕ) : Module.Finite K (box K u v) :=
  Module.Finite.of_basis (boxBasis K u v)

theorem finrank_box (u v : ℕ) : finrank K (box K u v) = (u+1)*(v+1) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using finrank_eq_card_basis (boxBasis K u v)

variable {K}

theorem mem_box_iff {P : MvPolynomial (Fin 2) K} {u v : ℕ} :
    P ∈ box K u v ↔ P.degreeOf 0 ≤ u ∧ P.degreeOf 1 ≤ v := by
  rw [box, mem_restrictSupport_iff, degreeOf_le_iff, degreeOf_le_iff]
  exact ⟨fun h => ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩,
    fun h s hs => ⟨h.1 s hs,h.2 s hs⟩⟩

theorem box_mono {u v r s : ℕ} (hu : u ≤ r) (hv : v ≤ s) :
    box K u v ≤ box K r s := by
  intro P hp
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hp
  exact mem_box_iff.mpr ⟨h₁.trans hu,h₂.trans hv⟩

theorem box_mul {u v r s : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hp : P ∈ box K u v) (hq : Q ∈ box K r s) :
    P * Q ∈ box K (u+r) (v+s) := by
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hp
  obtain ⟨h₃,h₄⟩ := mem_box_iff.mp hq
  exact mem_box_iff.mpr ⟨(degreeOf_mul_le _ _ _).trans (Nat.add_le_add h₁ h₃),
    (degreeOf_mul_le _ _ _).trans (Nat.add_le_add h₂ h₄)⟩

theorem box_of_mul_mem {u v : ℕ} {P Q : MvPolynomial (Fin 2) K} (hp : P ≠ 0)
    (h : P*Q ∈ box K (P.degreeOf 0+u) (P.degreeOf 1+v)) :
    Q ∈ box K u v := by
  by_cases hq : Q = 0
  · rw [hq]; exact Submodule.zero_mem _
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp h
  rw [degreeOf_mul_eq hp hq] at h₁ h₂
  exact mem_box_iff.mpr ⟨Nat.le_of_add_le_add_left h₁, Nat.le_of_add_le_add_left h₂⟩

theorem box_of_dvd {u v : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hq : Q ≠ 0) (hd : P ∣ Q) (h : Q ∈ box K u v) : P ∈ box K u v := by
  obtain ⟨R,rfl⟩ := hd
  have ⟨hp,hr⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp h
  rw [degreeOf_mul_eq hp hr] at h₁ h₂
  exact mem_box_iff.mpr ⟨by omega,by omega⟩

noncomputable def multiples (P : MvPolynomial (Fin 2) K) (u v : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  (box K u v).map (LinearMap.mulLeft K P)

instance finite_multiples (P : MvPolynomial (Fin 2) K) (u v : ℕ) :
    Module.Finite K (multiples P u v) :=
  Module.Finite.map _ _

theorem mem_multiples_iff {P H : MvPolynomial (Fin 2) K} {u v : ℕ} :
    H ∈ multiples P u v ↔ ∃ R ∈ box K u v, P*R = H :=
  Submodule.mem_map

theorem finrank_multiples {P : MvPolynomial (Fin 2) K} (hp : P ≠ 0) (u v : ℕ) :
    finrank K (multiples P u v) = (u+1)*(v+1) := by
  have hi : Function.Injective (LinearMap.mulLeft K P) := fun _ _ he => mul_left_cancel₀ hp he
  exact (Submodule.equivMapOfInjective _ hi (box K u v)).finrank_eq.symm.trans
    (finrank_box K u v)

theorem multiples_le_box (P : MvPolynomial (Fin 2) K) (u v : ℕ) :
    multiples P u v ≤ box K (P.degreeOf 0+u) (P.degreeOf 1+v) := by
  intro H h
  obtain ⟨R,hR,rfl⟩ := mem_multiples_iff.mp h
  exact box_mul (mem_box_iff.mpr ⟨le_rfl,le_rfl⟩) hR

end Singmaster
