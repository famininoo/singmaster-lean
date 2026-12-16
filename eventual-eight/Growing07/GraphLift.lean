import Growing07.GraphFrame

/-!
Good channels have lift support in the aperture, all channels have lift
support in the ambient box. The two-case lift follows ABC/Decoder/PacketConstruct
in OpenAI/math (Apache-2.0; see OAI-LICENSE.txt), adapted to the present group.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
open scoped Classical Matrix
variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable {S T : Finset (Slot σ s →₀ ℕ)}

theorem actionMat_tests (g : G σ s (W p s K)) (h : T ⊆ S) :
    actionMat S S g * (tests S T K)ᵀ = actionMat S T g := by
  rw [←Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i j
  rw [tests_mul h]
  rfl

omit [NeZero s] [Fintype σ] in
theorem tests_apply (h : T ⊆ S) (i : ↥T) (j : ↥S) :
    tests S T K i j = if (⟨i.val,h i.property⟩ : ↥S) = j then 1 else 0 := by
  exact if_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ rfl rfl

variable [CharP K p]

theorem lift_frame (g : G σ s (W p s K)) (h : T ⊆ S)
    (P : Matrix (↥S) (↥T) K) :
    ∃ Q : Matrix (↥S) (↥T) K, P = actionMat S S g * Q ∧
      (P = frame S T g → ∀ v : ↥S, v.val ∉ T → ∀ b, Q v b = 0) := by
  by_cases he : P = frame S T g
  · refine ⟨(tests S T K)ᵀ * (actionMat T T g)⁻¹,?_,?_⟩
    · rw [←Matrix.mul_assoc,actionMat_tests g h,he,frame]
    · intro _ v hv b
      have hz (i : ↥T) : (tests S T K)ᵀ v i = 0 := by
        have hne : i.val ≠ v.val := fun e => hv (e ▸ i.property)
        simp only [tests,Matrix.transpose_apply,Matrix.of_apply,ite_eq_right hne]
      simp only [Matrix.mul_apply,hz,zero_mul,Finset.sum_const_zero]
  · refine ⟨(actionMat S S g)⁻¹ * P,?_,fun e => (he e).elim⟩
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv,Matrix.one_mul]
    rw [det_actionMat]
    exact isUnit_one

end Singmaster.Growing.Graph
