import Singmaster.SlotRectangle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Singmaster.Bidegree

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC MvPolynomial
open scoped Classical

/-- Two families of linear coefficient constraints admit a nonzero solution
if there are more allowed monomials than listed constraints. -/
theorem exists_slot_selection {K : Type*} [Field K] {s : ℕ}
    {J : Type*} [Fintype J] (U B : Finset (Count.Exps s))
    (L₁ L₂ : J → Witt.WP (Fin 2) s K →ₗ[K] Witt.WP (Fin 2) s K)
    (hcard : Fintype.card J * (2*B.card) < U.card) :
    ∃ f : Witt.WP (Fin 2) s K, f ≠ 0 ∧ f.support ⊆ U ∧
      ∀ j b, b ∈ B → (L₁ j f).coeff b = 0 ∧ (L₂ j f).coeff b = 0 := by
  classical
  let E := restrictSupport K (↑U : Set (Count.Exps s))
  let T := J × Fin 2 × ↥B
  let N : E →ₗ[K] (T → K) := LinearMap.pi (fun z =>
    (lcoeff K z.2.2.val).comp
      (((if z.2.1 = 0 then L₁ z.1 else L₂ z.1)).comp E.subtype))
  have hE : Module.finrank K E = U.card := by
    simpa [E] using Module.finrank_eq_card_basis
      (basisRestrictSupport K (↑U : Set (Count.Exps s)))
  have hT : Module.finrank K (T → K) = Fintype.card J * (2 * B.card) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [T]
  have hker : LinearMap.ker N ≠ ⊥ := by
    intro hk
    have hd := N.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
    rw [hE,hT] at hd
    exact hcard.not_ge hd
  obtain ⟨f,hf,hf0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hf' := LinearMap.mem_ker.mp hf
  refine ⟨f.val,fun h => hf0 (Subtype.ext h),?_,?_⟩
  · exact (mem_restrictSupport_iff K).mp f.property
  · intro j b hb
    have hz₁ := congrFun hf' (j,0,⟨b,hb⟩)
    have hz₂ := congrFun hf' (j,1,⟨b,hb⟩)
    exact ⟨by simpa [N] using hz₁, by simpa [N] using hz₂⟩

/-- Instantiate the dimension bound with good source tails and two sets of
constraints on the bad-tail rectangle at each center. -/
theorem exists_slot_rectangle_selection {K : Type*} [Field K] {s : ℕ} [NeZero s]
    {J : Type*} [Fintype J] (p A a b : ℕ) (L : ℝ)
    (L₁ L₂ : J → Witt.WP (Fin 2) s K →ₗ[K] Witt.WP (Fin 2) s K)
    (hcard : Fintype.card J * (2 * ((badSlots p s (4*A) L).card * (7*A)*(7*A))) <
      ((Count.grid p s (4*A) L).card - (badSlots p s (4*A) L).card) * a * b) :
    ∃ f : Witt.WP (Fin 2) s K, f ≠ 0 ∧
      f.support ⊆ slotRect ((Count.grid p s (4*A) L) \ badSlots p s (4*A) L) a b ∧
      ∀ j m, m ∈ slotRect (badSlots p s (4*A) L) (7*A) (7*A) →
        (L₁ j f).coeff m = 0 ∧ (L₂ j f).coeff m = 0 := by
  classical
  have hbad : badSlots p s (4*A) L ⊆ Count.grid p s (4*A) L :=
    fun _ hx => (mem_badSlots_iff.mp hx).1
  apply exists_slot_selection _ _ L₁ L₂
  rw [slotRect_card hbad, slotRect_card (Finset.sdiff_subset (s := Count.grid p s (4*A) L)),
    Finset.card_sdiff_of_subset hbad]
  exact hcard

end Singmaster
