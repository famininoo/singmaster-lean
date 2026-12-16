import Singmaster.OrdSelector
import OAI.NumberTheory.ABC.Split.Rect

set_option autoImplicit false
noncomputable section
namespace Singmaster

open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open scoped Classical

/-- A product of two axis selectors selects one label, provided the two
selected coordinates distinguish the labels jointly. -/
theorem exists_ord_two_axis_selector {α σ K : Type*} [Field K]
    (x : α → σ → K) (j : Fin 2 → σ)
    (hinj : Function.Injective (fun a i => x a (j i)))
    (S : Fin 2 → Finset K) (hS : ∀ a i, x a (j i) ∈ S i) (a : α) (J : ℕ) :
    ∃ Q : MvPolynomial σ K,
      (∀ v : σ → ℝ, (∀ i, 0 ≤ v i) →
        Deg v ((S 0).card*(J+1:ℕ)*v (j 0)+(S 1).card*(J+1:ℕ)*v (j 1)) Q) ∧
      ∀ b, OrdJet (x b) J Q (if b=a then 1 else 0) := by
  classical
  obtain ⟨Q₀,hd₀,hQ₀⟩ := exists_ord_selector (j 0) (S 0) (x a (j 0)) J
  obtain ⟨Q₁,hd₁,hQ₁⟩ := exists_ord_selector (j 1) (S 1) (x a (j 1)) J
  refine ⟨Q₀*Q₁,fun v hv => (hd₀ v hv).mul (hd₁ v hv),?_⟩
  intro b
  have h0 := hQ₀ (x b (j 0)) (hS b 0) (x b) rfl
  have h1 := hQ₁ (x b (j 1)) (hS b 1) (x b) rfl
  have h := h0.mul h1
  by_cases hba : b = a
  · subst b
    simpa using h
  · by_cases h0' : x b (j 0) = x a (j 0)
    · have h1' : x b (j 1) ≠ x a (j 1) := by
        intro hEq
        apply hba
        apply hinj
        exact funext (Fin.forall_fin_two.mpr ⟨h0',hEq⟩)
      simpa [hba,h0',h1'] using h
    · simpa [hba,h0'] using h

/-- Our ordinary translation agrees with the translation in Split. -/
theorem ordTranslate_eq_translate {σ K : Type*} [CommRing K] (x : σ → K) :
    ordTranslate x = MvPolynomial.translate x := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.translate_X]
  simp [ordTranslate, add_comm]

/-- Ordinary jets promote to rectangular jets for polynomials independent
of the Witt variables, at any Witt center and radius. -/
theorem OrdJet.rect_ordinary {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
    {x : σ → K} {J : ℕ} {Q R : MvPolynomial σ K} (h : OrdJet x J Q R)
    (ζ : σ → W p s K) (d : ℝ) :
    Split.Rect ζ d J (Split.ordShift x (Split.ordinary Q)) (Split.ordShift x (Split.ordinary R)) := by
  intro m hm
  rw [← Split.ordinary_translate, ← Split.ordinary_translate,
    Split.coeff_ordinary, Split.coeff_ordinary]
  apply Jet.of_eq
  rw [← ordTranslate_eq_translate]
  exact congrArg C (h m hm)

end Singmaster
