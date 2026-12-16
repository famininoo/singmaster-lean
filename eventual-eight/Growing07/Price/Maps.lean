import Growing07.Price.Act

/-! # Coefficient-ring changes of the ordinary and ideal factors -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open MvPolynomial

variable {K R α D E δ A B X σ I₁ I₂ I₃ I₄ H J : Type} [CommRing R] [CommRing K]

lemma corners_map (ρ : R →+* K)
    (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (v₄ : I₄ → MvPolynomial σ R) :
    (fun r => MvPolynomial.map ρ (corners v₁ v₂ v₃ v₄ r)) =
    corners (fun i => MvPolynomial.map ρ (v₁ i)) (fun i => MvPolynomial.map ρ (v₂ i))
      (fun i => MvPolynomial.map ρ (v₃ i)) (fun i => MvPolynomial.map ρ (v₄ i)) := by
  funext r
  simp [corners]

lemma corners_sub (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (F G : I₄ → MvPolynomial σ R) :
    corners v₁ v₂ v₃ F - corners v₁ v₂ v₃ G = corners v₁ v₂ v₃ (F-G) := by
  funext r
  simp [corners,mul_sub]

lemma maskCarrier_map (ρ : R →+* K) (f : D → α) (g : E → δ)
    (M : Matrix E D R) (x : α × D × E × δ) :
    ρ (maskCarrier f g M x) = maskCarrier f g (M.map ρ) x := by
  classical
  simp only [maskCarrier,apply_ite ρ,map_zero,Matrix.map_apply]

lemma maskJet_map (ρ : R →+* K) (z : A → σ → R) (ord : H → σ →₀ ℕ)
    (f : D → α) (g : E → δ) (M : A → Matrix E D R)
    (U : X → MvPolynomial σ R) :
    (fun a => ρ ∘ maskJet z ord f g M U a) =
    maskJet (fun i j => ρ (z i j)) ord f g (fun i => (M i).map ρ)
      (fun x => MvPolynomial.map ρ (U x)) := by
  funext i x
  simp only [Function.comp_apply,maskJet,jet_map,maskCarrier_map]

lemma maskJet_corners_map (ρ : R →+* K) (z : A → σ → R) (ord : H → σ →₀ ℕ)
    (f : D → α) (g : E → δ) (M : A → Matrix E D R)
    (v : J → MvPolynomial σ R) (p : I₄ → MvPolynomial σ R) :
    (fun a => ρ ∘ maskJet z ord f g M (corners v v v p) a) =
    maskJet (fun i j => ρ (z i j)) ord f g (fun i => (M i).map ρ)
      (corners (fun i => MvPolynomial.map ρ (v i)) (fun i => MvPolynomial.map ρ (v i))
        (fun i => MvPolynomial.map ρ (v i)) (fun i => MvPolynomial.map ρ (p i))) := by
  rw [maskJet_map,corners_map]

lemma cornerJets_map (ρ : R →+* K) (z : A → σ → R) (ord : H → σ →₀ ℕ)
    (v : J → MvPolynomial σ R) (a : A) (h : H) (j : J) :
    ρ ((translate (z a) (v j)).coeff (ord h)) =
      (translate (fun i => ρ (z a i)) (MvPolynomial.map ρ (v j))).coeff (ord h) := by
  rw [←coeff_map,map_translate]
  rfl

end Singmaster.Growing.Price
