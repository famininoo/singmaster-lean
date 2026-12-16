import Growing07.Price.Packet
import Growing07.CutOrders
import Growing07.Roots.RunMask

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {s q t k c₀ n W₀ T r h c J R : ℕ} {η ρ γ a₀ B w Aq l G τ X : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
  {D : Roots.Plan (Fin R) k}

/-- The local layout without the row tag. -/
abbrev fieldL (l G τ : ℝ) (α E δ Y P : Type) :=
  (carry l G τ α E E δ).prod (cornerL l G τ Y Y Y P)

def auxSheet (η : ℝ) (r h c T J : ℕ) (D : Roots.Plan (Fin R) k)
    (f : E → α) (g : E → δ) (M : D.Label K → Matrix E E (𝓞 K)) :
    Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
      α E E δ (Roots.Rect D.U k r) (Probe D.l η k h c T) → 𝓞 K :=
  stack (maskJet D.point (fun i : ↥(Cuts.orders k J) => i.val) f g M
    (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J))) 0

def trueSheet (η : ℝ) (r h c T J : ℕ) (D : Roots.Plan (Fin R) k)
    (f : E → α) (g : E → δ) (W : Labels D.U → Matrix E E (𝓞 K)) :
    Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
      α E E δ (Roots.Rect D.U k r) (Probe D.l η k h c T) → 𝓞 K :=
  stack 0 (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g W
    (corners rectPoly rectPoly rectPoly probe₁))

def perfectSheet (r J : ℕ) (D : Roots.Plan (Fin R) k)
    (f : E → α) (g : E → δ) (W : Labels D.U → Matrix E E (𝓞 K)) :
    Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
      α E E δ (Roots.Rect D.U k r) (Dir D.U k r) → 𝓞 K :=
  idealZero (D.Label K × ↥(Cuts.orders k J)) f g W multi
    (fun a h j =>
      (translate (truePoint (𝓞 K) D.a D.l D.U D.θ D.d a) (rectPoly j)).coeff (multi h))

abbrev Fmt (η : ℝ) (r h c T J : ℕ) (D : Roots.Plan (Fin R) k)
    (K α E δ : Type) [Field K] [NumberField K] :=
  Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
    α E E δ (Roots.Rect D.U k r) (Probe D.l η k h c T)

lemma fieldL_supp (l G τ : ℝ) (α E δ Y P : Type) :
    (fieldL l G τ α E δ Y P).supp ⊆ ↑(sites l G τ) := by
  apply (Layout.supp_prod ..).trans
  apply Set.union_subset
  · exact maskL_supp (mem_sites l G τ .A) (mem_sites _ _ _ .L)
      (mem_sites _ _ _ .M) (mem_sites _ _ _ .T) _ _ _ _
  · exact maskL_supp (mem_sites l G τ .L) (mem_sites _ _ _ .L')
      (mem_sites _ _ _ .T') (mem_sites _ _ _ .T) _ _ _ _


variable {F : Type} [CommRing F]
  (ψ : 𝓞 K →+* F) (f : E → α) (g : E → δ)

omit [NumberField K] in
lemma map_zero_rows {A X : Type} :
    (fun b => ψ ∘ (0 : A → X → 𝓞 K) b) = (0 : A → X → F) := by
  funext a x
  exact map_zero ψ

lemma auxSheet_map (M : D.Label K → Matrix E E (𝓞 K)) :
    ψ ∘ auxSheet η r h c T J D f g M =
      stack (maskJet (fun i j => ψ (D.point i j)) (fun i : ↥(Cuts.orders k J) => i.val)
        f g (fun i => (M i).map ψ)
        (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J))) 0 := by
  rw [auxSheet,stack_map,maskJet_corners_map]
  simp only [map_rectPoly,Pi.sub_apply,map_sub,map_probe₁,map_probe₂,map_zero_rows]
  rfl

lemma trueSheet_map (W : Labels D.U → Matrix E E (𝓞 K)) :
    ψ ∘ trueSheet η r h c T J D f g W =
      stack 0 (maskJet (truePoint F D.a D.l D.U D.θ D.d) multi f g (fun i => (W i).map ψ)
        (corners rectPoly rectPoly rectPoly probe₁)) := by
  rw [trueSheet,stack_map,maskJet_corners_map]
  have hh : (fun i j => ψ (truePoint (𝓞 K) D.a D.l D.U D.θ D.d i j)) =
      truePoint F D.a D.l D.U D.θ D.d := funext fun i => truePoint_map ψ D.a D.l D.U D.θ D.d i
  simp only [map_rectPoly,map_probe₁,map_zero_rows,hh]

lemma perfectSheet_map (W : Labels D.U → Matrix E E (𝓞 K)) :
    ψ ∘ perfectSheet r J D f g W =
      idealZero (D.Label K × ↥(Cuts.orders k J)) f g (fun i => (W i).map ψ) multi
        (fun a h j => (translate (truePoint F D.a D.l D.U D.θ D.d a)
          (rectPoly j)).coeff (multi h)) := by
  rw [perfectSheet,idealZero_map]
  simp only [←coeff_map,map_translate,truePoint_map,map_rectPoly]

end Singmaster.Growing.Price
