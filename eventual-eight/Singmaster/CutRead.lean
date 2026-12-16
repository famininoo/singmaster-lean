import Singmaster.CutDims

set_option autoImplicit false
noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
open Real (log exp)
open Filter
open scoped Classical

/-- The decoder only needs the reductions of the actual auxiliary labels.
Extra exact relations may reduce this domain; no generic auxiliary center is required. -/
def domain {ι : Type*} {k : ℕ} (D : Roots.Plan ι k)
    (K : Type) [Field K] [NumberField K] (s p : ℕ) [NeZero s] [Fact p.Prime] :
    Set (Vars k → Relay.Wp p s) :=
  {z | ∃ (g : 𝓞 K →+* Relay.Wp p s) (i : D.Label K), z = g ∘ D.point i}


variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "I₀" => Fin n
local notation "X₀" => volume n B
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "TR" => truePoint (𝓞 K) D.a D.l D.U D.θ D.d
variable {q t p : ℕ} {η ρ w Aq : ℝ}
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "O₀" => Dir D.U k r₀
local notation "d₀" => log (Fintype.card O₀)
local notation "h₀" => D₀ q t
local notation "c₁" => wProbeCost s q t
local notation "S₀" => Roots.commonBox D.l k h₀ c₁ T₀
local notation "Y₀" => orders k J₀
local notation "R₀" => Roots.Probe D.l η k h₀ c₁ T₀
local notation "V₀" => VIndex (Fin 4) s p Q₀
local notation "B₀" => BIndex (Fin 4) s p Q₀ a
local notation "run" => Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D
local notation "dims" => log (dimCap (Fin 4) s a)
local notation "poly" => s*W₀ (Fin 4) s*n
local notation "F₀" => ZMod p
local notation "ζ" => truePoint (ZMod p) D.a D.l D.U D.θ D.d

open OAI.NumberTheory.ABC.Split
variable [Fact p.Prime]
local notation "T₁" => support₁ D.l η k h₀ c₁ T₀
local notation "T₂" => support₂ D.l η k h₀ c₁ T₀
local notation "zz" => truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d
variable {Ctr₀ : Set (Vars k → Relay.Wp p s)}
local notation "weight₀" => Probes.digits F₀ k ^ (h₀*(T₀-2*J₀))
local notation "v₀" => Roots.rectPoly (R:=F₀) (U:=D.U) (r:=r₀) (k:=k)
local notation "p₀" => (Roots.probe₁ : R₀ → MvPolynomial (Vars k) F₀)
local notation "p₁" => (Roots.probe₂ J₀ : R₀ → MvPolynomial (Vars k) F₀)
local notation "pr" => Graph.projection (Fin 4) s p Q₀ a
local notation "L₀" => Matrix O₀ (Roots.Rect D.U k r₀) F₀
local notation "ratio₀" => (a/cap s)

variable (P₀ : Listing K s n D) (A : Fin n → Vars k → ℤ) (F : 𝓞 K →+* Relay.Wp p s)
local notation "coding" => ((I₀ → P₀.δ) → Matrix ((I₀ → B₀) × O₀) ((I₀ → V₀) × R₀) F₀)
local notation "z₁" => (fun i j => (W.base.comp F) (D.point i j))
local notation "ε₀" => ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))
local notation "Rtest" => Robust A Ctr₀ zz (@multi k r₀) weight₀ J₀ T₁ T₂
  (cap s*Q₀*Split.P p s) (a*Q₀*Split.P p s) ratio₀
local notation "N₀" => (fun u i => P₀.exit Q₀ c₀ a (A i) F (TR u) ∘ P₀.g)
local notation "N₁" => (fun u i => P₀.exit Q₀ c₀ a (A i) F (D.point u) ∘ P₀.g)

set_option maxHeartbeats 400000 in
theorem tests_of_robust (h : Rtest) (hCtr : ∀ t, F ∘ D.point t ∈ Ctr₀) (hu : IsUnit ε₀)
    {L : L₀} (hl : Lower.Dual ζ (@multi k r₀) v₀ L) :
    ∃ G : coding,
      Test P₀.g v₀ p₀ G ζ (@multi k r₀) ratio₀ N₀ pr L ∧
      Test P₀.g v₀ (p₀-p₁) G z₁ (fun i : ↥Y₀ => i.val) ratio₀ N₁ pr 0 := by
  let g (d : I₀ → P₀.δ) (i : I₀) := castMask p (P₀.y (d i))
  choose M hM hM' using (fun d => robust_std h ε₀ hu (g d))
  have hh (d : I₀ → P₀.δ) (z : Vars k → 𝓞 K) :
      shifted ε₀ (g d) (polarCenter A (F ∘ z)) =
        fun i => tau (Journey.shift D c₀ (A i) F z) * g d i := by
    funext i
    simp only [shifted,polarCenter,Journey.shift,mul_assoc,Function.comp_apply]
  refine ⟨M,?_,?_⟩
  · intro t m z hz y S hS u hv
    obtain ⟨m',rfl⟩ := (lower_multi k r₀).down m _ hz
    rw [hl t m']
    have h₁ := hM (P₀.g ∘ y) (t,m')
    dsimp only at h₁
    rw [center_truePoint,← truePoint_map F, hh] at h₁
    have he : (fun r => jet (ζ t) (multi m') (p₀ r)) = firstProbe T₁ T₂ (ζ t) (multi m') :=
      funext (Roots.translate_probe₁ _ _)
    rw [he]
    exact h₁ S hS u hv
  · intro t m z hz y S hS u hv
    have hd := mem_orders.mp (all_orders m z hz)
    have h₁ := hM' (P₀.g ∘ y) _ (hCtr t) z hd
    rw [center_zmod_eq_base,hh] at h₁
    have he : (fun r => jet (z₁ t) z ((p₀-p₁) r)) =
        firstProbe T₁ T₂ (z₁ t) z - secondProbe T₁ T₂ weight₀ (z₁ t) z := by
      funext r
      simp only [jet,Pi.sub_apply,map_sub,MvPolynomial.coeff_sub,Roots.translate_probe₁,
        Roots.translate_probe₂]
      rfl
    rw [he, Matrix.zero_mulVec]
    exact h₁ S hS u hv

end Singmaster.Cuts
