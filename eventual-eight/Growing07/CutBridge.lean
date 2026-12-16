import Growing07.CutRead

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Growing.Probes Singmaster.Growing.Roots.Timing Singmaster.Growing.Graph Singmaster.Growing.Transport
open Real (log exp)
open Filter
open scoped Classical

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
local notation "dom" => (wThrough (substitute (ZMod p) p s k) ⁻¹'
  wCenters p s (ZMod p) sx sg sy (lengths D.l D.U))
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
local notation "Rtest" => Robust A dom zz (@multi k r₀) weight₀ J₀ T₁ T₂
  (cap s*Q₀*Split.P p s) (a*Q₀*Split.P p s) ratio₀
local notation "N₀" => (fun u i => P₀.exit Q₀ c₀ a (A i) F (TR u) ∘ P₀.g)
local notation "N₁" => (fun u i => P₀.exit Q₀ c₀ a (A i) F (D.point u) ∘ P₀.g)

local notation "n₀" => (Fintype.card I₀:ℝ)
local notation "Dsize" => (Fintype.card (P₀.E × B₀):ℝ)
local notation "enc" => (fun _ : I₀ => P₀.entry p Q₀ a)
local notation "f₀" => place (I:=I₀) P₀.f
local notation "g₀" => place (I:=I₀) P₀.g
local notation "α₀" => Price.auxSheet η r₀ h₀ c₁ T₀ J₀ D f₀ g₀ (bundle P₀.aux)
local notation "α₁" => Price.trueSheet η r₀ h₀ c₁ T₀ J₀ D f₀ g₀ (bundle P₀.truth)
local notation "α₂" => Price.perfectSheet r₀ J₀ D f₀ g₀ (bundle P₀.truth)
local notation "φ" => W.base.comp F
local notation "Y₁" => (fun u i => Matrix.map (P₀.truth u i) φ)
local notation "Y₂" => (fun u i => Matrix.map (P₀.aux u i) φ)

theorem map_bundle {I T E R S : Type} [Fintype I] [CommRing R] [CommRing S] (φ' : R →+* S)
    (M : T → I → Matrix E E R) :
    (fun t => (bundle M t).map φ') = bundle (fun t i => (M t i).map φ') := by
  funext t
  ext y x
  simp only [bundle,Matrix.map_apply,Matrix.of_apply,map_prod]

set_option maxHeartbeats 800000 in
theorem make_packet (u : run) {l r e : ℝ}
    (hc : Loss n ratio₀ l r X₀ e) (hp : degreeCap s Q₀ < p) (hU : ∀ i, D.U i ≤ p)
    (h : Rtest) (hu : IsUnit ε₀)
    (h₁ : ∀ i, SplitLeak (Dsize*exp (-l)) (Dsize*exp (-r)) (P₀.entry p Q₀ a ∘ P₀.f)
      (fun t => N₀ t i) (fun t => Y₁ t i))
    (h₂ : ∀ i, SplitLeak (Dsize*exp (-l)) (Dsize*exp (-r)) (P₀.entry p Q₀ a ∘ P₀.f)
      (fun t => N₁ t i) (fun t => Y₂ t i)) :
    Nonempty (Price.Packet poly p n X₀ e d₀ dims (φ ∘ α₀) (φ ∘ α₁) (φ ∘ α₂)) := by
  obtain ⟨L,hL⟩ := rect_dual (ρ:=ρ) hU
  obtain ⟨G,hG,hG'⟩ := tests_of_robust P₀ A F h hu hL
  let _ : Nonempty B₀ := Fintype.card_pos_iff.mp (card_B_pos u.bulk.fixed.cal.aperture_pos.le)
  have hπ : ∀ i x, pr * enc i x = 1 :=
    by
      intro i x
      have he := projection_section (q:=Q₀) u.bulk.fixed.cal.aperture_le (castMask p (P₀.x x))
      ext j k
      simp only [Listing.entry,he,Matrix.one_apply]
      by_cases hj : j=k
      · rw [if_pos hj,if_pos hj]
      · rw [if_neg hj,if_neg hj]
  have hv (j : Roots.Rect D.U k r₀) :=
    Roots.fits_v (R:=F₀) (B:=h₀) (C₀:=c₁) j u.window.shape.extra_le u.r_le u.Tpos
  have hw (j : R₀) := Roots.fits_probe₁ (R:=F₀) j
  have hw' (j : R₀) := (hw j).sub (Roots.fits_probe₂ (J:=J₀) u.plan.hl j)
  have hc' : Loss n₀ ratio₀ l r X₀ e := by simpa only [Fintype.card_fin] using hc
  have hV : size (I₀ → V₀) ≤ size (I₀ → B₀)+n₀*dims := by
    simpa only [Fintype.card_fin] using packet_size (p:=p) u
  rw [Price.auxSheet_map,Price.trueSheet_map,Price.perfectSheet_map,map_bundle,map_bundle]
  have he := issue (F:=enc) (g:=P₀.g) (f:=P₀.f) («W»:=Y₁) (W':=Y₂) (packet_bound u hp) hV hπ (lower_multi k r₀) hL hG hG' h₁ h₂
    (S:=S₀) (Z:=Y₀)
    (fun j k => Roots.pair_support u.plan.hl (hv j) (hv k))
    (fun j v => Roots.pair_support u.plan.hl (hv j) (hw v))
    (fun j v => Roots.pair_support u.plan.hl (hv j) (hw' v))
    (true_orders (D:=D) (ρ:=ρ)) (all_orders (D:=D) (ρ:=ρ)) hc'
    (by simpa only [Fintype.card_fin] using scaled_box u)
    (by simpa only [Fintype.card_fin] using scaled_true u)
    (by simpa only [Fintype.card_fin] using scaled_aux K u)
  rw [Fintype.card_fin] at he
  exact he

end Singmaster.Growing.Cuts
