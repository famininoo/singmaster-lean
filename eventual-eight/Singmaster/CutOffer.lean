import Singmaster.CutBridge
import Singmaster.Price.Main

set_option autoImplicit false
noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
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
local notation "T₁" => support₁ D.l η k h₀ c₁ T₀
local notation "T₂" => support₂ D.l η k h₀ c₁ T₀
variable (P₀ : Listing K s n D) (A : Fin n → Vars k → ℤ)
local notation "f₀" => place (I:=I₀) P₀.f
local notation "g₀" => place (I:=I₀) P₀.g
local notation "α₀" => Price.auxSheet η r₀ h₀ c₁ T₀ J₀ D f₀ g₀ (bundle P₀.aux)
local notation "α₁" => Price.trueSheet η r₀ h₀ c₁ T₀ J₀ D f₀ g₀ (bundle P₀.truth)
local notation "α₂" => Price.perfectSheet r₀ J₀ D f₀ g₀ (bundle P₀.truth)

theorem offers (u : run) {l r e : ℝ} (hc : Loss n (a/cap s) l r X₀ e)
    (hs : P₀.splits Q₀ c₀ a l r A)
    (hdecoder : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Robust A (domain D K s p)
        (truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d) (@multi k r₀)
        (Probes.digits (ZMod p) k ^ (h₀*(T₀-2*J₀))) J₀ T₁ T₂
        (cap s*Q₀*Split.P p s) (a*Q₀*Split.P p s) (a/cap s)) :
    Price.Offers s poly n X₀ e d₀ dims α₀ α₁ α₂ := by
  filter_upwards [hs,hdecoder,eventually_gt_atTop (degreeCap s Q₀),
    eventually_all.mpr (fun i => eventually_ge_atTop (D.U i)),
    Journey.eventually_regular D K s (fun _ => 1) u.bulk.fixed.hc₀]
    with p hsplit h hp hU hreg
  intro hprime ψ F hψ
  subst ψ
  obtain ⟨h₁,h₂⟩ := hsplit F
  exact make_packet P₀ A F u hc hp hU (@h hprime) (fun i => ⟨F,i,rfl⟩)
    (hreg F).central h₁ h₂

open OAI.NumberTheory.Transcendence.Tensor

/-- A single large collision cannot support the true/auxiliary transport
supply: the price inequalities turn the reduction offers into a contradiction. -/
theorem exclude_supply {l G τ l' r e C' : ℝ}
    (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B (Flat.width (Price.sites l G τ)) Aq D)
    (hsc : Price.Scales l G τ n X₀ e
      (1+300*(Flat.width (Price.sites l G τ)+1)/(zeta q t/2)) dims)
    (hG : 0 < G) (hn : ((data k:ℝ)+5)*log 4 ≤ n) (hd : (2^(data k+5))^2 ∣ n)
    (hT : 1600*words X₀*(1+Price.fmtSlope k h₀ c₁ X₀ G C') ≤ T₀)
    (hc : Loss n (a/cap s) l' r X₀ e)
    (hs : D.Splits K)
    (hcw : Probes.Cert s q t k T₀ ρ η D.a D.l D.U D.θ D.d (fun p [Fact p.Prime] => domain D K s p))
    (hsupply : ∀ A : Fin n → Vars k → ℤ, (∀ i, Roots.Plan.Signs (A i)) →
      Supply s c₀ γ a G C' l' r A hs) : False := by
  obtain ⟨A',hA,hdec⟩ := Graph.sign_decoder u.window.shape D.hd u.clock.probes hcw
    u.bulk.fixed.cal u.bulk.hn hd u.clock.width
  obtain ⟨P',hlifts,hsplits⟩ := hsupply A' (fun i j => by exact_mod_cast (hA i j).le)
  obtain ⟨hf,hg,hx,hy,hE,hinv,hW,hM,hm⟩ := hlifts
  have hoff := offers P' A' u hc hsplits hdec
  exact Price.exclude_fmt (place (I:=Fin n) P'.f) (place (I:=Fin n) P'.g) (bundle P'.aux)
    (bundle P'.truth) u hsc hG hn hx hy hf hg hs hinv hM hW hm hE hT hoff

end Singmaster.Cuts
