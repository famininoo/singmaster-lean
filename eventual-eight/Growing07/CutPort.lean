import Growing07.GraphEndpoint
import Growing07.CutOrders
import Growing07.Roots.Run
import Growing07.Transport.Spec
import Growing07.Price.Quarter

/-! A transport witness has fixed characteristic-zero matrices.
Only the sections and their rank comparison depend on p. -/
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

structure Listing (K : Type) [Field K] [NumberField K] (s n : ℕ) [NeZero s]
    {B : ℝ} (D : Roots.Plan (Fin (count (volume n B))) k) where
  E : Type
  α : Type
  δ : Type
  [fe : Fintype E]
  [fa : Fintype α]
  [fd : Fintype δ]
  [pe : Nonempty E]
  [pa : Nonempty α]
  [pd : Nonempty δ]
  f : E → α
  g : E → δ
  x : α → Graph.G (Fin 4) s ℤ
  y : δ → Graph.G (Fin 4) s ℤ
  truth : Labels D.U → Fin n → Matrix E E (𝓞 K)
  aux : D.Label K → Fin n → Matrix E E (𝓞 K)

attribute [instance] Listing.fe Listing.fa Listing.fd Listing.pe Listing.pa Listing.pd

namespace Listing
variable (P : Listing K s n D)

def lifts (G C : ℝ) (hs : D.Splits K) : Prop :=
  Balanced (place (I:=I₀) P.f) ∧ Balanced (place (I:=I₀) P.g) ∧
  log (Nat.card (I₀ → P.α)) ≤ X₀ ∧ log (Nat.card (I₀ → P.δ)) ≤ G/2*X₀ ∧
  log (Nat.card (I₀ → P.E)) ≤ C*D.L ∧
  (∀ u, HasLeftInv ((bundle P.truth u).map (algebraMap (𝓞 K) K))) ∧
  (∀ (v : InfinitePlace K) u i j, v (↑(bundle P.truth u i j) : K) ≤ exp (T₀*D.L/100)) ∧
  (∀ (v : InfinitePlace K) w i j,
    v (↑(bundle P.aux w i j) : K) ≤ exp (exp (-180*X₀)*(T₀*D.L))) ∧
  (∀ j (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j) u, ∃ μ : 𝓞 K, ∀ i r,
    bundle P.truth u i r - bundle P.aux (D.matchAt j hs v hv u) i r * μ ∈
      (v.asIdeal ^ v.e)^bits X₀ T₀)

variable {p : ℕ} [Fact p.Prime]

def entry (p q : ℕ) [Fact p.Prime] (a : ℝ) (x : P.α) :=
  sectionAt q a (castMask p (P.x x))

def exit (q c₀ : ℕ) (a : ℝ) (A : Vars k → ℤ)
    (F : 𝓞 K →+* Relay.Wp p s) (z : Vars k → 𝓞 K) (y : P.δ) :=
  sectionAt q a (tau (Journey.shift D c₀ A F z) * castMask p (P.y y))

def splits (q c₀ : ℕ) (a l r : ℝ) (A : I₀ → Vars k → ℤ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (F : 𝓞 K →+* Relay.Wp p s),
    let d : ℝ := Fintype.card (P.E × BIndex (Fin 4) s p q a)
    (∀ i, SplitLeak (d*exp (-l)) (d*exp (-r)) (P.entry p q a ∘ P.f)
      (fun u => P.exit q c₀ a (A i) F (TR u) ∘ P.g)
      (fun u => (P.truth u i).map (W.base.comp F))) ∧
    (∀ i, SplitLeak (d*exp (-l)) (d*exp (-r)) (P.entry p q a ∘ P.f)
      (fun w => P.exit q c₀ a (A i) F (D.point w) ∘ P.g)
      (fun w => (P.aux w i).map (W.base.comp F)))

end Listing

def Supply (s c₀ : ℕ) [NeZero s] (γ a G C l r : ℝ)
    (A : I₀ → Vars k → ℤ) (hs : D.Splits K) : Prop :=
  ∃ P : Listing K s n D, P.lifts G C hs ∧ P.splits (channels γ n T₀) c₀ a l r A

end Singmaster.Growing.Cuts
