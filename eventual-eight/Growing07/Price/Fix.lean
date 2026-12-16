import Growing07.Price.Close
import Growing07.Price.Maps
import Growing07.Price.Hermite
import Growing07.Price.Quarter
import Growing07.Price.WittLift

/-! Entry point for the price side. The logarithmic estimates and the
Witt placement refer to exactly the same prime and map. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K] {H : ColdPrice K}
  {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
  (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)

/-- Any finite list, any tolerance and any polynomial format exponent.
The conclusion is on an unbounded set (not only a single prime). -/
theorem Coherent.frequent_comparison (hH : Coherent H) {w ε : ℝ}
    (hw : 0 ≤ w) (hε : 0 < ε) (D s : ℕ) [NeZero s] :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (ρ : 𝓞 K →+* ZMod p)
      (ρw : 𝓞 K →+* W p s (ZMod p)) (R : UpperPrice (ZMod p)),
      W.base.comp ρw = ρ ∧ Simultaneous R w (p^D) ε H ρ L T := by
  refine ((frequently_redW K s).and_eventually
    (hH.eventually_simultaneous L T hw hε D)).mono ?_
  rintro p ⟨⟨hp,ρ,ρw,hρ⟩,h⟩
  obtain ⟨R, hR⟩ := h ρ
  exact ⟨hp,ρ,ρw,R,hρ,hR⟩

end Singmaster.Growing.Price
