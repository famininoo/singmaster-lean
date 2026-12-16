import Growing07.Price.Pick
import Growing07.Price.Format

/-! Price comparison for the full six-station format. -/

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
variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq l G τ logC e : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
variable {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "d₀" => Fintype.card (Dir D.U k r₀)
local notation "u₀" => auxSheet η r₀ B₀ C₀ T₀ J₀ D
local notation "c₁" => trueSheet η r₀ B₀ C₀ T₀ J₀ D
local notation "c₂" => perfectSheet r₀ J₀ D
variable [Fintype E] [Nonempty E] [Finite α] [Finite δ] [Nonempty α] [Nonempty δ]
  (f : E → α) (g : E → δ) (M : D.Label K → Matrix E E (𝓞 K))
  (W : Labels D.U → Matrix E E (𝓞 K))

variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B (width (sites l G τ)) Aq D)
  (h : Scales l G τ n (volume n B) e (1+300*(width (sites l G τ)+1)/(zeta q t/2)) logC)

include u h in
/-- Price contradiction with only the coefficient space E left to size.
The slope in the height threshold is independent of the chosen field.
The packet exponent N can depend on all the characteristic-zero data. -/
theorem exclude_fmt [NeZero s] {C' : ℝ} {N : ℕ}
    (hG : 0 < G)
    (hn : ((k:ℝ)+5)*log 4 ≤ n)
    (hx : log (Nat.card α) ≤ x₀) (hy : log (Nat.card δ) ≤ G/2*x₀)
    (hf : Balanced f) (hg : Balanced g)
    (hs : D.Splits K)
    (hinv : ∀ a, HasLeftInv ((W a).map (ιₐ K)))
    (hM : ∀ (v : InfinitePlace K) a i j,
      v ((M a i j : 𝓞 K):K) ≤ exp (exp (-180*x₀)*(T₀*D.L)))
    (hW : ∀ (v : InfinitePlace K) a i j, v ((W a i j : 𝓞 K):K) ≤ exp (T₀*D.L/100))
    (hm : Matches hs (bits x₀ T₀) M W)
    (hE : log (Nat.card E) ≤ C'*D.L)
    (hT : 1600*words x₀*(1+fmtSlope k B₀ C₀ x₀ G C') ≤ T₀)
    (hoff : Offers s N n x₀ e (log d₀) logC (u₀ f g M) (c₁ f g W) (c₂ f g W)) :
    False := by
  exact exclude_run f g M W u h hG hn hx hy hf hg hs hinv hM hW hm
    (format_linear (K:=K) u hx hy hE) hT hoff

end Singmaster.Growing.Price
