import Growing07.GraphWitness
import Growing07.ProbePolarScale

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Filter Probes
open scoped Classical

def cap (s : ℕ) : ℝ := 4 * (s:ℝ)^2

theorem cap_pos (s : ℕ) [NeZero s] : 0 < cap s := by
  unfold cap
  have := NeZero.pos s
  positivity

variable {s q t N k T θ Q : ℕ}
variable {a l U : Fin 2 → ℕ} {η ρ a₀ : ℝ} {d : Fin k → ℕ}

theorem channel_room [NeZero s] (ha : a₀ ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    s*(a₀*x) + s*((s:ℝ)*x) ≤ cap s*x := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)
  have hb : (s:ℝ)*a₀ + s*s ≤ cap s := by
    unfold cap
    nlinarith [mul_le_mul_of_nonneg_left (ha.trans hs) (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hb hx

theorem channel_total [NeZero s] (a₀ x : ℝ) :
    a₀*x + a₀/cap s*(cap s*x) = 2*a₀*x := by
  rw [←mul_assoc,div_mul_cancel₀ _ (cap_pos s).ne']
  ring

local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t
local notation "T₁" => support₁ l η k B C₀ T
local notation "T₂" => support₂ l η k B C₀ T

/-- The robust decoder at the scales of the actual two-column conflict.
The matrices work simultaneously on every auxiliary center and on all
true probes. The same decoder works for all sets of bad channels. -/
theorem eventually_decoder {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {A : I → Vars k → ℤ} (h : Shape s q t N a l U η)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Window B C₀ k T ρ)
    (hQ : 2 ≤ Q) (hA : Polar.Moments A)
    (hbudget : 10000*(budget B C₀+1)*(T:ℝ) ≤ (Fintype.card I : ℝ)*Q)
    (ha : 0 < a₀) (ha' : a₀ ≤ 1)
    (hr : 2*a₀*Q*Fintype.card I ≤ ρ/2*T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      letI : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
      let J := order ρ T
      let r := sideOrder k J
      Robust A (wThrough (substitute (ZMod p) p s k) ⁻¹'
        wCenters p s (ZMod p) sx sg sy (lengths l U))
        (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
        (digits (ZMod p) k ^ (B*(T-2*J))) J T₁ T₂
        (cap s*Q*P p s) (a₀*Q*P p s) (a₀/cap s) := by
  let _ : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
  filter_upwards [h.eventually_polar hN u hQ hA hbudget] with p hp
  intro hprime
  dsimp only
  have h₀ := P_nonneg (p:=p) (s:=s)
  have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) h₀
  apply robust_of_polar _ _ _ _ (@hp hprime)
  · exact mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg _)) h₀
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h₀
  · simpa only [mul_assoc] using channel_room (s:=s) ha' hx
  · rw [mul_assoc a₀, mul_assoc (cap s),channel_total]
    linarith only [mul_le_mul_of_nonneg_right hr h₀]

end Singmaster.Growing.Graph
