import Growing07.ProbePolar
import Growing07.ProbeScaled
import OAI.NumberTheory.ABC.Polar.Signs

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Filter
open scoped Classical

variable {s q t N k T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η ρ : ℝ} {d : Fin k → ℕ}
local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t
local notation "T₁" => support₁ l η k B C₀ T
local notation "T₂" => support₂ l η k B C₀ T

theorem eventually_largePrime :
    ∀ᶠ p : ℕ in atTop, LargePrime s q N a l U p := by
  filter_upwards [eventually_ge_atTop
    (N + 10*(lengths l U 1)^2 + wElimCost s q * (a 0+a 1+4*(2*l 1)) + 1)] with p hp
  unfold LargePrime
  omega

theorem exists_sign_moments {Q n : ℕ} (hQ : 2 ≤ Q) (hpow : ∃ b : ℕ, Q = 2^b)
    (hsize : k+5 ≤ Q) (hn : Q^2 ∣ n) :
    ∃ A : Fin n → Vars k → ℤ, (∀ i j, |A i j| = 1) ∧ Polar.Moments A :=
  Polar.signs Q hQ hpow (Vars k) n (card_vars k ▸ hsize) hn

/-- For all sufficiently large primes, the actual probe witness polarizes
with independent degree bounds on the encoded axes. -/
theorem Shape.eventually_polar {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {A : I → Vars k → ℤ} {Q : ℕ} (h : Shape s q t N a l U η)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Window B C₀ k T ρ)
    (hQ : 2 ≤ Q) (hA : Polar.Moments A)
    (hbudget : 10000*(budget B C₀+1)*(T:ℝ) ≤ (Fintype.card I : ℝ)*Q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      letI : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
      let J := order ρ T
      let r := sideOrder k J
      PolarWMatrix A (wThrough (substitute (ZMod p) p s k) ⁻¹'
        wCenters p s (ZMod p) sx sg sy (lengths l U))
        (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
        (digits (ZMod p) k ^ (B*(T-2*J))) (ρ/2*T*P p s)
        ((s:ℝ)*Q*P p s) J T₁ T₂ := by
  let _ : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
  filter_upwards [eventually_largePrime (s:=s) (q:=q) (N:=N) (a:=a) (l:=l) (U:=U),
    eventually_polarWMatrix_of_wMatrix (α:=Labels U) (β:=Idx k (sideOrder k (order ρ T)))
      (s:=s) hQ hA] with p hp hpolar
  intro hprime
  dsimp only
  have hbd : 0 ≤ (budget B C₀+1)*T*P p s := by
    have hz : 0 ≤ budget B C₀ := by unfold budget; positivity
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) P_nonneg
  have hb : (budget B C₀+1)*T*P p s ≤ (Fintype.card I : ℝ)*Q*(p:ℝ)^(s-1)/10000 := by
    change (budget B C₀+1)*T*(p:ℝ)^(s-1) ≤ _
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10000)).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hbudget (pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) (s-1))
  exact @hpolar hprime _ _ _ _ _ _ _ _ _ hbd hb (h.prime_certificate hp hN u)

end Singmaster.Growing.Probes
