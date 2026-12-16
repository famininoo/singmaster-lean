import Singmaster.WittCorrect
import Singmaster.WittCertificate
import Singmaster.WittGridResidual
import Singmaster.WittShift

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}
local notation "P" => p^(s-1)
local notation "Pℝ" => ((p:ℝ)^(s-1))
local notation "A" => wElimCost s q
local notation "b" => 200*q
local notation "D" => t+wElimCost s q
local notation "N" => ![m,n]

/-- Cost of the two-variable part before insertion of the base power. -/
def wKeepCost (s q t : ℕ) : ℕ :=
  cost (wElimCost s q) + (3*(t+wElimCost s q)+2) + slotFactor s q

/-- Fixed allowance for Euclidean addresses (independent of k and of
the growing column). The short column d is chosen before t and d ≤ t. -/
def wReserve (s q t : ℕ) : ℕ :=
  100*(t+1)*(1+t+200*q+wKeepCost s q t+wQuotCost s q+wElimCost s q)

/-- One upper bound works for the cheap witness and for the expensive quotient. -/
def wProbeCost (s q t : ℕ) : ℕ :=
  t + 200*q + wKeepCost s q t + wQuotCost s q +
    (5*(t+wElimCost s q)+200*q+2) + (cost (wElimCost s q)+wElimCost s q+2*t) + 1000*wReserve s q t

/-- The hypotheses on the rates and coordinate bounds of a single true point.
The prime, side lengths and rates can vary with the instance. -/
structure WProbeSite (p s q t m n : ℕ) (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ)
    (w : σ → ℝ) (ρ η : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hη : 0 ≤ η
  hηt : η*t ≤ 1/16
  hρ : ρ*(t+wElimCost s q : ℕ) ≤ 1
  hx : Function.Injective x
  hg : 1 ≤ M g
  hm : ∀ i, ![m,n] i ≤ M (x i)
  hy : ∀ i, 1 ≤ M (y i)
  hn : ∀ i, 1200 ≤ ![m,n] i
  hnp : ∀ i, ![m,n] i ≤ p
  hp : wElimCost s q < p
  hw : ∀ i, 0 ≤ w i
  hwg : w g = 1
  hv : ∀ i, w (x i) ≤ ρ
  hc : ∀ i, w (x i)*(![m,n] i : ℕ) ≤ 1+η

/-- A low-rate representative agreeing with a high base power on all jets. -/
def WProbe (S : Set (σ → W p s K)) (M : σ → ℕ) (g : σ) (w : σ → ℝ)
    (ζ : σ → W p s K) (j C : ℕ) : Prop :=
  ∃ h : WP σ s K, waeval ζ h ≠ 0 ∧ WBox p M ((C:ℝ)*Pℝ) h ∧
    Deg (scaledWt p w) (((j:ℝ)-1/2)*Pℝ) h ∧
    JetFactor S M g (j*P) (Pℝ/2) ((C:ℝ)*Pℝ) h

namespace WProbeSite
variable (u : WProbeSite p s q t m n x y g M w ρ η)
omit [DecidableEq σ] [Fact p.Prime] [NeZero s]
include u

theorem pos (i : Fin 2) : 0 < N i := lt_of_lt_of_le (by decide) (u.hn i)

theorem ordinary_rate : (1+η)*((t:ℝ)-3/4) ≤ (t:ℝ)-1/2 := by
  linarith [u.hηt,u.hη]

theorem simple_rate : 4*q*(1+η) ≤ (↑b:ℝ)-1/2 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast u.scale.hq
  have ht : 4*(q:ℝ) ≤ t := by exact_mod_cast (show 4*q ≤ t by have := u.ht; omega)
  have h := mul_le_mul_of_nonneg_left ht u.hη
  push_cast
  linarith [u.hηt]

theorem correction_rate :
    ρ*(D:ℕ)+((↑(t-b):ℝ)+2)*(1+η) + 4*q*(1+η) ≤ (t:ℝ)-1/2 := by
  have hb := u.ht
  have ht : (↑(t-b):ℝ)+2+4*q ≤ t := by
    exact_mod_cast (show (t-b)+2+4*q ≤ t by have := u.scale.hq; omega)
  have h := mul_le_mul_of_nonneg_left ht u.hη
  have hs : (↑(t-b):ℝ)+2+4*q+4 ≤ t := by
    exact_mod_cast (show (t-b)+2+4*q+4 ≤ t by have := u.scale.hq; omega)
  linarith [u.hηt,u.hρ]
end WProbeSite
end Singmaster
