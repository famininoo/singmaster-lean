import Singmaster.Roots.JetNorm

/-! Auxiliary cost: when the two x-coordinates enjoy the small rate
1/l_i and all other coordinates the unit rate, the entire difference
jet incurs only a fixed constant times T times the local cost. -/


set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin (data k) → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def auxFactor (k B C₀ : ℕ) : ℝ :=
  4 * ((data k:ℝ)+5) * boxRate k B C₀ + ((k:ℝ)+1)*B

theorem auxFactor_nonneg (k B C₀ : ℕ) : 0 ≤ auxFactor k B C₀ :=
  by unfold auxFactor; positivity

variable {z : Vars k → ℂ} {L : ℝ}
variable (hl : ∀ i, 0 < l i) (hL : 0 ≤ L) (hk : (k:ℝ) ≤ exp L)
variable (hz : ∀ v, log (1+‖z v‖) ≤ light l v*L)
include hl hL hz

theorem box_cost {n : ℕ} {m : Vars k →₀ ℕ}
    (hm : FitsRect l n (monomial m (1:ℂ))) :
    AtCost z (monomial m 1) (((data k:ℝ)+5)*n*L) := by
  refine light_cost hl hL hz (fun v => ?_)
  simpa only [degreeOf_monomial_eq _ _ one_ne_zero] using hm v

include hk

theorem light_digit (B J T : ℕ) :
    AtCost z ((digitPoly ℂ theta prefixDigit)^(B*(T-2*J))) (B*T*(((k:ℝ)+1)*L)) := by
  have hv (v : Vars k) : log (1+‖z v‖) ≤ L := by
    refine (hz v).trans (mul_le_of_le_one_left hL ?_)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ stretch l v from stretch_pos hl v))
  refine ((digit_cost hL hk hv).pow (B*(T-2*J))).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.mul_le_mul_left B (Nat.sub_le T (2*J))

theorem diff_cost (u : Probe l η k B C₀ T) :
    AtCost z (probe₁ u - probe₂ J u)
      (B*T*(((k:ℝ)+1)*L) + ((data k:ℝ)+5)*(boxRate k B C₀*T:ℕ)*L) := by
  rcases u with a|a
  · have h : FitsRect l (boxRate k B C₀*T) (monomial a.val (1:ℂ)) :=
      fits_probe₁ (.inl a : Probe l η k B C₀ T)
    rw [show probe₂ (R:=ℂ) J (.inl a : Probe l η k B C₀ T) = 0 from rfl,sub_zero]
    exact (box_cost hl hL hz h).mono (le_add_of_nonneg_left (by positivity))
  · have ha : FitsRect l (boxRate k B C₀*T) (monomial a.val (1:ℂ)) := by
      refine (fits_monomial (l:=l) (n:=probeRadius k B C₀*T) ?_).mono
        (Nat.mul_le_mul_right _ (by unfold boxRate;omega))
      exact fun v => (supp₂_width a.property v).trans (width_le ..)
    rw [show probe₁ (R:=ℂ) (.inr a : Probe l η k B C₀ T) = 0 from rfl,zero_sub]
    exact ((light_digit hl hL hk hz B J T).mul (box_cost hl hL hz ha)).neg

theorem aux_stack (hU : ∀ i, U i ≤ l i)
    (hr : r ≤ T) (ht : 0 < T) (a : Corner U l η k r B C₀ T) :
    AtCost z (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) a)
      (auxFactor k B C₀*T*L) := by
  have hv (x : Rect U k r) := box_cost hl hL hz (m:=x.val) (n:=boxRate k B C₀*T)
    (fits_v x hU hr ht)
  refine ((hv a.1).mul ((hv a.2.1).mul
    ((hv a.2.2.1).mul (diff_cost (J:=J) hl hL hk hz a.2.2.2)))).mono ?_
  unfold auxFactor
  push_cast
  exact le_of_eq (by ring)

end Singmaster.Roots
