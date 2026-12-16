import Singmaster.Roots.TrueBudget
/-! Crude relative bound on both true blocks, also needed for
the local recovery argument before choosing the cheaper block. -/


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

section
variable {z : Vars k → ℂ} {L : ℝ}
variable (hL : 0 ≤ L) (hk : 0 < k) (hdk : log (k:ℝ) ≤ L)
variable (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * L)

include hL hk hdk hz in
theorem true_digit_cost :
    AtCost z (digitPoly ℂ theta prefixDigit) (2*L) := by
  simp only [AtCost,digitPoly,map_sum]
  refine (norm_sum_le ..).trans ?_
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h (i : Fin k) (_ : i ∈ univ) :
      ‖translate z (X theta ^ i.val * X (prefixDigit i))‖ ≤ exp L := by
    refine (((AtCost.variable theta (hz theta)).pow i.val).mul
      (AtCost.variable (prefixDigit i) (hz (prefixDigit i)))).mono ?_
    change _ * ((k:ℝ)⁻¹*L) + (k:ℝ)⁻¹*L ≤ L
    rw [← add_one_mul,← mul_assoc,← div_eq_mul_inv]
    apply mul_le_of_le_one_left hL
    rw [div_le_iff₀ hk',one_mul]
    exact_mod_cast i.isLt
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul,exp_add]
  exact mul_le_mul_of_nonneg_right ((log_le_iff_le_exp hk').mp hdk) (exp_pos _).le

include hL hz hdk in
theorem both_cost (hP : Probes.Plan l η k B C₀ T J) (u : Probe l η k B C₀ T) :
    AtCost z (probe₁ u - probe₂ J u) ((2*B + 2*budget B C₀)*T*L) := by
  rcases u with a|a
  · rw [show probe₂ (R:=ℂ) J (.inl a : Probe l η k B C₀ T) = 0 from rfl,sub_zero]
    refine (first_cost hL hz _).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) hL)
    unfold budget
    linarith [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) C₀]
  · have ha : Finsupp.weight (tgt l η k none) a.val ≤ 2*budget B C₀*T := by
      simpa [allow₂,broad,unitCost] using mem_support₂.mp a.property none
    rw [show probe₁ (R:=ℂ) (.inr a : Probe l η k B C₀ T) = 0 from rfl,zero_sub]
    refine ((((true_digit_cost hL hP.hk hdk hz).pow (B*(T-2*J))).mul
      (AtCost.monomial a.val hz)).neg).mono ?_
    have hh : ((B*(T-2*J):ℕ):ℝ) ≤ (B:ℝ)*T :=
      by exact_mod_cast Nat.mul_le_mul_left B (Nat.sub_le T (2*J))
    linarith only [mul_le_mul_of_nonneg_right hh hL,mul_le_mul_of_nonneg_right ha hL]

include hL hz hdk in
theorem both_stack (hP : Probes.Plan l η k B C₀ T J) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hr : r ≤ sideOrder k J) (a : Corner U l η k r B C₀ T) :
    AtCost z (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) a)
      (3*budget B C₀*T*L) := by
  have hv := true_rect_cost hP.hl hU hP.hη₁ hr hP.hJ hL hz
  refine ((hv a.1).mul ((hv a.2.1).mul
    ((hv a.2.2.1).mul (both_cost hL hdk hz hP a.2.2.2)))).mono ?_
  have hi : 2*(J:ℝ) ≤ T := by exact_mod_cast hP.order
  have hh : 2*(B:ℝ)+3 ≤ budget B C₀ := by
    unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) C₀]
  have hx := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) T)
  linarith only [mul_le_mul_of_nonneg_right hi hL,mul_le_mul_of_nonneg_right hx hL,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) hL]

end

end Singmaster.Roots
