import Growing07.Price.Case

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat Roots.Timing

/-- The choice of the transverse spacing is independent of both the later
word constant (which itself uses the spacing) and the transport arity. -/
theorem pick_scales {l G e logC : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hG : 0 < G) (he : 0 < e) (hd : 0 ≤ logC) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Lc : ℝ, 1 ≤ Lc → ∀ᶠ B : ℝ in atTop,
      ∀ n : ℕ, 0 < n → Scales l G τ n (volume n B) e Lc logC := by
  let τ := min 1 (l*e/(25000*(1+G/2)))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : 25000*τ*(1+G/2) ≤ l*e := by
    rw [mul_assoc,mul_left_comm]
    exact (le_div_iff₀ (by positivity : 0 < 25000*(1+G/2))).mp (min_le_right ..)
  refine ⟨τ,hτ,fun Lc hLc => ?_⟩
  let C := 3*(l+G+τ) + 3*(1+l+G)*logC + Lc + (3*width (sites l G τ)+3)*log 2
  filter_upwards [eventually_gt_atTop (C/τ^2),eventually_gt_atTop (0:ℝ)] with B hB hB₀ n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hl.le,hl',hG.le,hτ.le,min_le_left ..,by exact_mod_cast hn,?_,hLc,hd,hτ',?_⟩
  · unfold volume; positivity
  · change C*n < τ^2*((n:ℝ)*B)
    rw [mul_comm (n:ℝ),←mul_assoc,mul_comm (τ^2)]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hB) hn'

end Singmaster.Growing.Price
