import Growing07.Roots.TrueBudget
import Growing07.Roots.Window

/-! First probe archimedean cost with a uniform slack of TL/5 after
subtracting the log of the common second-block divisor. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]

namespace Window
variable (h : Window s q t c₀ η α β ε D)
include h

theorem log_x (i : Fin 2) (u : Fin (D.U i)) :
    log (1+((D.a i:ℝ)+u.val)) ≤ (1+2*ε)*D.L / (D.l i:ℝ) := by
  have hl : 0 < (D.l i:ℝ) := by exact_mod_cast h.shape.positive i
  have hc : D.l i ≤ D.K := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact h.sorted.le
    · exact le_rfl
  have hm : 1 ≤ (D.K:ℝ) := by exact_mod_cast (h.shape.positive i).trans_le hc
  have hs : log 2 * (D.l i:ℝ) ≤ ε*D.L := by
    rw [mul_comm]
    apply LE.le.trans _ h.small
    exact mul_le_mul (by exact_mod_cast hc)
      (log_le_log (by norm_num) (by linarith)) (log_nonneg (by norm_num)) (by positivity)
  have hu : (u.val:ℝ) ≤ D.a i := by exact_mod_cast
    (u.isLt.le.trans ((Nat.le_add_left _ _).trans (D.ha i)))
  refine (log_le_log (by positivity) (show _ ≤ 2*(2+(D.a i:ℝ)) by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity),le_div_iff₀ hl]
  linarith only [hs,(le_div_iff₀ hl).mp (h.rows i)]

theorem true_rates (hε : 0 ≤ ε) (hεη : ε ≤ η) (hk : 0 < k) (u : Labels D.U)
    (v : Vars k) :
    log (1+‖truePoint ℂ D.a D.l D.U D.θ D.d u v‖) ≤
      tgt D.l η k none v * ((1+((k:ℝ)+2)*ε)*D.L) := by
  have hL : 0 ≤ D.L := zero_le_one.trans h.big
  have hd : 1+2*ε ≤ 1+((k:ℝ)+2)*ε := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hrest (n : ℕ) (hn : log (2+(n:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L) :
      log (1+‖(n:ℂ)‖) ≤ (k:ℝ)⁻¹ * ((1+((k:ℝ)+2)*ε)*D.L) := by
    rw [Complex.norm_natCast,← mul_assoc]
    refine (log_le_log (by positivity) (by linarith : 1+(n:ℝ) ≤ 2+n)).trans (hn.trans ?_)
    apply mul_le_mul_of_nonneg_right _ hL
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [inv_mul_eq_div]
    field_simp
    linarith
  rcases v with ((i|i)|(_|i))
  · change log (1+‖(D.a i:ℂ)+(u i).val‖) ≤ (D.l i:ℝ)⁻¹ * _
    rw [← Nat.cast_add,Complex.norm_natCast,Nat.cast_add,inv_mul_eq_div]
    exact (h.log_x i (u i)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hL) (by positivity))
  · change log (1+‖(trueY _ _ _ (u i).val:ℂ)‖) ≤ 2*η*_
    rw [Complex.norm_natCast,← mul_assoc]
    let n := trueY (D.a i) (D.l i) (D.U i) (u i).val
    refine (log_le_log (by positivity) (by linarith : 1+(n:ℝ) ≤ 2+n)).trans
      ((h.y i _ (u i).isLt).trans (mul_le_mul_of_nonneg_right ?_ hL))
    exact (show η+ε ≤ 2*η by linarith).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))
  · exact hrest _ h.theta
  · exact hrest _ (h.digit i)

theorem true_arch (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) :
    AtCost (truePoint ℂ D.a D.l D.U D.θ D.d u) (corners rectPoly rectPoly rectPoly probe₁ z)
      ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5) * D.L) := by
  have hL := zero_le_one.trans h.big
  refine (first_stack hP h.shape.increments hr (by positivity)
    (h.true_rates hε hεη hP.hk u) z).mono ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (savings hP (by positivity) hsmall) hL

theorem true_arch_place (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (v : InfinitePlace K) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) (m : Vars k →₀ ℕ) :
    v (↑((translate (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u)
      (corners rectPoly rectPoly rectPoly probe₁ z)).coeff m) : K) ≤
      exp ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5) * D.L) := by
  apply AtCost.embedding
  rw [truePoint_map]
  simpa only [corners,map_mul,map_rectPoly,map_probe₁] using
    h.true_arch hP hr hε hεη hsmall u z

end Window

end Singmaster.Growing.Roots
