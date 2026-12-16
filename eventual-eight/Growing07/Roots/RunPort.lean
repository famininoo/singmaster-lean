import Growing07.Roots.Run
import Growing07.Price.Budget

/-! Numerical hypotheses of the tensor price comparison, on a realized
clock. The only remaining size input is a linear format bound and a
threshold on T depending on its slope, fixed after the channel count n. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
variable {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "d₀" => Fintype.card (Dir D.U k r₀)

namespace Run
variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

theorem factor_savings :
    wordBeta B₀ T₀ J₀ D.L + words x₀ * wordAlpha x₀ T₀ D.L ≤ 10*scale q t T₀ D.L ∧
    wordBeta B₀ T₀ J₀ D.L - log ((D.N^(B₀*(T₀-3*J₀)):ℕ):ℝ) +
      words x₀ * wordAlpha x₀ T₀ D.L ≤ -zeta q t * scale q t T₀ D.L /2 := by
  have hTH := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T₀) u.Hpos.le
  unfold wordBeta
  apply price_budgets D u.Hpos.le
  · rw [zeta_scale]
    exact div_nonneg hTH (by norm_num)
  · rw [zeta_scale]
    unfold wordAlpha
    linarith only [hTH,mul_le_mul_of_nonneg_right u.bulk.words_cost hTH]
  · unfold scale CH
    linarith only [hTH,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B₀) hTH]

theorem price {C' logFmt : ℝ} (hw : 0 < w) (hfmt : logFmt ≤ C'*D.L)
    (ht : 1600*words x₀*(1+C') ≤ T₀) :
    Price.Budget w x₀ (T₀*D.L) (scale q t T₀ D.L) (zeta q t) (diffFactor s q t)
      (wordAlpha x₀ T₀ D.L) (wordBeta B₀ T₀ J₀ D.L)
      (log ((D.N^(B₀*(T₀-3*J₀)):ℕ):ℝ)) logFmt (words x₀) (count x₀) := by
  have hx := zero_le_one.trans u.bulk.hX
  have hT : (1:ℝ) ≤ T₀ := by exact_mod_cast u.Tpos
  have hTH := mul_pos (zero_lt_one.trans_le hT) u.Hpos
  have hz := zeta_scale q t T₀ D.L
  refine ⟨hx,hTH,hw,diffFactor_one _ _ _,zeta_pos _ _,zeta_le _ _,?_,?_,
    u.bulk.wide,words_pos _,words_le hx,le_count _,Price.size_of_linear u.window.big hfmt ht hz,
    mul_nonneg (exp_pos _).le hTH.le,?_,u.factor_savings.1,u.factor_savings.2⟩
  · linarith only [hz,hTH]
  · linarith only [hz,u.clock.big,le_mul_of_one_le_left u.Hpos.le hT]
  · exact mul_le_mul_of_nonneg_right
      ((exp_le_one_iff.mpr (by linarith only [hx])).trans (diffFactor_one _ _ _)) hTH.le

theorem precision_cost (j : Fin (count x₀)) :
    exp (-410*x₀) * (T₀*D.L) / 2 ≤ bits x₀ T₀ * log (D.ℓ j) :=
  Price.precision_of_bits u.Hpos u.clock.bmin (u.window.interval j).1

omit u in
theorem eventually_fmt (X C' : ℝ) :
    ∀ᶠ z : ℝ in atTop, 1600*words X*(1+C') ≤ top z := by
  filter_upwards [eventually_ge_atTop (1600*words X*(1+C'))] with z hz
  exact hz.trans (le_top z)

end Run
end Singmaster.Growing.Roots.Timing
