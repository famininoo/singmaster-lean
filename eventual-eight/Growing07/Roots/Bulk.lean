import Growing07.Roots.Schedule

/-! A cofinal tail in n works simultaneously for all constants fixed
before the choice of H. There is no coupling between H and the number
of excluded divisors in this step. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
local notation "T₀" => top H
local notation "Q₀" => channels γ n T₀
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀

variable (h : Fixed s q t k c₀ η ρ γ a₀ B)
include h

omit h in
theorem aux_decay :
    ∀ᶠ y : ℝ in atTop,
      auxFactor k B₀ C₀ * auxLoss k (2*s-1) η (high y) (low y) ≤ exp (-160*y) := by
  let C := (4/η)*((k:ℝ)+1)*((2*s-1:ℕ):ℝ)
  filter_upwards [exp_absorb (by norm_num : (-399:ℝ) < -160)
    (auxFactor k B₀ C₀ * (1+C)), eventually_gt_atTop 0] with y hy hy'
  refine LE.le.trans ?_ hy
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (auxFactor_nonneg ..)
  change low y + C * high y ≤ (1+C)*high y
  rw [add_mul,one_mul]
  exact add_le_add_left (low_lt_high hy').le _

theorem Fixed.buffer :
    ∀ᶠ n : ℕ in atTop, 2*γ*n ≤ exp (volume n B) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (power_eventually h.hB (2*γ) 1)] with n hn
  simpa [pow_one,volume,mul_comm B] using hn

omit h in
theorem eventually_words :
    ∀ᶠ y : ℝ in atTop, (words y:ℝ)*exp (-150*y) ≤ 1/100 := by
  filter_upwards [exp_shrinks (by norm_num : (-50:ℝ)<0) (by norm_num : (0:ℝ)<1/100) 2,
    eventually_ge_atTop 0] with y hy hy'
  apply (mul_le_mul_of_nonneg_right (words_le hy') (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,show 100*y + -150*y = -50*y by ring]
  exact hy

theorem Fixed.eventually_bulk (w : ℝ) :
    ∀ᶠ m : ℕ in atTop, Bulk s q t k c₀ m η ρ γ a₀ B w := by
  have hv := volume_atTop h.hB
  have hn : Tendsto (fun m : ℕ => exp (m:ℝ)) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun m : ℕ => exp (290*volume m B)) atTop atTop :=
    tendsto_exp_atTop.comp (hv.const_mul_atTop (by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℕ),hv.eventually (eventually_ge_atTop 1),
    hv.eventually (exp_shrinks (by norm_num : (-400:ℝ)<0) h.hη 1),
    hv.eventually (exp_shrinks (by norm_num : (-400:ℝ)<0) (by norm_num : (0:ℝ)<1/100)
      (B₀*((k:ℝ)+2))),
    hn.eventually (eventually_ge_atTop (dimCost k B₀ C₀ η ρ:ℝ)),
    hn.eventually (eventually_ge_atTop (orderCost k:ℝ)),
    hw.eventually (eventually_gt_atTop (16*(2*w^2+1)*(diffFactor s q t+1))),
    hv.eventually (aux_decay (s:=s) (q:=q) (k:=k) (t:=t) (η:=η)),
    hv.eventually (exp_shrinks (by norm_num : (-10:ℝ)<0)
      (div_pos h.hρ (by norm_num) : 0<ρ/4) 1),
    h.buffer,hv.eventually eventually_words] with m hm hx he hs hd ho hw' ha hr hb hword
  refine ⟨h,hm,hx,h.setup (zero_lt_one.trans_le hx),?_,?_,hd,ho,hw',ha,?_,hb,hword⟩
  · simpa only [low,one_mul] using he
  · simpa only [low,mul_assoc] using hs
  · simpa only [one_mul] using hr

end Singmaster.Growing.Roots.Timing
