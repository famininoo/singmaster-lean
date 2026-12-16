import Singmaster.Roots.Schedule
import Singmaster.Price.Pick
import Singmaster.Transport.Ready
import Singmaster.CutCaps

/-! Simultaneous upstream scale selection. Critically, the geometry,
loss slope and target width are fixed before the transport volume B;
none of them depends on the later simulation primes or H. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Timing
open Filter Real Graph Transport Probes

variable {s q t j : ℕ} {ρ γ a κ B τ C : ℝ} [NeZero s]

def rangeG (s j : ℕ) : ℝ := 2*Schedule.ratio s^j
def gain (s : ℕ) (a : ℝ) : ℝ := a/cap s * Schedule.lambda (Fin 4) s / 4
def breadth (s j : ℕ) (τ : ℝ) : ℝ :=
  OAI.NumberTheory.Transcendence.Tensor.Flat.width (Price.sites (1/100) (rangeG s j) τ)
def surcharge (s q t j : ℕ) (τ : ℝ) : ℝ := 1+300*(breadth s j τ+1)/(zeta q t/2)

/-- Constants chosen before digit count, thinning, multiplicity n,
and all quantities that grow with the size of the collision. -/
structure First (s q t j : ℕ) (ρ γ a κ B τ C : ℝ) [NeZero s]
    (Gm : Geometry (Fin 4) s) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hρ : 0 < ρ
  small : 40*ρ*budget (D₀ q t) (wProbeCost s q t) ≤ 1
  cal : Calibration (budget (D₀ q t) (wProbeCost s q t)) ρ γ a
  hB : 0 < B
  hκ : 0 < κ
  hτ : 0 < τ
  hC : 0 < C
  hW : 2*(W₀ (Fin 4) s:ℝ) ≤ B
  ready : Schedule.Ready Gm a κ j B C
  loss : ∀ n : ℕ, 0 < n → Cuts.Loss n (a/cap s)
    (Schedule.lambda (Fin 4) s*B) (κ*B) (volume n B) (gain s a)
  scales : ∀ n : ℕ, 0 < n → Price.Scales (1/100) (rangeG s j) τ n (volume n B)
    (gain s a) (surcharge s q t j τ) (log (dimCap (Fin 4) s a))

theorem rangeG_pos (s j : ℕ) [NeZero s] : 0 < rangeG s j :=
  mul_pos (by norm_num) (pow_pos (zero_lt_one.trans (Schedule.ratio_gt s)) _)

theorem breadth_pos (s j : ℕ) [NeZero s] (hτ : 0 < τ) : 0 < breadth s j τ :=
  Price.width_sites_pos (by norm_num) (rangeG_pos s j).le hτ.le

theorem surcharge_one (s q t j : ℕ) [NeZero s] (hτ : 0 < τ) :
    1 ≤ surcharge s q t j τ := by
  have := breadth_pos s j hτ
  have := zeta_pos q t
  unfold surcharge
  exact le_add_of_nonneg_right (by positivity)

theorem gain_pos (s : ℕ) [NeZero s] (ha : 0 < a) : 0 < gain s a :=
  div_pos (mul_pos (div_pos ha (cap_pos s)) (Schedule.lambda_pos _ _)) (by norm_num)

theorem dimCap_log (s : ℕ) [NeZero s] (ha : 0 < a) (ha' : a ≤ 1/4) :
    0 ≤ log (dimCap (Fin 4) s a) := by
  apply log_nonneg
  exact one_le_pow₀ ((one_le_div ha).mpr (by linarith only [cap_pos s,ha']))

theorem lambda_slack (s : ℕ) [NeZero s] (ha : 0 < a) (ha' : a ≤ 1/4) :
    a/cap s * Schedule.lambda (Fin 4) s ≤ 4 := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s)
  have hW : (1:ℝ) ≤ W₀ (Fin 4) s := by
    exact_mod_cast (slot_card_pos : 1 ≤ W₀ (Fin 4) s)
  have hc : 1 ≤ cap s := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs)
  have hl : Schedule.lambda (Fin 4) s ≤ 1 := by
    unfold Schedule.lambda
    exact div_le_self (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hs) hW)
  exact (mul_le_of_le_one_right (div_pos ha (cap_pos s)).le hl).trans
    ((div_le_self ha.le hc).trans (by linarith only [ha']))

theorem slope_choice (s : ℕ) [NeZero s] (ha : 0 < a) :
    ∃ (κ : ℝ) (j : ℕ), 0 < κ ∧ 10000 ≤ a/cap s*κ ∧
      2*(κ+1) ≤ Schedule.ratio s ^ j * Schedule.lambda (Fin 4) s := by
  let κ := (10000:ℝ)/(a/cap s)
  have h := div_pos ha (cap_pos s)
  have hk : 0 < κ := div_pos (by norm_num) h
  have hl := Schedule.lambda_pos (Fin 4) s
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*(κ+1)/Schedule.lambda (Fin 4) s)
    (Schedule.ratio_gt s)
  exact ⟨κ,j,hk,(div_le_iff₀' h).mp le_rfl,((div_lt_iff₀ hl).mp hj).le⟩

theorem first_of_scale
    (h : WittScale s q) (ht : 2*(200*q) ≤ t)
    (hl : 2*cost (wElimCost s q) < t)
    (hρ : 0 < ρ) (hr : 40*ρ*budget (D₀ q t) (wProbeCost s q t) ≤ 1)
    (hc : Calibration (budget (D₀ q t) (wProbeCost s q t)) ρ γ a)
    (Gm : Geometry (Fin 4) s) :
    ∃ j κ B τ C, First s q t j ρ γ a κ B τ C Gm := by
  have ha := hc.aperture_pos
  have ha' := hc.aperture_le
  obtain ⟨κ,j,hκ,hβ,hj⟩ := slope_choice s ha
  have hg := gain_pos s ha
  obtain ⟨τ,hτ,hτ'⟩ := Price.pick_scales (by norm_num : (0:ℝ)<1/100) (by norm_num)
    (rangeG_pos s j) hg (dimCap_log s ha ha')
  have htransport := Schedule.ready Gm ha ha' hκ hj
  have hprice := hτ' _ (surcharge_one s q t j hτ)
  have hwin := (eventually_ge_atTop (2*(W₀ (Fin 4) s:ℝ))).and
    ((eventually_ge_atTop (3/gain s a)).and (eventually_gt_atTop 0))
  obtain ⟨B,⟨C,hC,hrdy⟩,hp,hW,hB',hB⟩ := (htransport.and (hprice.and hwin)).exists
  refine ⟨j,κ,B,τ,C,h,ht,hl,hρ,hr,hc,hB,hκ,hτ,hC,hW,hrdy,?_,hp⟩
  intro n _
  exact Cuts.loss (div_pos ha (cap_pos s)) (Schedule.lambda_pos _ _) (lambda_slack s ha ha')
    hβ hB.le (Nat.cast_nonneg _) ((div_le_iff₀' hg).mp hB')

theorem calibrated_small (U : ℝ) (hu : 0 ≤ U) :
    ∃ ρ γ a, 0 < ρ ∧ 40*ρ*U ≤ 1 ∧ Calibration U ρ γ a := by
  let ρ := 1/(40*(U+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,_,_,hρ,?_,calibrated hu hρ⟩
  rw [mul_comm 40,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (by linarith : 40*U ≤ 40*(U+1)) hρ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))

theorem first (d : ℕ) : ∃ s q t j ρ γ a κ B τ C, ∃ (_ : NeZero s) (Gm : Geometry (Fin 4) s),
    First s q t j ρ γ a κ B τ C Gm ∧ 5000*q*(d+1) ≤ t ∧ d ≤ t ∧ 10*cost (wElimCost s q) ≤ t := by
  obtain ⟨s,q,h⟩ := exists_witt_scale
  have hs := h q le_rfl
  let : NeZero s := ⟨by have := hs.hs;omega⟩
  let t := 2*(200*q)+10*cost (wElimCost s q)+1+5000*q*(d+1)+d
  obtain ⟨Gm⟩ := exists_geometry (Fin 4) s
  obtain ⟨ρ,γ,a,hρ,hr,hc⟩ := calibrated_small (budget (D₀ q t) (wProbeCost s q t))
    (by unfold budget; positivity)
  obtain ⟨j,κ,B,τ,C,hf⟩ := first_of_scale (t:=t) hs (by unfold t;omega)
    (by unfold t;omega) hρ hr hc Gm
  exact ⟨s,q,t,j,ρ,γ,a,κ,B,τ,C,inferInstance,Gm,hf,by unfold t; omega,by unfold t; omega,by unfold t; omega⟩

namespace First
variable {Gm : Geometry (Fin 4) s} (z : First s q t j ρ γ a κ B τ C Gm)
include z

theorem fixed {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) (hη' : η ≤ 1/4)
    (hηt : η*t ≤ 1/16) : Fixed s q t k Gm.c₀ η ρ γ a B :=
  ⟨z.scale,z.ht,z.large,hk,Gm.basis.pos,hη,hη',hηt,z.hρ,z.small,z.cal,z.hB⟩

theorem wide : 0 < breadth s j τ := breadth_pos s j z.hτ
theorem gain_pos : 0 < gain s a := Timing.gain_pos s z.cal.aperture_pos

end First
end Singmaster.Roots.Timing
