import Growing07.Roots.Timing
import Growing07.Roots.Prepare
import Growing07.Roots.AuxArch
import Growing07.GraphCalibrate

/-! The order of quantifiers for assigning the scales. Fixed is chosen
before the channel count n. Bulk is independent of N. Clock is realized
on a full tail in H = log N. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}

def diffFactor (s q t : ℕ) : ℝ := 6*budget (D₀ q t) (wProbeCost s q t)+1

theorem diffFactor_one (s q t : ℕ) : 1 ≤ diffFactor s q t := by
  unfold diffFactor budget
  exact le_add_of_nonneg_left (by positivity)

structure Fixed (s q t k c₀ : ℕ) (η ρ γ a₀ B : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hk : 0 < k
  hc₀ : 0 < c₀
  hη : 0 < η
  hη' : η ≤ 1/4
  hηt : η*t ≤ 1/16
  hρ : 0 < ρ
  small : 40*ρ*budget (D₀ q t) (wProbeCost s q t) ≤ 1
  cal : Calibration (budget (D₀ q t) (wProbeCost s q t)) ρ γ a₀
  hB : 0 < B

structure Bulk (s q t k c₀ n : ℕ) (η ρ γ a₀ B w : ℝ) : Prop where
  fixed : Fixed s q t k c₀ η ρ γ a₀ B
  hn : 0 < n
  hX : 1 ≤ (volume n B)
  setup : Setup s q t k (count (volume n B)) c₀ η (low (volume n B)) (high (volume n B))
  eps : low (volume n B) ≤ η
  hsmall : (D₀ q t)*(((k:ℝ)+2)*low (volume n B)) ≤ 1/100
  dim : (dimCost k (D₀ q t) (wProbeCost s q t) η ρ:ℝ) ≤ exp n
  ord : (orderCost k:ℝ) ≤ exp n
  wide : 16 * (2*w^2+1) * (diffFactor s q t+1) < exp (290*(volume n B))
  aux : auxFactor k (D₀ q t) (wProbeCost s q t) * auxLoss k (2*s-1) η (high (volume n B)) (low (volume n B)) ≤ exp (-160*(volume n B))
  rho : exp (-10*(volume n B)) ≤ ρ/4
  buf : 2*γ*n ≤ exp (volume n B)
  words_cost : (words (volume n B):ℝ)*exp (-150*(volume n B)) ≤ 1/100

structure Clock (s q t k W₀ n : ℕ) (ρ γ B Aq H : ℝ) : Prop where
  big : 3200 ≤ H
  digit : log (k:ℝ) ≤ H
  width : 2*γ*n ≤ (top H)
  probes : Probes.Window (D₀ q t) (wProbeCost s q t) k (top H) ρ
  lower : H/Aq ≤ (channels γ n (top H))
  upper : ((channels γ n (top H)):ℝ) ≤ Aq*H
  many : W₀ ≤ (channels γ n (top H))
  total : (n:ℝ)*(channels γ n (top H)) ≤ (top H)/γ
  bpos : 0 < bits (volume n B) (top H)
  bmin : exp (-10*(volume n B))*(top H)/2 ≤ bits (volume n B) (top H)
  bmax : (bits (volume n B) (top H):ℝ) ≤ exp (-9*(volume n B))*(channels γ n (top H))
  local_precision : bits (volume n B) (top H) ≤ (2*s-1)*((order ρ (top H))+1-(k+5)*(sideOrder k (order ρ (top H))))

theorem Fixed.setup (h : Fixed s q t k c₀ η ρ γ a₀ B) (hX : 0 < X) :
    Setup s q t k (count X) c₀ η (low X) (high X) :=
  ⟨h.scale,h.ht,h.large,by have := h.scale.hs;omega,h.hk,h.hc₀,
    h.hη,h.hη',h.hηt,low_pos _,low_lt_high hX⟩

theorem volume_atTop (hB : 0 < B) : Tendsto (fun n : ℕ => volume n B) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const hB

theorem exp_absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*exp (a*x) ≤ exp (b*x) := by
  filter_upwards [power_eventually (sub_pos.mpr hab) C 0] with x hx
  simp only [pow_zero,mul_one] at hx
  refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem exp_shrinks {a : ℝ} (ha : a < 0) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*exp (a*x) ≤ b := by
  filter_upwards [exp_absorb ha (C/b)] with x hx
  rw [zero_mul,exp_zero,div_mul_eq_mul_div,div_le_iff₀ hb,one_mul] at hx
  exact hx

end Singmaster.Growing.Roots.Timing

namespace Singmaster.Growing.Roots

theorem Window.coprime₀ {s q t k c₀ R : ℕ} {η α β ε : ℝ} {D : Plan (Fin R) k}
    (h : Window s q t c₀ η α β ε D) (j : Fin R) :
    (D.ℓ j).Coprime c₀ := by
  refine (D.hp j).coprime_iff_not_dvd.mpr fun h' => h.avoids j ?_
  unfold Plan.forbidden
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _) _) _

end Singmaster.Growing.Roots
