import Singmaster.Roots.Clock
import Singmaster.Roots.BothArch

/-! A realized schedule. The instantiation theorem allows any additional
cofinal requirements on the real size, in particular requirements
originating in the transport and tensor arms. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter


structure Run (s q t k c₀ W₀ n : ℕ) (η ρ γ a₀ B w Aq : ℝ)
    (D : Roots.Plan (Fin (count (volume n B))) k) : Prop where
  bulk : Bulk s q t k c₀ n η ρ γ a₀ B w
  clock : Clock s q t k W₀ n ρ γ B Aq D.L
  window : Roots.Window s q t c₀ η (low (volume n B)) (high (volume n B)) (low (volume n B)) D

def wordAlpha (X : ℝ) (T : ℕ) (H : ℝ) : ℝ := exp (-150*X)*(T*H)
def wordBeta (d T J : ℕ) (H : ℝ) : ℝ :=
  T*H/100 + ((((d*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*H)


open Probes Graph
variable {s q t k c₀ n W₀ T d E : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
variable {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "d₀" => Fintype.card (Dir D.U k r₀)

theorem Bulk.instantiate (b : Bulk s q t k c₀ n η ρ γ a₀ B w)
    (hc : ∀ᶠ z : ℝ in atTop, Clock s q t k W₀ n ρ γ B Aq z)
    (F : FixedSequence d) (hd : 0 < d) (hk : 12 ≤ k) (hdk : d ≤ k)
    (hEk : E ≤ k) (hhk : t-200*q ≤ k) (hg : 0 < (t-200*q)*k)
    (hlayout : Packed.layoutCut E (t-200*q) ≤ k)
    {P : ℝ → Prop} (hP : ∀ᶠ z : ℝ in atTop, P z) (l₀ : ℕ) :
    ∃ D' : Roots.Plan (Fin (count x₀)) k,
      Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D' ∧ P D'.L ∧ l₀ ≤ D'.l 0 ∧
      ∃ code : Extra d k E (t-200*q), code.Ready D'.θ D'.N D'.d ∧
        ∀ j, code.Ready (D'.radix j) (D'.G j) (D'.digit j) := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (hc.and hP)
  let L : Packed.Layout d k E (t-200*q) := Packed.layout hlayout
  obtain ⟨D',hE,hl,hw,htrue,haux⟩ :=
    prepare b.setup (low_pos x₀) F hd L hk hdk hEk hhk hg L₀ l₀
  exact ⟨D',⟨b,(hL₀ _ hE).1,hw⟩,(hL₀ _ hE).2,hl,L.extra,htrue,haux⟩

namespace Run
variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

theorem plan : Probes.Plan D.l η k B₀ C₀ T₀ J₀ :=
  u.window.shape.plan u.clock.probes

theorem Hpos : 0 < D.L := zero_lt_one.trans_le u.window.big
theorem Tpos : 0 < T₀ := by have := u.clock.probes.dim; omega
theorem Qpos : 2 ≤ Q₀ :=
  (u.bulk.fixed.cal.scale u.bulk.hn u.clock.width).1

theorem r_le : r₀ ≤ T₀ := by
  have h := sideOrder_le k J₀
  have j : r₀ ≤ J₀ := (Nat.le_mul_of_pos_left _ (by omega : 0 < data k+5)).trans h
  have hj := u.plan.order
  omega

theorem precision (b : Idx k r₀) :
    bits x₀ T₀ ≤ D.r*(J₀+1-(multi b).degree) := by
  rw [u.window.precision]
  exact u.clock.local_precision.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (multi_degree_le b) _))

omit u in
theorem dim_lower : 0 < d₀ := by
  rw [card_dir]
  exact Nat.mul_pos (Nat.mul_pos (D.hU _) (D.hU _)) (pow_pos (by omega) _)

theorem dim :
    ((commonBox D.l k B₀ C₀ T₀).card:ℝ) ≤ exp n*d₀ := by
  have h := scaled_card u.clock.probes u.bulk.fixed.hη u.window.lower
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right u.bulk.dim (by positivity)

theorem log_dim :
    log (commonBox D.l k B₀ C₀ T₀).card ≤ log d₀ + n := by
  by_cases h : (commonBox D.l k B₀ C₀ T₀).card = 0
  · rw [h,Nat.cast_zero,log_zero]
    exact add_nonneg (log_natCast_nonneg _) (by positivity)
  have hd : (0:ℝ) < d₀ := by exact_mod_cast (dim_lower (D:=D) (ρ:=ρ))
  refine (log_le_log (by positivity) u.dim).trans_eq ?_
  rw [log_mul (exp_pos _).ne' hd.ne',log_exp,add_comm]

theorem ord : (((J₀+1)^(data k+5):ℕ):ℝ) ≤ exp n*((r₀+1)^(data k+5):ℕ) := by
  refine (Nat.cast_le.mpr (order_card_le k J₀)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right u.bulk.ord (by positivity)

theorem support {R : Type} [CommRing R] (i : Corner D.U D.l η k r₀ B₀ C₀ T₀) :
    (Price.corners rectPoly rectPoly rectPoly (probe₁ (R:=R)-probe₂ J₀) i).support ⊆
      commonBox D.l k B₀ C₀ T₀ :=
  diff_support u.plan.hl u.window.shape.extra_le u.r_le u.Tpos i
end Run
end Singmaster.Roots.Timing
