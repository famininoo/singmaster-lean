import Singmaster.Roots.Bulk

/-! Choice of the proportionality constant Aq, channel and precision
floors, and the final cofinal tail in the logarithmic size H. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ ⌊x⌋₊ :=
  by linarith [Nat.lt_floor_add_one x]

theorem channel_estimates (hγ : 0 < γ) (hn : 0 < n) (hT : 2*γ*n ≤ T) :
    (T:ℝ)/(2*γ*n) ≤ channels γ n T ∧
    (n:ℝ)*channels γ n T ≤ (T:ℝ)/γ := by
  have hp : 0 < γ*n := by positivity
  have hx : 2 ≤ T/(γ*n) := (le_div_iff₀ hp).mpr (by linarith)
  constructor
  · rw [show (T:ℝ)/(2*γ*n) = T/(γ*n)/2 by ring]
    exact floor_half hx
  · have hh := (le_div_iff₀ hp).mp (Nat.floor_le (by linarith : 0 ≤ T/(γ*n)))
    rw [le_div_iff₀ hγ,channels]
    linarith only [hh]

theorem bits_channel (hγ : 0 < γ) (hn : 0 < n) (hT : 2*γ*n ≤ T)
    (hb : 2*γ*n ≤ exp X) :
    (bits X T:ℝ) ≤ exp (-9*X)*channels γ n T := by
  have hh := (div_le_iff₀ (by positivity : 0 < 2*γ*n)).mp (channel_estimates hγ hn hT).1
  have h := hh.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  refine (Nat.floor_le (by positivity : 0 ≤ exp (-10*X)*T)).trans
    ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_)
  rw [mul_comm (channels γ n T:ℝ),← mul_assoc,← exp_add,show -10*X+X = -9*X by ring]

theorem bits_precision (hs : 1 ≤ s) (hρ : exp (-10*X) ≤ ρ/4)
    (hJ : ρ/2*T ≤ (order ρ T:ℝ)) :
    bits X T ≤ (2*s-1)*(order ρ T+1-(data k+5)*sideOrder k (order ρ T)) := by
  have hh : 2*bits X T ≤ order ρ T := by
    have he : (bits X T:ℝ) ≤ exp (-10*X)*T := Nat.floor_le (by positivity)
    have h := he.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
    exact_mod_cast (show 2*(bits X T:ℝ) ≤ order ρ T by linarith)
  have h₀ : 2*(data k+5)*sideOrder k (order ρ T) ≤ order ρ T := Nat.mul_div_le _ _
  rw [mul_assoc] at h₀
  exact (show bits X T ≤ order ρ T+1-(data k+5)*sideOrder k (order ρ T) by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))

variable (b : Bulk s q t k c₀ n η ρ γ a₀ B w)
include b in
theorem Bulk.eventually_clock (W₀ : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, Clock s q t k W₀ n ρ γ B A H := by
  have hγ := b.fixed.cal.gamma_pos
  have hρ := b.fixed.hρ
  have hn := b.hn
  let A := 1+2*γ*n+2/(γ*n)
  have hpos : 0 ≤ 2*γ*n := by positivity
  have hdiv : 0 ≤ 2/(γ*n) := by positivity
  have hA : 1 ≤ A := by unfold A; linarith
  have ha := zero_lt_one.trans_le hA
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop 3200,eventually_ge_atTop (log (k:ℝ)),
      eventually_ge_atTop (2*γ*n),eventually_ge_atTop ((data k:ℝ)+5),
      eventually_ge_atTop (2/ρ),eventually_ge_atTop (W₀*A),
      eventually_ge_atTop (2/exp (-10*x₀))] with H hH hk hn' hdim hlarge hw hfloor
  have h1 : 1 ≤ H := by linarith
  have hT := le_top H
  have hwid := hn'.trans hT
  have hq := channel_estimates hγ hn hwid
  have hw₀ : H/A ≤ (channels γ n (top H)) := by
    refine LE.le.trans ?_ hq.1
    exact div_le_div₀ (by positivity) hT (by positivity) (by unfold A; linarith)
  have hu : ((channels γ n (top H)):ℝ) ≤ A*H := by
    refine (Nat.floor_le (by positivity : 0 ≤ (top H)/(γ*n))).trans ?_
    have hh : 2/(γ*n) ≤ A := by unfold A; linarith
    have hx := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ H)
    rw [div_mul_eq_mul_div] at hx
    exact (div_le_div_of_nonneg_right (top_le h1) (by positivity)).trans hx
  have hm : W₀ ≤ (channels γ n (top H)) := by exact_mod_cast ((le_div_iff₀ ha).mpr hw).trans hw₀
  have hp : Probes.Window B₀ C₀ k (top H) ρ :=
    ⟨b.fixed.hk,by exact_mod_cast (hdim.trans hT),b.fixed.small,
      by rw [mul_comm]; exact (div_le_iff₀ hρ).mp (hlarge.trans hT)⟩
  have he : 2 ≤ exp (-10*x₀)*(top H) := by
    rw [mul_comm]; exact (div_le_iff₀ (exp_pos _)).mp (hfloor.trans hT)
  have hf : 0 < bits x₀ (top H) :=
    Nat.floor_pos.mpr (by linarith)
  exact ⟨hH,hk,hwid,hp,hw₀,hu,hm,hq.2,hf,floor_half he,
    bits_channel hγ hn hwid b.buf,bits_precision b.setup.hs b.rho hp.margin⟩

theorem Fixed.eventually_schedule (h : Fixed s q t k c₀ η ρ γ a₀ B) (w : ℝ) (W₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, Bulk s q t k c₀ m η ρ γ a₀ B w ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, Clock s q t k W₀ m ρ γ B A H := by
  filter_upwards [h.eventually_bulk w] with m hm
  exact ⟨hm,hm.eventually_clock W₀⟩

end Singmaster.Roots.Timing
