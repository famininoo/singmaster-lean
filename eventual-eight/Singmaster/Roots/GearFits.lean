import Singmaster.Roots.Gear

/-! Cofinal order k, η, n, Aq, H for all graph hypotheses. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)
local notation "x₀" => volume n B
local notation "nodes₀" => W₀ (Fin 4) s
local notation "cost₀" => (Newton.cost s)

theorem sim_decay (s k : ℕ) (η : ℝ) :
    ∀ᶠ y : ℝ in atTop,
      low y+(4/η)*((Probes.data k:ℝ)+1)*(2*s-1:ℕ)*high y ≤ exp (-388*y) := by
  let A := (4/η)*((Probes.data k:ℝ)+1)*((2*s-1:ℕ):ℝ)
  filter_upwards [exp_absorb (by norm_num : (-399:ℝ) < -388) (1+A),
    eventually_gt_atTop 0] with y hy hy'
  refine LE.le.trans ?_ hy
  rw [add_mul,one_mul]
  exact add_le_add_left (low_lt_high hy').le _

theorem admits (c₀ : ℕ) (hB : 0 < B) (hγ : 0 < γ) (hμ : 0 < μ) :
    ∀ᶠ k : ℕ in atTop, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∀ᶠ n : ℕ in atTop, ∀ Aq : ℝ, 1 ≤ Aq → ∃ C' : ℝ, 0 < C' ∧
      ∀ᶠ H : ℝ in atTop, g.Fits k c₀ n γ μ η Aq C' H := by
  have hμ' := div_pos hμ (show (0:ℝ)<4 by norm_num)
  have hs := steps_pos s
  have hC : (0:ℝ)<g.C := Nat.cast_pos.mpr g.C_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(μ/4))),
    eventually_gt_atTop (0:ℕ)] with k hk hk'
  have hk₁ : 1/(k:ℝ) ≤ μ/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<k),mul_comm]
    exact (div_le_iff₀ hμ').mp hk
  refine ⟨min (μ/4/(4*steps s)) (γ/1000/(3456*g.C)),by positivity,?_⟩
  intro η hη hη'
  have ht := (le_div_iff₀' (by positivity : 0 < 4*steps s)).mp (le_min_iff.mp hη').1
  have hc := (le_div_iff₀' (by positivity : (0:ℝ) < 3456*g.C)).mp (le_min_iff.mp hη').2
  have hv := volume_atTop hB
  have hw := g.omega_pos
  have he := mul_pos g.eps_pos hw
  filter_upwards [
    hv.eventually (exp_shrinks (by norm_num : (-9:ℝ)<0) (div_pos he (by norm_num : (0:ℝ)<2)) 1),
    hv.eventually (sim_decay s k η),
    hv.eventually (exp_absorb (by norm_num : (-399:ℝ)< -388) ((Probes.data k:ℝ)*(2*s-1:ℕ))),
    hv.eventually (exp_absorb (by norm_num : (-400:ℝ)< -388) ((2*(cost₀:ℝ)+5)*(g.spread c₀+1))),
    hv.eventually (exp_shrinks (by norm_num : (-388:ℝ)<0) hη 1),
    hv.eventually (exp_absorb (by norm_num : (-388:ℝ)< -380) (steps s)),
    hv.eventually (exp_absorb (by norm_num : (-388:ℝ)< -200) (8*(3+108*(g.C:ℝ))))]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro Aq hAq
  have ha := zero_lt_one.trans_le hAq
  refine ⟨g.slope Aq,g.slope_pos hAq,?_⟩
  filter_upwards [eventually_ge_atTop (log (1+(Probes.data k:ℝ))/low (volume n B)),
    eventually_ge_atTop (nodes₀/g.ω*Aq),eventually_ge_atTop (2/(g.ε*g.ω)*Aq)] with H hd hn hp
  rw [one_mul] at h₁ h₅
  refine ⟨hk₁,ht,hc,h₁,h₂,h₃,h₄,h₅,h₆,h₇,(div_le_iff₀' (low_pos _)).mp hd,?_,le_rfl⟩
  intro Q hQ
  exact ⟨(div_le_iff₀' hw).mp (((le_div_iff₀ ha).mpr hn).trans hQ),
    (div_le_iff₀' he).mp (((le_div_iff₀ ha).mpr hp).trans hQ)⟩

end Gear
end Singmaster.Roots.Timing
