import Growing07.Roots.Gear

/-! The degree-throughput inequality on each axis. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Timing
open Real Filter Singmaster.Growing.Transport Singmaster.Growing.Graph Singmaster.Growing.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)
local notation "x₀" => volume n B
local notation "nodes₀" => W₀ (Fin 4) s
local notation "cost₀" => (Newton.cost s)

variable {D : Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "b₀" => bits x₀ T₀
local notation "E₀" => E s D
local notation "m₀" => g.m D
local notation "ν₀" => g.ν Q₀
local notation "Z₀" => Z η D.L
local notation "Z₁" => Z' x₀ D.L

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

theorem m_pos (i : Fin 4) : 0 < m₀ i :=
  Nat.mul_pos g.C_pos (width_pos D i)

theorem E_pos (i : Fin 4) : 0 < E₀ i :=
  Nat.mul_pos (Nat.succ_pos _) (width_pos D i)

theorem nu_le (Q : ℕ) : (g.ν Q:ℝ) ≤ g.ω*Q :=
  Nat.floor_le (mul_nonneg g.omega_pos.le (Nat.cast_nonneg _))

theorem nu_le_Q (Q : ℕ) : (g.ν Q:ℝ) ≤ Q :=
  (g.nu_le Q).trans (mul_le_of_le_one_left (by positivity) g.omega_le)

theorem mass (Q : ℕ) (i : Fin 4) :
    (m₀ i:ℝ)*g.ν Q ≤ g.C*(Q:ℝ)*width D i := by
  unfold m
  rw [Nat.cast_mul,mul_right_comm (g.C:ℝ) (Q:ℝ)]
  exact mul_le_mul_of_nonneg_left (g.nu_le_Q Q) (by positivity)

theorem throughput {Q : ℕ} (hQ : 2 ≤ g.ω*Q) (i : Fin 4) :
    E₀ i*(degreeCap s Q:ℝ) ≤ g.ω*(m₀ i*g.ν Q) := by
  have h₁ := floor_half hQ
  change g.ω*Q/2 ≤ (g.ν Q:ℝ) at h₁
  unfold E degreeCap m
  push_cast
  calc
    _ = (8*((Newton.cost s:ℝ)+1)*s^2)*(width D i*Q/2) := by ring
    _ ≤ (g.ω^2*g.C)*(width D i*Q/2) := mul_le_mul_of_nonneg_right g.wide (by positivity)
    _ = g.ω*(g.C*width D i*(g.ω*Q/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) g.omega_pos.le

include u h

theorem scale_lower : (nodes₀:ℝ) ≤ g.ω*Q₀ ∧ 2 ≤ g.ε*g.ω*Q₀ :=
  h.large _ u.clock.lower

theorem size_lower : 2 ≤ g.ω*Q₀ := by
  refine (g.scale_lower u h).2.trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg g.omega_pos.le (by positivity)) g.eps_le

theorem phase_width : 1 ≤ g.ε*ν₀ := by
  have h₁ := mul_le_mul_of_nonneg_left (floor_half (g.size_lower u h)) g.eps_pos.le
  unfold ν
  linarith only [h₁,(g.scale_lower u h).2]

theorem precision_bound : (b₀:ℝ) ≤ g.ε*ν₀ := by
  have h₁ := mul_le_mul_of_nonneg_left (floor_half (g.size_lower u h)) g.eps_pos.le
  refine u.clock.bmax.trans ?_
  unfold ν
  linarith only [h₁,mul_le_mul_of_nonneg_right h.phase (Nat.cast_nonneg (α:=ℝ) Q₀)]

theorem precision_le : b₀ ≤ ν₀ := by
  exact_mod_cast (g.precision_bound u h).trans (mul_le_of_le_one_left (by positivity) g.eps_le)

theorem nu_pos : 0 < ν₀ := u.clock.bpos.trans_le (g.precision_le u h)

theorem drive : Drive s Q₀ E₀ m₀ ν₀ g.M a g.ω g.ε g.δ :=
  ⟨fun i => ⟨E_pos i,g.a_pos,g.a_small,lt_of_lt_of_le (by decide) u.Qpos,
    g.omega_pos.le,g.thin,(g.scale_lower u h).1,g.nu_le _,g.throughput (g.size_lower u h) i⟩,
    u.clock.many,g.bad,g.phase_width u h⟩

end Gear
end Singmaster.Growing.Roots.Timing
