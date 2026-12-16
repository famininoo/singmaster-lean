import Growing07.Roots.GearFits
import Growing07.Roots.GearMasks
import Growing07.Roots.GearSlots

/-! Instantiate all graph, mask and grid-size budgets simultaneously
for every signed channel on the same arithmetic window. -/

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

theorem ready [NeZero s] (Gm : Geometry (Fin 4) s)
    (h : g.Fits k Gm.c₀ n γ μ η Aq C' D.L)
    (u : Run s q t k Gm.c₀ nodes₀ n η ρ γ a B w Aq D) :
    g.Ready Gm D γ μ η C' where
  nm := g.m_pos
  pos := g.nu_pos u h
  drive := g.drive u h
  eps := g.precision_bound u h
  limit := g.precision_le u h
  baseDegree := fun _ hA => (g.base_emits u h hA).degree
  auxDegree := fun _ hA j => (g.aux_emits u h hA j).degree
  baseCeil := g.ceil u h (g.aux_lt_base u h)
  auxCeil := g.ceil u h le_rfl
  baseCap := truth_cap u
  auxCap := g.auxiliary_cap u h
  baseCost := g.base_cost u h
  auxCost := g.aux_cost u h
  masks := g.masks Gm h u
  slots := g.slots u h

end Gear
end Singmaster.Growing.Roots.Timing
