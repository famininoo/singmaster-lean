import Growing07.Roots.GearEmit

/-! All four requirements on the entrance masks, including exact
congruence rather than a separate comparison of representatives. -/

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

variable [NeZero s] {P : Channel} {Y O T : ℝ}

include u h in
theorem bounded (f : Emits D s Y O P) (hy : Z₁ ≤ Y) (ho : 0 ≤ O)
    (hf : steps s * Y + O ≤ T) (i : Relay.Slots m₀ ν₀ g.M) :
    Bounded (radius T) (Relay.masks s c₀ P i) := by
  have hY := (mul_pos (exp_pos _) u.Hpos).le.trans hy
  have hT := (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hY) ho).trans
    (tariff_le s hY ho).1
  intro r
  refine LE.le.trans ?_ (Nat.le_self_pow (step_pos r).ne' (radius T))
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine ((g.size u).entry_exp (combined_degree u f) f.size f.constant hT i.1
    (Grid.node i.2) r).trans (le_trans (exp_le_exp.mpr ?_) (exp_le_radius _))
  unfold tariff
  linarith only [hf,(g.gap_degree u h).trans hy]

variable (Gm : Geometry (Fin 4) s)

theorem masks (h : g.Fits k Gm.c₀ n γ μ η Aq C' D.L)
    (u : Run s q t k Gm.c₀ nodes₀ n η ρ γ a B w Aq D)
    (A : Probes.Vars k → ℤ) (hA : Plan.Signs A) :
    Masks s D.ℓ
      (Relay.masks (m:=m₀) (ν:=ν₀) (M:=g.M) s Gm.c₀ (D.baseChannel A s))
      (fun j => Relay.masks s Gm.c₀ (D.auxChannel j A s))
      (μ*D.L/2) (radius (exp (-380*x₀)*D.L)) := by
  refine ⟨fun i => Graph.Array.mask_mem Gm.basis _ i.1 (Grid.node i.2),
    fun j i => Graph.Array.mask_mem Gm.basis _ i.1 (Grid.node i.2),?_,?_,?_⟩
  · apply g.bounded u h (g.base_emits u h hA) (g.aux_lt_base u h)
      (mul_nonneg (by positivity) u.Hpos.le)
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right h.thin u.Hpos.le,
      mul_le_mul_of_nonneg_right h.light u.Hpos.le]
  · intro j
    apply g.bounded u h (g.aux_emits u h hA j) le_rfl le_rfl
    unfold Z'
    linarith only [mul_le_mul_of_nonneg_right h.entry u.Hpos.le]
  · intro j i
    have hM : Transport.Window.modulus s (D.ℓ j) = D.M j := by
      rw [Transport.Window.modulus,Plan.M,u.window.precision]
    rw [hM]
    exact (Graph.Array.mask_simulate D A j i.1 (Grid.node i.2)).symm

end Gear
end Singmaster.Growing.Roots.Timing
