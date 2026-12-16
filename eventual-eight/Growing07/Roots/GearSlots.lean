import Growing07.Roots.GearScale

/-! Linear logarithmic format of the array-grid product. The two
inverse derivative coordinates have constant width; replacing both
by the maximum axis would incorrectly introduce a quadratic cost. -/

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

open Finset

include u

theorem box_extent (i : Fin 2) :
    (m₀ (axis i 0):ℝ)*m₀ (axis i 1) ≤ (g.C:ℝ)^2 * D.L := by
  simp only [m,width,pick_first,pick_second,Nat.cast_mul,Nat.cast_one]
  have hL := (Nat.cast_le.mpr (U_le_K u i)).trans (K_le_H u)
  linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg (g.C:ℝ))]

theorem log_box :
    log (Fintype.card (Graph.Array.Box m₀ g.M)) ≤
      (1+2*(g.C:ℝ)^2)*((g.M:ℝ)+1)*D.L := by
  rw [Graph.Array.box_card,Nat.cast_pow,log_pow,Fin.sum_univ_two]
  refine LE.le.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) ?_
  push_cast
  have hbox : (m₀ (axis 0 0):ℝ)*m₀ (axis 0 1)+m₀ (axis 1 0)*m₀ (axis 1 1)+1 ≤
      (1+2*(g.C:ℝ)^2)*D.L := by
    linarith only [g.box_extent u 0,g.box_extent u 1,u.window.big]
  rw [mul_right_comm _ ((g.M:ℝ)+1) D.L]
  exact mul_le_mul_of_nonneg_right hbox (by positivity)

theorem log_axis (i : Fin 4) :
    log (m₀ i:ℝ) ≤ g.C*D.L := by
  refine (log_le_self (Nat.cast_nonneg _)).trans ?_
  rw [m,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((width_le_K u i).trans (K_le_H u)) (by positivity)

include h

theorem log_grid : log (Fintype.card (Grid m₀ ν₀)) ≤ 4*((g.C:ℝ)+Aq)*D.L := by
  have hm (i : Fin 4) : (0:ℝ) < m₀ i := Nat.cast_pos.mpr (g.m_pos _)
  have hv : (0:ℝ)<ν₀ := Nat.cast_pos.mpr (g.nu_pos u h)
  have hv' : log (ν₀:ℝ) ≤ Aq*D.L :=
    (log_le_self hv.le).trans ((g.nu_le_Q _).trans u.clock.upper)
  simp only [Grid,Fintype.card_pi,OAI.NumberTheory.ABC.Transport.Hermite.Slot,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_prod,Nat.cast_mul]
  rw [log_prod (by intro i _; exact (mul_pos (hm _) hv).ne')]
  refine (sum_le_card_nsmul _ _ (((g.C:ℝ)+Aq)*D.L) ?_).trans_eq ?_
  · intro i _
    rw [log_mul (hm i).ne' hv.ne',add_mul]
    exact add_le_add (g.log_axis u i) hv'
  · rw [nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,mul_assoc]

theorem slots : log (Fintype.card (Relay.Slots m₀ ν₀ g.M)) ≤ C'*D.L := by
  have hm (i : Fin 4) : 0 < m₀ i := g.m_pos _
  have hv := g.nu_pos u h
  have hbox : 0 < Fintype.card (Graph.Array.Box m₀ g.M) := by
    rw [Graph.Array.box_card]; exact pow_pos (Nat.succ_pos _) _
  have hgrid : 0 < Fintype.card (Grid m₀ ν₀) := by
    simp only [Grid,Fintype.card_pi,OAI.NumberTheory.ABC.Transport.Hermite.Slot,
      Fintype.card_prod,Fintype.card_fin]
    exact prod_pos fun i _ => Nat.mul_pos (hm i) hv
  change log (Fintype.card (Graph.Array.Box m₀ g.M × Grid m₀ ν₀)) ≤ _
  rw [Fintype.card_prod,Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr hbox).ne' (Nat.cast_pos.mpr hgrid).ne']
  refine (add_le_add (g.log_box u) (g.log_grid u h)).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right h.format u.Hpos.le

end Gear
end Singmaster.Growing.Roots.Timing
