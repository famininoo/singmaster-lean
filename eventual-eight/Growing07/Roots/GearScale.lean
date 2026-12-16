import Growing07.Roots.GearDrive

/-! The array-height allowance is already tiny on the simulation side.
Charge every product of a coordinate degree and the logarithm of the
grid radius against the one outer-range term K log(2K). -/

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

def gap (c₀ : ℕ) (K : ℕ) := g.spread c₀ + log (2*K)
local notation "L₀" => g.gap c₀ D.K

include u

theorem K_one : (1:ℝ) ≤ D.K := by
  have hK : 1200 ≤ D.K := u.window.shape.long.trans (u.window.shape.first 1)
  exact_mod_cast (show 1 ≤ D.K by omega)

theorem K_log : 1 ≤ log (2*D.K) := by
  have hK : 1200 ≤ D.K := u.window.shape.long.trans (u.window.shape.first 1)
  have hK' : (1200:ℝ) ≤ D.K := by exact_mod_cast hK
  have h₁ := log_le_log (by norm_num : (0:ℝ)<2^2)
    (by linarith only [hK'] : (2:ℝ)^2 ≤ 2*D.K)
  rw [log_pow,Nat.cast_ofNat] at h₁
  linarith only [h₁,Real.log_two_gt_d9]

theorem K_le_low : (D.K:ℝ) ≤ low x₀ * D.L :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (K_log u)).trans u.window.small

theorem K_le_H : (D.K:ℝ) ≤ D.L :=
  (K_le_low u).trans (mul_le_of_le_one_left u.Hpos.le
    (u.bulk.eps.trans (u.bulk.fixed.hη'.trans (by norm_num))))

theorem U_le_K (i : Fin 2) : D.U i ≤ D.K := by
  refine (u.window.shape.extra_le i).trans ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact u.window.sorted.le
  · exact le_rfl

theorem width_le_K (i : Fin 4) : (width D i:ℝ) ≤ D.K := by
  revert i
  apply at_all
  · intro i; rw [width,pick_first];exact_mod_cast U_le_K u i
  · intro i; rw [width,pick_second,Nat.cast_one];exact K_one u

theorem gap_pos : 1 ≤ L₀ :=
  (g.spread_pos _).trans (le_add_of_nonneg_right (zero_le_one.trans (K_log u)))

theorem gap_mul : L₀ * D.K ≤ (g.spread c₀+1)*D.friction := by
  have h₁ : (D.K:ℝ) ≤ D.friction := le_mul_of_one_le_right (by positivity) (K_log u)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (g.spread_pos c₀))
  rw [gap,add_mul,add_mul,one_mul]
  rw [mul_comm (log _) _,← Plan.friction]
  exact add_le_add_left h₂ _

theorem size : Graph.Array.Size m₀ g.M c₀ (exp L₀) := by
  have hK := K_one u
  have hK' := zero_lt_one.trans_le hK
  have h : g.spread c₀ * D.K ≤ exp L₀ := by
    rw [gap,exp_add,exp_log (by positivity)]
    exact mul_le_mul (by linarith only [add_one_le_exp (g.spread c₀)])
      (by linarith only [hK]) hK'.le (exp_pos _).le
  have h' := (le_mul_of_one_le_right (zero_le_one.trans (g.spread_pos c₀)) hK).trans h
  have hC := Nat.cast_nonneg (α:=ℝ) g.C
  have hM := Nat.cast_nonneg (α:=ℝ) g.M
  have hc := Nat.cast_nonneg (α:=ℝ) c₀
  unfold spread at h h'
  refine ⟨by linarith only [h',hC,hM,hc],by linarith only [h',hC,hM],
    by linarith only [h',hC,hc],?_⟩
  intro i
  rw [m,Nat.cast_mul]
  linarith only [h,hK,mul_le_mul_of_nonneg_left (width_le_K u i) hC,
    mul_nonneg hM hK'.le,mul_nonneg hc hK'.le]

include h

omit h in
theorem aux_thin : low x₀ * D.L ≤ Z₁ := by
  have hX := u.bulk.hX
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hX])) u.Hpos.le

theorem aux_lt_base : Z₁ ≤ Z₀ :=
  mul_le_mul_of_nonneg_right
    (h.smaller.trans (by linarith only [u.bulk.fixed.hη])) u.Hpos.le

theorem gap_degree : (((2*cost₀*D.K:ℕ):ℝ)+5)*L₀ ≤ Z₁ := by
  have hK := K_one u
  have hc := Nat.cast_nonneg (α:=ℝ) cost₀
  push_cast
  calc
    _ ≤ (2*(cost₀:ℝ)+5)*(L₀*D.K) := by
      linarith only [mul_le_mul_of_nonneg_right hK (zero_le_one.trans (g.gap_pos u))]
    _ ≤ (2*(cost₀:ℝ)+5)*((g.spread c₀+1)*D.friction) :=
      mul_le_mul_of_nonneg_left (g.gap_mul u) (by positivity)
    _ ≤ (2*(cost₀:ℝ)+5)*((g.spread c₀+1)*(low x₀*D.L)) := by
      have := g.spread_pos c₀
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left u.window.small (by linarith)) (by positivity)
    _ ≤ Z₁ := by unfold Z'; linarith only [mul_le_mul_of_nonneg_right h.height u.Hpos.le]

theorem gap_width (i : Fin 4) : L₀ * width D i ≤ 17 * Z₁ := by
  have hK := width_le_K u i
  have hp := (zero_le_one.trans (g.spread_pos c₀))
  have h₁ := (mul_le_mul_of_nonneg_left hK (zero_le_one.trans (g.gap_pos u))).trans
    ((g.gap_mul u).trans (mul_le_mul_of_nonneg_left u.window.small (by positivity)))
  have h₂ : (g.spread c₀+1)*low x₀ ≤ exp (-388*x₀) := by
    refine LE.le.trans ?_ h.height
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (low_pos _).le)
      (by linarith [Nat.cast_nonneg (α:=ℝ) cost₀])
  unfold Z'
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ u.Hpos.le,
    mul_nonneg (exp_pos (-388*x₀)).le u.Hpos.le]

theorem ceil {Y : ℝ} (hy : Z₁ ≤ Y) : Ceiling D m₀ ν₀ Y := by
  have h₀ := (mul_pos (exp_pos (-388*x₀)) u.Hpos).le
  apply ceiling_of_max D (g.nu_pos u h) (h₀.trans hy) (L:=L₀)
  · intro i
    linarith only [(g.size u).slots i,Nat.cast_nonneg (α:=ℝ) (m₀ i)]
  · intro i
    exact (g.gap_width u h i).trans (mul_le_mul_of_nonneg_left hy (by norm_num))

omit h in
theorem truth_cap (i : Fin 2) : D.trueCap i s ≤ exp Z₀ := by
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le (D.true_size i s).scale.one)]
  exact (u.window.truth i).trans (mul_le_mul_of_nonneg_right
    (by linarith only [u.bulk.eps]) u.Hpos.le)

theorem auxiliary_cap (j : Fin (count x₀)) (i : Fin 2) :
    D.auxCap j i s ≤ exp Z₁ := by
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le (D.aux_size j i s).scale.one)]
  refine (u.window.auxiliary j i).trans ?_
  have hη := u.bulk.fixed.hη
  rw [u.window.precision]
  unfold Z'
  have hm := mul_le_mul_of_nonneg_left (u.window.interval j).2
    (by positivity : 0 ≤ (4/η)*((k:ℝ)+1)*(2*s-1:ℕ))
  linarith only [hm,mul_le_mul_of_nonneg_right h.sim u.Hpos.le]

omit h in
theorem fee {Y W : ℝ} (hy : Z₁ ≤ Y) :
    expense D m₀ ν₀ Y W ≤ 8*(W+108*(g.C*Q₀:ℝ)*Y) :=
  expense_le D (by positivity) ((mul_pos (exp_pos _) u.Hpos).le.trans hy)
    (g.mass _) (fun i => (width_le_K u i).trans ((K_le_low u).trans ((aux_thin u).trans hy)))

theorem base_cost : expense D m₀ ν₀ Z₀ 0 ≤ γ/1000*Q₀*D.L := by
  apply (g.fee u (g.aux_lt_base u h)).trans
  unfold Z
  linarith only [mul_le_mul_of_nonneg_right h.cheap
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q₀) u.Hpos.le)]

omit h in
theorem high_le : high x₀ ≤ exp (-388*x₀) :=
  exp_le_exp.mpr (by linarith only [u.bulk.hX])

theorem extra_cost (j : Fin (count x₀)) :
    2*Z₁+b₀*log (D.ℓ j) ≤ 3*Q₀*Z₁ := by
  have hz : 0 ≤ Z₁ := (mul_pos (exp_pos (-388*x₀)) u.Hpos).le
  have hq : (1:ℝ) ≤ Q₀ := by exact_mod_cast le_trans (by decide) u.Qpos
  have hl : log (D.ℓ j) ≤ Z₁ := (u.window.interval _).2.trans
    (mul_le_mul_of_nonneg_right (high_le u) u.Hpos.le)
  have hb : (b₀:ℝ) ≤ Q₀ := (Nat.cast_le.mpr (g.precision_le u h)).trans (g.nu_le_Q _)
  linarith only [mul_le_mul hb hl (log_natCast_nonneg _) (Nat.cast_nonneg _),
    le_mul_of_one_le_left hz hq]

theorem aux_cost (j : Fin (count x₀)) :
    expense D m₀ ν₀ Z₁ (2*Z₁+b₀*log (D.ℓ j)) ≤ exp (-200*x₀)*Q₀*D.L := by
  apply (g.fee u le_rfl).trans
  have he := g.extra_cost u h j
  unfold Z' at *
  linarith only [he,mul_le_mul_of_nonneg_right h.travel
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q₀) u.Hpos.le)]

end Gear
end Singmaster.Growing.Roots.Timing
