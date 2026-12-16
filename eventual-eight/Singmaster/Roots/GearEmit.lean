import Singmaster.Roots.GearScale

/-! Degree budgets per variable and coefficient height budgets for the
entire signed channel, including the zeroth digit-dependent term. -/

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

open MvPolynomial

def tariff (s : ℕ) (Y O : ℝ) := (steps s-1)*Y+O

structure Emits {ι : Type} (D : Plan ι k) (s : ℕ) (Y O : ℝ) (P : Channel) : Prop where
  xdeg : ∀ i, degreeOf 0 (P.R i) ≤ Newton.cost s * D.U i
  wdeg : ∀ i, degreeOf 1 (P.R i) ≤ Newton.cost s
  size : ∀ i, ‖P.R i‖ ≤ exp (tariff s Y O)
  constant : ‖P.d0‖ ≤ exp (tariff s Y O)

variable {P : Channel} {Y O : ℝ} {A : Probes.Vars k → ℤ}

theorem Emits.degree (f : Emits D s Y O P) (i r : Fin 2) :
    degreeOf r (P.R i) ≤ E₀ (axis i r) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · rw [E,width,pick_first]
    exact (f.xdeg i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · rw [E,width,pick_second,mul_one]
    exact (f.wdeg i).trans (Nat.le_add_right _ _)

theorem tariff_le (s : ℕ) (hy : 0 ≤ Y) (ho : 0 ≤ O) :
    3*Y+O ≤ tariff s Y O ∧ ((20*Newton.cost s:ℕ):ℝ)*Y ≤ tariff s Y O := by
  unfold tariff steps
  push_cast
  constructor <;> linarith only [hy,ho,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Newton.cost s)) hy]

theorem poly_bound (s : ℕ) {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ exp Y) (hy : 0 ≤ Y)
    (ho : 0 ≤ O) : L ^ (20*Newton.cost s) ≤ exp (tariff s Y O) := by
  refine (pow_le_pow_left₀ hl hl' _).trans ?_
  rw [←exp_nat_mul]
  exact exp_le_exp.mpr (tariff_le s hy ho).2

include u

theorem combined_degree (f : Emits D s Y O P) (i : Fin 2) :
    degreeOf 0 (P.R i) + degreeOf 1 (P.R i) ≤ 2*cost₀*D.K := by
  have hK : 1 ≤ D.K := by exact_mod_cast K_one u
  have h₁ := Nat.mul_le_mul_left (Newton.cost s) (U_le_K u i)
  have h₂ := Nat.le_mul_of_pos_right (Newton.cost s) hK
  rw [mul_assoc,two_mul]
  exact Nat.add_le_add ((f.xdeg _).trans h₁) ((f.wdeg _).trans h₂)

theorem offset_exp (hA : Plan.Signs A) {θ : ℕ} {d : Fin (Probes.data k) → ℕ}
    (hc : log (1+(Probes.data k:ℝ)) ≤ low x₀*D.L)
    (hy : low x₀*D.L ≤ Y) (ho : 0 ≤ O)
    (ht : (θ:ℝ) ≤ exp (Y+O)) (hd : ∀ i, (d i:ℝ) ≤ exp (Y+O)) :
    ‖D.offset A θ d‖ ≤ exp (tariff s Y O) := by
  have hY := (mul_pos (low_pos x₀) u.Hpos).le.trans hy
  have hL : D.commonCap 0 s ≤ exp Y :=
    (log_le_iff_le_exp (zero_lt_one.trans_le (D.commonScale 0 s).one)).mp
      ((u.window.common _).trans hy)
  have h₁ : 1+(Probes.data k:ℝ) ≤ exp Y := (log_le_iff_le_exp (by positivity)).mp (hc.trans hy)
  rw [Int.norm_eq_abs]
  refine (D.offset_bound A hA ht hd).trans ?_
  refine (mul_le_mul ((D.c_cap _ _).trans hL)
    (mul_le_mul_of_nonneg_right h₁ (exp_pos (Y+O)).le) (by positivity) (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [(tariff_le s hY ho).1]

theorem true_arg {x : ℕ} (hx : log (2+(x:ℝ)) ≤ (1/(k:ℝ)+low x₀)*D.L) :
    (x:ℝ) ≤ exp (Z₀ + 1/(k:ℝ)*D.L) := by
  refine (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
    ((log_le_iff_le_exp (by positivity)).mp ?_)
  unfold Z
  linarith only [hx,mul_le_mul_of_nonneg_right u.bulk.eps u.Hpos.le,
    mul_nonneg u.bulk.fixed.hη.le u.Hpos.le]

include h

theorem aux_arg {j : Fin (count x₀)} {x : ℕ} (hx : x ≤ D.M j^(Probes.data k)) :
    (x:ℝ) ≤ exp (Z₁ + 0) := by
  apply (Nat.cast_le.mpr hx).trans
  have hM : (0:ℝ) < ((D.M j^Probes.data k:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (D.M_pos j))
  rw [←log_le_iff_le_exp hM,
    Nat.cast_pow,log_pow,Plan.M,Nat.cast_pow,log_pow,u.window.precision,add_zero]
  have hI := mul_le_mul_of_nonneg_left (u.window.interval j).2
    (by positivity : 0 ≤ (Probes.data k:ℝ)*(2*s-1:ℕ))
  have h₀ := mul_le_mul_of_nonneg_right h.residue u.Hpos.le
  unfold Z'
  linarith only [hI,h₀]

theorem aux_radix (j : Fin (count x₀)) :
    (D.radix j:ℝ) ≤ exp (Z₁ + 0) := by
  have hk := u.bulk.fixed.hk
  have hd : 1 ≤ Probes.data k := by unfold Probes.data; omega
  apply g.aux_arg u h (j:=j)
  exact (D.radix_lt j).le.trans (by simpa using (Nat.pow_le_pow_right (D.M_pos j) hd))

theorem base_emits (hA : Plan.Signs A) :
    Emits D s Z₀ (1/(k:ℝ)*D.L) (D.baseChannel A s) := by
  have hP := fun i => D.base_bounds i A hA (D.true_size i s)
  have ho := mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)) u.Hpos.le
  have hy := (aux_thin u).trans (g.aux_lt_base u h)
  have hy' := (mul_pos (low_pos x₀) u.Hpos).le.trans hy
  exact ⟨fun i => (hP i).1,fun i => (hP i).2.1,
    fun i => (hP i).2.2.trans (poly_bound s (zero_le_one.trans (D.true_size i s).scale.one)
      (truth_cap u i) hy' ho),
    offset_exp u hA h.digit hy ho (true_arg u u.window.theta)
      (fun i => true_arg u (u.window.digit i))⟩

theorem aux_emits (hA : Plan.Signs A) (j : Fin (count x₀)) :
    Emits D s Z₁ 0 (D.auxChannel j A s) := by
  have hP := fun i => D.aux_bounds j i A hA (D.aux_size j i s)
  have hy : 0 ≤ Z₁ := (mul_pos (exp_pos _) u.Hpos).le
  exact ⟨fun i => (hP i).1,fun i => (hP i).2.1,
    fun i => (hP i).2.2.trans (poly_bound s (zero_le_one.trans (D.aux_size j i s).scale.one)
      (g.auxiliary_cap u h j i) hy le_rfl),
    offset_exp u hA h.digit (aux_thin u) le_rfl (g.aux_radix u h j)
      (fun i => g.aux_arg u h ((Nat.le_add_right _ _).trans (D.digit_bound j i)))⟩

end Gear
end Singmaster.Roots.Timing
