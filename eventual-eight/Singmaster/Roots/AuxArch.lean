import Singmaster.Roots.AuxBudget
import Singmaster.Roots.Window

/-! Uniform archimedean bounds for auxiliary points in the common
number field, with *no factor of l₁ or l₂* in the final cost. -/


set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin (data k) → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]


namespace Plan
variable {ι : Type*} (E : Roots.Plan ι k) (j : ι) (i : Fin 2) (s : ℕ)

theorem auxRadius_one : 1 ≤ E.auxRadius j i :=
  by linarith [E.auxRadius_le j i,E.one_le_radius j i]

theorem auxCap_k : (k:ℝ) ≤ E.auxCap j i s := by
  have h := E.hU i
  have hm : 1 ≤ E.l i+E.U i := by omega
  have h₁ : (k:ℝ) ≤ E.radius j i := by
    have h₂ := one_le_exp (E.logLoss_nonneg j i)
    have h₃ : 1 ≤ (1+3*(E.U i:ℝ))^2 := one_le_pow₀ (by simp)
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((le_mul_of_one_le_left (by positivity) h₃).trans
        (le_mul_of_one_le_right (by positivity) h₂))
  have hp : (k:ℝ) ≤ E.auxRadius j i :=
    by linarith [E.auxRadius_le j i,E.one_le_radius j i]
  exact hp.trans ((le_self_pow₀ (E.auxRadius_one j i) (by omega)).trans
    (E.aux_size j i s).radius)

theorem xi_plus (w : E.Label K) (σ : 𝓞 K →+* ℂ) :
    1 + ‖σ (E.xi w i)‖ + ((E.l i + E.U i:ℕ):ℝ) ≤ E.auxRadius w.1 i := by
  have hr := E.one_le_radius w.1 i
  have hx := E.xi_bound i w σ
  have hm := Nat.cast_nonneg (α:=ℝ) (E.l i + E.U i)
  have hu := Nat.cast_nonneg (α:=ℝ) (E.U i)
  rw [auxRadius]
  linarith only [hr,hx,hm,hu,mul_le_mul_of_nonneg_left hr hm,mul_le_mul_of_nonneg_left hr hu]

theorem auxCap_x (w : E.Label K) (σ : 𝓞 K →+* ℂ) :
    (1+‖σ (E.xi w i)‖)^(E.l i) ≤ E.auxCap w.1 i s :=
  E.auxRadius_power w.1 i (E.aux_size w.1 i s) (Nat.le_add_right ..) (by positivity)
    ((le_add_of_nonneg_right (by positivity)).trans (E.xi_plus i w σ))

theorem auxCap_y (w : E.Label K) (σ : 𝓞 K →+* ℂ) :
    1 + ‖σ (E.yi w i)‖ ≤ E.auxCap w.1 i s := by
  have hY := (E.yi_bound i w σ).trans (pow_le_pow_left₀ (by positivity)
    (show ‖σ (E.xi w i)‖ + ((E.l i + E.U i:ℕ):ℝ) ≤ E.auxRadius w.1 i
      by linarith [E.xi_plus i w σ]) _)
  have hR := one_le_pow₀ (n:=E.l i + E.U i) (E.auxRadius_one w.1 i)
  rw [auxCap]
  linarith only [hY,hR,mul_le_mul_of_nonneg_right (E.commonScale i s).two
    (zero_le_one.trans hR)]

omit [NumberField K] in
theorem auxCap_digit {n : ℕ} (hn : n < E.M j) (σ : 𝓞 K →+* ℂ) :
    1 + ‖σ n‖ ≤ E.auxCap j i s := by
  rw [map_natCast,Complex.norm_natCast,add_comm]
  exact LE.le.trans (by exact_mod_cast hn : (n:ℝ)+1 ≤ E.M j)
    (E.m_bound j i (E.aux_size j i s))

end Plan

def auxLoss (k r : ℕ) (η β ε : ℝ) : ℝ :=
  ε + (4/η)*((data k:ℝ)+1)*r*β

namespace Window
variable (h : Window s q t c₀ η α β ε D)
include h

theorem aux_cap (j : Fin R₀) (i : Fin 2) :
    D.auxCap j i s ≤ exp (auxLoss k D.r η β ε * D.L) := by
  have hη := h.shape.hη
  apply (log_le_iff_le_exp (zero_lt_one.trans_le (D.aux_size j i s).scale.one)).mp
  refine (h.auxiliary j i).trans ?_
  rw [auxLoss, add_mul, mul_assoc _ β]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.interval j).2 (by positivity)) _

theorem aux_digit_cost (j : Fin R₀) {m : ℕ}
    (hm : m+1 ≤ D.M j ^ data k) (σ : 𝓞 K →+* ℂ) :
    log (1+‖σ m‖) ≤ auxLoss k D.r η β ε * D.L := by
  rw [map_natCast,Complex.norm_natCast]
  have hlog := Real.log_le_log (by positivity : 0 < 1+(m:ℝ))
    (show 1+(m:ℝ) ≤ ((D.M j ^ data k:ℕ):ℝ) by exact_mod_cast (show 1+m ≤ D.M j ^ data k by omega))
  rw [Nat.cast_pow,log_pow,Plan.M,Nat.cast_pow,log_pow] at hlog
  refine hlog.trans ?_
  have hL : 0 ≤ D.L := by linarith [h.big]
  have hη : 0 < η := by
    have hu : (0:ℝ) < D.U 0 := by exact_mod_cast D.hU 0
    have hu' := hu.trans_le (h.shape.increments 0)
    by_contra! ha
    exact hu'.not_ge (mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg _))
  have hcoef : (data k:ℝ) ≤ (4/η)*((data k:ℝ)+1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hη]
    nlinarith [h.shape.hη',Nat.cast_nonneg (α:=ℝ) (data k),
      mul_le_mul_of_nonneg_left h.shape.hη' (Nat.cast_nonneg (α:=ℝ) (data k))]
  have hx : 0 ≤ (D.r:ℝ)*log (D.ℓ j) := by
    have := log_nonneg (by exact_mod_cast (D.hp j).one_lt.le : 1 ≤ (D.ℓ j:ℝ))
    positivity
  have hI := mul_le_mul_of_nonneg_left (h.interval j).2
    (by positivity : 0 ≤ (4/η)*((data k:ℝ)+1)*D.r)
  have hE : 0 ≤ ε*D.L :=
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
      have hK := h.shape.long.trans (h.shape.first 1)
      change (1:ℝ) ≤ 2*(D.l 1:ℝ)
      have hr : (1200:ℝ) ≤ D.l 1 := by exact_mod_cast hK
      linarith))).trans h.small
  unfold auxLoss
  nlinarith only [hI,hE,mul_le_mul_of_nonneg_right hcoef hx]

theorem aux_rates (w : D.Label K) (σ : 𝓞 K →+* ℂ) (v : Vars k) :
    log (1+‖(σ ∘ D.point w) v‖) ≤ light D.l v * (auxLoss k D.r η β ε * D.L) := by
  rcases v with ((i|i)|(_|i))
  · change log (1+‖σ (D.xi w i)‖) ≤ (D.l i:ℝ)⁻¹ * _
    rw [inv_mul_eq_div,le_div_iff₀ (by exact_mod_cast h.shape.positive i : 0 < (D.l i:ℝ)),
      mul_comm,← log_pow]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_x i s w σ).trans (h.aux_cap _ _))
  · simp only [light,stretch,Nat.cast_one,inv_one,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_y i s w σ).trans (h.aux_cap _ _))
  · simp only [light,stretch,Nat.cast_one,inv_one,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_digit w.1 0 s (D.radix_lt w.1) σ).trans (h.aux_cap _ _))
  · simp only [light,stretch,Nat.cast_one,inv_one,one_mul]
    exact h.aux_digit_cost w.1 (D.digit_bound w.1 i) σ

theorem aux_arch (hr : r ≤ T) (ht : 0 < T) (w : D.Label K) (σ : 𝓞 K →+* ℂ)
    (z : Corner D.U D.l η k r B C₀ T) :
    AtCost (σ ∘ D.point w) (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) z)
      (auxFactor k B C₀*T*(auxLoss k D.r η β ε * D.L)) := by
  have ha := h.aux_cap w.1 0
  have hL := one_le_exp_iff.mp ((D.aux_size w.1 0 s).scale.one.trans ha)
  exact aux_stack h.shape.positive hL ((D.auxCap_k _ _ _).trans ha)
    (h.aux_rates w σ) h.shape.extra_le hr ht z

theorem aux_arch_place (hr : r ≤ T) (ht : 0 < T) (v : InfinitePlace K) (w : D.Label K)
    (z : Corner D.U D.l η k r B C₀ T) (m : Vars k →₀ ℕ) :
    v (↑((translate (D.point w)
      (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) z)).coeff m) : K) ≤
      exp (auxFactor k B C₀*T*(auxLoss k D.r η β ε * D.L)) := by
  apply AtCost.embedding
  simpa only [corners,map_mul,map_rectPoly,Pi.sub_apply,map_sub,map_probe₁,map_probe₂] using
    h.aux_arch (J:=J) hr ht w (v.embedding.comp (algebraMap (𝓞 K) K)) z
end Window

end Singmaster.Roots
