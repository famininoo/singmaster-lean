import Growing07.Roots.PricePort
import Growing07.Roots.BothBudget

/-! Coarser archimedean norm for the entire true difference block. -/


set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]


variable {X Y E F A I W : Type} {δ γ ξ : ℝ}
variable (f : E → X) (g : F → Y)


namespace Window
variable (h : Window s q t c₀ η α β ε D)
include h

theorem true_diff_arch (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (hk : log (k:ℝ) ≤ D.L) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) :
    AtCost (truePoint ℂ D.a D.l D.U D.θ D.d u)
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J) z)
      (6*budget B C₀*(T*D.L)) := by
  have hL := zero_le_one.trans h.big
  have he : 0 ≤ ((k:ℝ)+2)*ε := by positivity
  have he' : ((k:ℝ)+2)*ε ≤ 1 := by
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hP.hj
    exact (le_mul_of_one_le_left he hb).trans (hsmall.trans (by norm_num))
  have h₁ : log (k:ℝ) ≤ (1+((k:ℝ)+2)*ε)*D.L :=
    hk.trans (le_mul_of_one_le_left hL (by linarith))
  refine (both_stack (by positivity) h₁ (h.true_rates hε hεη hP.hk u) hP
    h.shape.increments hr z).mono ?_
  have hb : 0 ≤ budget B C₀*T*D.L := by unfold budget; positivity
  linarith only [mul_le_mul_of_nonneg_right he' hb]

theorem true_diff_place (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (hk : log (k:ℝ) ≤ D.L)
    (v : InfinitePlace K) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) (m : Vars k →₀ ℕ) :
    v (↑((translate (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u)
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J) z)).coeff m) : K) ≤
      exp (6*budget B C₀*(T*D.L)) := by
  apply AtCost.embedding
  rw [truePoint_map]
  simpa only [corners,map_mul,map_rectPoly,Pi.sub_apply,map_sub,map_probe₁,map_probe₂] using
    h.true_diff_arch hP hr hε hεη hsmall hk u z

theorem true_diff_mask (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (hk : log (k:ℝ) ≤ D.L)
    (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ T*D.L/100)
    (v : InfinitePlace K) (i : Dir D.U k r)
    (x : (X × E × F × Y) × Corner D.U D.l η k r B C₀ T) :
    v (castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J))) i x) ≤
      exp ((6*budget B C₀+1)*(T*D.L)) := by
  refine (jet_bound f g M v (hM v) _ multi _ (h.true_diff_place hP hr hε hεη hsmall hk v)
    i x).trans (exp_le_exp.mpr ?_)
  linarith only [hδ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (zero_le_one.trans h.big)]

end Window

end Singmaster.Growing.Roots
