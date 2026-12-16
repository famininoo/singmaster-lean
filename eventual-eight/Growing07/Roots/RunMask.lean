import Growing07.Roots.RunPort

/-! Pointwise mask heights and exact divisibility ready for the
cross-characteristic and cost interfaces. No matrix invertibility or
rank hypothesis is needed for the statements in this file. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq : ℝ}
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
variable {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "d₀" => Fintype.card (Dir D.U k r₀)

namespace Run
variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

open Price NumberField
variable {K : Type} [Field K] [NumberField K]
variable {X Y E F I : Type} {δ : ℝ}
variable (f : E → X) (g : F → Y)
local notation "Z₀" => truePoint (𝓞 K) D.a D.l D.U D.θ D.d
local notation "V" => Corner D.U D.l η k r₀ B₀ C₀ T₀
local notation "W" => (X × E × F × Y) × V

theorem true_mask (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ T₀*D.L/100)
    (v : InfinitePlace K) (i : Dir D.U k r₀) (x : W) :
    v (castRows (maskJet Z₀ multi f g M
      (corners rectPoly rectPoly rectPoly probe₁)) i x) ≤ exp (wordBeta B₀ T₀ J₀ D.L) :=
  (u.window.true_mask f g u.plan le_rfl (low_pos _).le u.bulk.eps u.bulk.hsmall M hM v i x).trans
    (exp_le_exp.mpr (add_le_add_left hδ _))

theorem true_diff_mask (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ T₀*D.L/100)
    (v : InfinitePlace K) (i : Dir D.U k r₀) (x : W) :
    v (castRows (maskJet Z₀ multi f g M
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J₀))) i x) ≤
      exp (diffFactor s q t*(T₀*D.L)) :=
  u.window.true_diff_mask f g u.plan le_rfl (low_pos _).le u.bulk.eps u.bulk.hsmall
    u.clock.digit M hM hδ v i x

omit u [NumberField K] in
theorem second_mask (M : Labels D.U → Matrix F E (𝓞 K))
    (i : Dir D.U k r₀) (x : W) :
    ∃ z : 𝓞 K, castRows (maskJet Z₀ multi f g M
      (corners rectPoly rectPoly rectPoly (probe₂ J₀))) i x =
      ((D.N^(B₀*(T₀-3*J₀)):ℕ):K)*z :=
  Roots.second_mask D f g le_rfl M i x

theorem aux_cost (hδ : δ ≤ exp (-180*x₀)*(T₀*D.L)) :
    δ + auxFactor k B₀ C₀*T₀*(auxLoss k D.r η (high x₀) (low x₀) * D.L) ≤
      wordAlpha x₀ T₀ D.L := by
  have hTH := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T₀) u.Hpos.le
  have hX := u.bulk.hX
  have h₁ : exp (-180*x₀) ≤ exp (-160*x₀) := exp_le_exp.mpr (by linarith only [hX])
  have h₂ : 2 ≤ exp (10*x₀) := by linarith only [hX,add_one_le_exp (10*x₀)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos (-160*x₀)).le
  rw [← exp_add,show 10*x₀ + -160*x₀ = -150*x₀ by ring] at h₃
  have h₄ : exp (-180*x₀)+exp (-160*x₀) ≤ exp (-150*x₀) := by linarith only [h₁,h₃]
  rw [u.window.precision]
  unfold wordAlpha
  linarith only [hδ,mul_le_mul_of_nonneg_right u.bulk.aux hTH,
    mul_le_mul_of_nonneg_right h₄ hTH]

theorem aux_mask (ord : I → Vars k →₀ ℕ) (M : D.Label K → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ exp (-180*x₀)*(T₀*D.L))
    (v : InfinitePlace K) (i : D.Label K × I) (x : W) :
    v (castRows (maskJet D.point ord f g M
      (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J₀))) i x) ≤
      exp (wordAlpha x₀ T₀ D.L) :=
  (u.window.aux_mask f g (J:=J₀) u.r_le u.Tpos ord M hM v i x).trans
    (exp_le_exp.mpr (u.aux_cost hδ))

end Run
end Singmaster.Growing.Roots.Timing
