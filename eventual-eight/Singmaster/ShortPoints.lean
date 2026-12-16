import Singmaster.ShortEq
import Singmaster.Roots.Plan

set_option autoImplicit false

noncomputable section
namespace Singmaster.Roots.Plan

open NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Singmaster.Probes

variable {ι F₀ : Type*} [Field F₀] {k d E h p s : ℕ} [Fact p.Prime]

/-- Every actual auxiliary label satisfies the exact equations used to
decode the fixed-column probe, including the Euclidean remainder data. -/
theorem domain_aux {K : Type*} [Field K] [NumberField K]
    (D : Plan ι k) (code : Extra d k E h)
    (hcode : ∀ j, code.Ready (D.radix j) (D.G j) (D.digit j))
    (F : 𝓞 K →+* W p s F₀) (v : D.Label K) :
    code.Domain (D.l 1+D.U 1) (F ∘ D.point v) := by
  rw [Plan.point,point_map]
  have hdigit : F ∘ (fun b => (D.digit v.1 b : 𝓞 K)) =
      (fun b => (D.digit v.1 b : W p s F₀)) := by funext b; simp
  rw [hdigit,map_natCast]
  refine code.domain_point (F ∘ D.xi v) (F ∘ D.yi v) (D.radix v.1) (D.G v.1)
    (D.digit v.1) (by simp [Plan.G]) (hcode v.1) ?_
  simpa only [Function.comp_apply,map_natCast] using
    map_falling_eq_mul F _ _ _ _ (D.equation v 1)

/-- The true centers use the same equations and do not need a lifting
hypothesis or any separate choice of the fixed-column row. -/
theorem domain_true (D : Plan ι k) (code : Extra d k E h)
    (hcode : code.Ready D.θ D.N D.d) (u : Labels D.U) :
    code.Domain (D.l 1+D.U 1) (truePoint (W p s F₀) D.a D.l D.U D.θ D.d u) := by
  unfold truePoint
  refine code.domain_point _ _ D.θ D.N D.d D.hd hcode ?_
  exact cast_true_falling_eq (u 1).isLt.le (D.ha 1) (D.hchoose 1)

end Singmaster.Roots.Plan

