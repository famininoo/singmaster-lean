import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Witt.Determinant
import Mathlib.RingTheory.MvPolynomial.Expand

noncomputable section

namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]

/-- Exact composition law in invariant coordinates, including finite support. -/
theorem invDeriv_composition (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) =
      ∑ u ∈ invSupport p f,
        C (coeff m (invDeriv p n (monomial u (1 : R)))) * invDeriv p u f := by
  classical
  apply MvPolynomial.ext
  intro t
  change coeff t _ = coeff t _
  rw [coeff_invDeriv_comm p t m, invDeriv_comm p t n, coeff_sum_apply]
  have sub : (invDeriv p t f).support ⊆ invSupport p f := by
    intro a ha
    have hn : coeff a (invDeriv p t f) ≠ 0 := mem_support_iff.mp ha
    rw [coeff_invDeriv_comm] at hn
    exact mem_invSupport_iff.mpr fun h => hn (by rw [h]; rfl)
  refine Eq.trans ?_ (Finset.sum_subset sub (fun a _ ha => ?_))
  · conv_lhs => rw [as_sum (invDeriv p t f)]
    rw [map_sum, coeff_sum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h (c : R) : monomial u c = c • (monomial u (1:R)) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, coeff_smul_apply, smul_eq_mul, coeff_C_mul_apply,
      coeff_invDeriv_comm p t u, mul_comm]
  · rw [mem_support_iff, not_not] at ha
    change coeff a (invDeriv p t f) = 0 at ha
    rw [coeff_C_mul_apply, coeff_invDeriv_comm p t a, ha, mul_zero]

/-- The structure constants cannot mix different Witt weights. -/
theorem invDeriv_structure_weight {m n u : σ × Fin s →₀ ℕ}
    (h : coeff m (invDeriv p n (monomial u (1:R))) ≠ 0) :
    Finsupp.weight (wt p) u = Finsupp.weight (wt p) m + Finsupp.weight (wt p) n := by
  have hm : Homog (wt p) (Finsupp.weight (wt p) u) (monomial u (1:R)) :=
    Homog.monomial rfl
  exact (eq_sub_iff_add_eq.mp ((hm.invDeriv n) m (mem_support_iff.mpr h))).symm

/-- Ascending from an extracted p-th root needs only p times the increment weight. -/
theorem invDeriv_pth [CharP R p] (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    (invDeriv p m f) ^ p = invDeriv p (p • m) (f ^ p) := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow]
  conv_rhs => rw [← map_frobenius_expand p, coeff_map_apply]
  exact (congrArg (frobenius _ p) (coeff_expand_smul p
    (Fact.out (p := p.Prime)).ne_zero _ m)).symm

end Singmaster
