import Singmaster.WittEnergy
import OAI.NumberTheory.ABC.Witt.Energy
import OAI.NumberTheory.ABC.Witt.Eval
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]

/-- Polynomial Witt adjoint, with denominator the Teichmüller lift of the
base slot raised to the Witt length. -/
def wAdj (A : W p s (MvPolynomial σ K)) : W p s (MvPolynomial σ K) :=
  ∑ j ∈ Finset.range s, (W.teich (W.base A) - A)^j * (W.teich (W.base A))^(s-1-j)

theorem mul_wAdj [CharP K p] (A : W p s (MvPolynomial σ K)) :
    A * wAdj A = W.teich ((W.base A)^s) := by
  let T : W p s (MvPolynomial σ K) := W.teich (W.base A)
  have hz : (T-A)^s = 0 := W.pow_s_eq_zero (by simp [T])
  have h := (Commute.all (T-A) T).mul_neg_geom_sum₂ s
  rw [sub_sub_cancel, hz, sub_zero] at h
  exact h.trans (map_pow W.teich _ _).symm

/-- Every term of the adjoint has at most the stated normalized degree. -/
theorem wAdj_wDeg {w : σ → ℝ} {d : ℝ} {A : W p s (MvPolynomial σ K)}
    (hd : 0 ≤ d) (hA : WDeg w d A) : WDeg w (s*d) (wAdj A) := by
  have hT : WDeg w d (W.teich (p := p) (s := s) (W.base A)) := WDeg.teich (by
    rw [W.base_apply]
    exact hA.slot_zero)
  unfold wAdj
  apply WDeg.sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hh := ((hT.sub hA).pow j).mul (hT.pow (s-1-j))
  refine hh.mono ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd

/-- In characteristic (p), Witt energy is also stable under the adjoint. -/
theorem wAdj_wEnergy [CharP K p] {t : ℕ} {A : W p s (WP σ t K)}
    (hA : WEnergy (energy p) A) : WEnergy (energy p) (wAdj A) := by
  have hT : WEnergy (energy p) (W.teich (p := p) (s := s) (W.base A)) := by
    apply WEnergy.of_deg_zero
    apply WDeg.teich
    rw [W.base_apply]
    simpa using hA 0
  exact WEnergy.sum fun j _ => ((hT.sub hA).pow j).mul (hT.pow (s-1-j))

omit [NeZero s] in
/-- Teichmüller dilation of all inputs acts by the homogeneous weight. -/
theorem waeval_teich_mul_of_homog {f : WP τ s K} {n : ℕ} (hf : Homog (wt p) (n:ℝ) f)
    (g : τ → W p s (MvPolynomial σ K)) (T : MvPolynomial σ K) :
    waeval (fun i => W.teich T * g i) f = T^n * waeval g f := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hn : (Finsupp.weight (fun i : τ × Fin s => p^i.2.val) m : ℕ) = n := by
    have he := hf m hm
    have he' : ((Finsupp.weight (fun i : τ × Fin s => p^i.2.val) m : ℕ) : ℝ) = n := by
      rw [← weight_natCast]
      simp_rw [Nat.cast_pow]
      exact he
    exact_mod_cast he'
  rw [waeval_monomial, waeval_monomial]
  simp only [W.slot_teich_mul, mul_pow, ← pow_mul]
  rw [Finsupp.prod_mul]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, show (∑ i ∈ m.support, p ^ i.2.val * m i) = n from ?_]
  · ring
  · rw [← hn, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

end Singmaster
