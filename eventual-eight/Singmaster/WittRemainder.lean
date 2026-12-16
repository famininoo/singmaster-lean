import Singmaster.WittTail
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Univariate evaluation at an indeterminate has weighted degree bounded
by the univariate degree times the weight of that indeterminate. -/
theorem deg_polynomial_aeval_X {η K : Type*} [CommRing K] (w : η → ℝ) (i : η)
    (hi : 0 ≤ w i) (U : Polynomial K) {N : ℕ} (hU : U.natDegree ≤ N) :
    Deg w ((N:ℝ)*w i) (Polynomial.aeval (X i : MvPolynomial η K) U) := by
  conv in (Polynomial.aeval (X i : MvPolynomial η K) U) => rw [U.as_sum_support]
  rw [map_sum]
  apply Deg.sum
  intro j hj
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hdeg : Deg w (j*w i) ((X i : MvPolynomial η K)^j) := (Deg.X le_rfl).pow j
  exact (hdeg.C_mul _).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Polynomial.le_natDegree_of_mem_supp j hj).trans hU)) hi)

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

/-- Evaluating a univariate remainder on axis (i) costs at most (P)
in the normalized box, and carries no energy. -/
theorem WBox.polynomial_aeval_base {m : Fin 2 → ℕ} {P : ℕ} (i : Fin 2)
    (U : Polynomial K) (hU : U.natDegree ≤ m i*P) :
    WBox p m (P:ℝ) (Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) U) := by
  constructor
  · have h0 : energy p (i,(0:Fin s)) = 0 := by simp [energy]
    have h := deg_polynomial_aeval_X (energy p) (i,(0:Fin s)) (energy_nonneg p _) U hU
    rw [h0,mul_zero] at h
    exact h.mono (Nat.cast_nonneg _)
  · intro j
    have h := deg_polynomial_aeval_X (wAxis p j) (i,(0:Fin s)) (wAxis_nonneg j _) U hU
    have he : wAxis p j (i,(0:Fin s)) = if i=j then 1 else 0 := by
      simp [wAxis,scaledWt,wt]
    rw [he] at h
    by_cases hij : i=j
    · subst j
      simpa [Nat.cast_mul,mul_comm] using h
    · rw [ite_eq_right hij,mul_zero] at h
      exact h.mono (by positivity)

theorem deg_scaledWt_polynomial_aeval_base {m : Fin 2 → ℕ} {P : ℕ}
    (v : Fin 2 → ℝ) (i : Fin 2) (hvi : 0 ≤ v i) {c : ℝ}
    (hvc : v i * m i ≤ c) (U : Polynomial K) (hU : U.natDegree ≤ m i*P) :
    Deg (scaledWt p v) (c*P) (Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) U) := by
  have he : scaledWt p v (i,(0:Fin s)) = v i := by simp [scaledWt,wt]
  have hp0 : 0 ≤ scaledWt p v (i,(0:Fin s)) := by simpa [he] using hvi
  have hh := deg_polynomial_aeval_X (scaledWt p v) (i,(0:Fin s)) hp0 U hU
  rw [he,Nat.cast_mul] at hh
  refine hh.mono ?_
  calc
    _ = (v i * m i)*P := by ring
    _ ≤ c*P := mul_le_mul_of_nonneg_right hvc (Nat.cast_nonneg _)

/-- A term after univariate remaindering along both base axes. -/
def wittRemainderTerm (a : Count.Exps s) (c : K) (U V : Polynomial K) :
    WP (Fin 2) s K :=
  Polynomial.aeval (X (0,0) : WP (Fin 2) s K) U * Polynomial.aeval (X (1,0) : WP (Fin 2) s K) V *
    monomial (slotTail a) c

theorem WBox.wittRemainderTerm {m : Fin 2 → ℕ} {P D : ℕ} {F : WP (Fin 2) s K}
    (hf : WBox p m ((D:ℝ)*P) F) {a : Count.Exps s} (ha : a ∈ F.support)
    (U V : Polynomial K) (hU : U.natDegree < m 0*P) (hV : V.natDegree < m 1*P) :
    WBox p m ((D+2:ℝ)*P) (Singmaster.wittRemainderTerm a (F.coeff a) U V) := by
  have hh := ((WBox.polynomial_aeval_base (p := p) (s := s) 0 U hU.le).mul
    (WBox.polynomial_aeval_base (p := p) (s := s) 1 V hV.le)).mul (hf.slotTail_monomial ha)
  unfold Singmaster.wittRemainderTerm
  convert hh using 1
  ring

theorem WBox.deg_scaledWt_wittRemainderTerm {m : Fin 2 → ℕ} {P D : ℕ} {F : WP (Fin 2) s K}
    (hf : WBox p m ((D:ℝ)*P) F) {a : Count.Exps s} (ha : a ∈ F.support)
    (U V : Polynomial K) (hU : U.natDegree < m 0*P) (hV : V.natDegree < m 1*P)
    (v : Fin 2 → ℝ) {ρ c : ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ρ)
    (hvc : ∀ i, v i * m i ≤ c) :
    Deg (scaledWt p v) ((ρ*D+2*c)*P) (Singmaster.wittRemainderTerm a (F.coeff a) U V) := by
  have h0 := deg_scaledWt_polynomial_aeval_base (p := p) (s := s) v 0 (hv 0).1 (hvc 0) U hU.le
  have h1 := deg_scaledWt_polynomial_aeval_base (p := p) (s := s) v 1 (hv 1).1 (hvc 1) V hV.le
  have h2 := hf.deg_scaledWt_slotTail_monomial ha v hv
  unfold Singmaster.wittRemainderTerm
  convert (h0.mul h1).mul h2 using 1
  ring

end Singmaster
