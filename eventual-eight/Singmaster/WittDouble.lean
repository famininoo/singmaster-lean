import Singmaster.WittGridResidual
import Singmaster.WittShift
import Singmaster.WittSource
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]
local notation "P" => p^(s-1)
local notation "Pℝ" => ((p:ℝ)^(s-1))

/-- Witt translation by one of the two-column certificate offsets. -/
def wDoubleShift {m n : ℕ} (i : Fin (3*m) × Fin (3*n)) :
    WP (Fin 2) s K →ₐ[K] WP (Fin 2) s K :=
  shift (p := p) ![(i.1.val : W p s K),(i.2.val : W p s K)]

/-- First factor of a term in the lifted double sum. -/
def wDoubleCoeff {m n : ℕ} (U : MvPolynomial (Fin 2) K) (i : Fin (3*m) × Fin (3*n))
    (R : WP (Fin 2) s K) : WP (Fin 2) s K :=
  wLift K s P U * wDoubleShift (p := p) i R

omit [CharP K p] in
/-- The first factor costs only the ordinary coefficient bound plus the
Witt elimination coefficient bound. -/
theorem wDoubleCoeff_box {m n t : ℕ} {d : ℝ} {U : MvPolynomial (Fin 2) K}
    (i : Fin (3*m) × Fin (3*n)) {R : WP (Fin 2) s K}
    (hU : U ∈ box K (t*m) (t*n)) (hR : WBox p ![m,n] d R) :
    WBox p ![m,n] (t*Pℝ+d) (wDoubleCoeff (p := p) U i R) := by
  have hUL := wLift_box (p := p) (s := s) («P» := P) hU
  have hR' : WBox p ![m,n] d (wDoubleShift (p := p) i R) :=
    hR.shift ![(i.1.val : W p s K),(i.2.val : W p s K)]
  simpa only [wDoubleCoeff,Nat.cast_pow] using hUL.mul hR'

omit [CharP K p] in
theorem wDoubleCoeff_box_standard {m n A t : ℕ} {U : MvPolynomial (Fin 2) K}
    (i : Fin (3*m) × Fin (3*n)) {R : WP (Fin 2) s K}
    (hU : U ∈ box K (t*m) (t*n)) (hR : WBox p ![m,n] ((A:ℝ)*Pℝ) R) :
    WBox p ![m,n] ((t+A:ℝ)*Pℝ) (wDoubleCoeff (p := p) U i R) := by
  rw [add_mul]
  exact wDoubleCoeff_box i hU hR

/-- Propagate the ordinary certificate through the base-slot lift and
substitute each translated elimination identity. -/
theorem exists_witt_double_certificate {m n A t : ℕ} {V B : MvPolynomial (Fin 2) K}
    (hc : Certificate m n A t V B)
    (f : WP (Fin 2) s K) (T : Finset (Fin 2 × Fin s →₀ ℕ))
    (R : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K)
    (h : wLift K s P B = ∑ a ∈ T, R a * invDeriv p a f) :
    ∃ (U : Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K)
      (Z : ℕ → MvPolynomial (Fin 2) K),
      (∀ i, U i ∈ box K (t*m) (t*n)) ∧
      (∀ j ≤ t, Z j ∈ box K ((cost A+A+t)*m) ((cost A+A+t)*n)) ∧
      wLift K s P V = wLift K s P (wGridResidual m n t Z) +
        ∑ i, ∑ a ∈ T, wDoubleCoeff (p := p) (U i) i (R a) *
          wDoubleShift (p := p) i (invDeriv p a f) := by
  obtain ⟨U,Z,hU,hZ,he⟩ := hc
  change V = (∑ i, U i * gridShifts m n B i) + wGridResidual m n t Z at he
  refine ⟨U,Z,hU,hZ,?_⟩
  rw [he,map_add,add_comm]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : wLift K s P (gridShifts m n B i) =
      ∑ a ∈ T, wDoubleShift (p := p) i (R a) * wDoubleShift (p := p) i (invDeriv p a f) :=
    gridShifts_base_pow_eq_shifted_invDeriv_sum B i f T R h
  rw [map_mul,hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [wDoubleCoeff,mul_assoc]

end Singmaster
