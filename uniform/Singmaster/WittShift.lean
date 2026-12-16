import Singmaster.ShiftLift
import OAI.NumberTheory.ABC.Witt.Translate
import OAI.NumberTheory.ABC.Witt.Eval
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

/-- On base-slot powers, integer Witt translations commute with the ordinary
two-axis translation. -/
theorem shift_base_pow_aeval_int (h₀ h₁ : ℤ) (B : MvPolynomial (Fin 2) K) :
    shift (p := p) ![(h₀ : W p s K),(h₁ : W p s K)]
      (aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B) =
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
      (shift₂ (h₀:K) (h₁:K) B) := by
  let A : MvPolynomial (Fin 2) K →ₐ[K] WP (Fin 2) s K := aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
  let z : Fin 2 → W p s K := ![(h₀ : W p s K),(h₁ : W p s K)]
  have hz (j : Fin 2) : shift z (X (j,(0:Fin s))) = C (W.base (z j)) + X (j,0) := by
    rw [shift_X, ← W.base_apply, map_add, base_wx]
    rfl
  have hcomp : (shift z).comp A = A.comp (shift₂ (h₀:K) (h₁:K)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    have hh : ∀ a : ℤ, (C (a:K) : WP (Fin 2) s K)^(p^(s-1)) = C (a:K) := by
      intro a
      exact map_intCast (iterateFrobenius (WP (Fin 2) s K) p (s-1)) a
    fin_cases j
    · change shift z (A (X 0)) = A (shift₂ (h₀:K) (h₁:K) (X 0))
      simp only [A, aeval_X, shift₂_X_zero, map_add, aeval_C, algebraMap_eq,
        map_pow, hz]
      rw [show W.base (z 0) = (h₀:K) by simp [z],
        add_pow_char_pow, hh, add_comm]
    · change shift z (A (X 1)) = A (shift₂ (h₀:K) (h₁:K) (X 1))
      simp only [A, aeval_X, shift₂_X_one, map_add, aeval_C, algebraMap_eq,
        map_pow, hz]
      rw [show W.base (z 1) = (h₁:K) by simp [z],
        add_pow_char_pow, hh, add_comm]
  exact DFunLike.congr_fun hcomp B

theorem shift_base_pow_aeval (h₀ h₁ : ℕ) (B : MvPolynomial (Fin 2) K) :
    shift (p := p) ![(h₀ : W p s K),(h₁ : W p s K)]
      (aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B) =
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
      (shift₂ (h₀:K) (h₁:K) B) := by
  simpa only [Int.cast_natCast] using (shift_base_pow_aeval_int (p := p) (s := s) (h₀:ℤ) (h₁:ℤ) B)

theorem shift_base_pow_aeval_gridShifts {m n : ℕ} (B : MvPolynomial (Fin 2) K)
    (i : Fin (3*m) × Fin (3*n)) :
    shift (p := p) ![(i.1.val : W p s K),(i.2.val : W p s K)]
      (aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B) =
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
      (gridShifts m n B i) :=
  shift_base_pow_aeval i.1.val i.2.val B

/-- Translate a base-power presentation term by term. -/
theorem gridShifts_base_pow_eq_shifted_invDeriv_sum {m n : ℕ}
    (B : MvPolynomial (Fin 2) K) (i : Fin (3*m) × Fin (3*n))
    (f : WP (Fin 2) s K) (T : Finset (Fin 2 × Fin s →₀ ℕ)) (R : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K)
    (h : aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B =
      ∑ a ∈ T, R a * invDeriv p a f) :
    let z : Fin 2 → W p s K := ![(i.1.val : W p s K),(i.2.val : W p s K)]
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) (gridShifts m n B i) =
      ∑ a ∈ T, shift z (R a) * shift z (invDeriv p a f) := by
  dsimp only
  rw [← shift_base_pow_aeval_gridShifts B i, h, map_sum]
  simp only [map_mul]

omit [NeZero s] in
/-- Evaluation of an integer-coefficient polynomial commutes with every
iterated Frobenius, even when the coordinates are outside the prime field. -/
theorem eval_int_mapped_pow {τ : Type*} (B : MvPolynomial τ ℤ) (x : τ → K) (k : ℕ) :
    eval (fun j => x j ^ (p^k)) (MvPolynomial.map (Int.castRingHom K) B) =
      (eval x (MvPolynomial.map (Int.castRingHom K) B))^(p^k) := by
  simp only [eval_map]
  let F := iterateFrobenius K p k
  have h : eval₂Hom (Int.castRingHom K) (fun j => x j ^ (p^k)) =
      F.comp (eval₂Hom (Int.castRingHom K) x) := by
    apply ringHom_ext
    · intro c
      rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
      exact (map_intCast F c).symm
    · intro j
      rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h B

omit [NeZero s] in
theorem eval_int_mapped_base_pow_ne_zero {τ : Type*} (B : MvPolynomial τ ℤ) (x : τ → K)
    (h : eval x (MvPolynomial.map (Int.castRingHom K) B) ≠ 0) :
    eval (fun j => x j ^ (p^(s-1))) (MvPolynomial.map (Int.castRingHom K) B) ≠ 0 := by
  rw [eval_int_mapped_pow]
  exact pow_ne_zero _ h

end Singmaster
