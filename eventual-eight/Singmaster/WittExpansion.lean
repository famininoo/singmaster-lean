import Singmaster.MonicExpansion
import Singmaster.WittTail
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

def wAxisChunk (K : Type*) [Field K] (s : ℕ) [NeZero s]
    (i : Fin 2) (m P : ℕ) : WP (Fin 2) s K :=
  (∏ j : Fin m, (X (i,0) - C (j.val:K)))^P

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

/-- Expand both base exponents into powers of the corresponding axis chunk,
without changing the positive-slot monomial. -/
theorem exists_witt_axis_expansion (m n C₀ P : ℕ) (hm : 0 < m) (hn : 0 < n) (hP : 0 < P)
    (F : WP (Fin 2) s K) (hF : WBox p ![m,n] ((C₀:ℝ)*P) F) :
    ∃ U V : Count.Exps s → ℕ → Polynomial K,
      (∀ a ∈ F.support, ∀ j ≤ C₀, (U a j).natDegree < m*P ∧ (V a j).natDegree < n*P) ∧
      F = ∑ a ∈ F.support, ∑ j ∈ Finset.range (C₀+1), ∑ k ∈ Finset.range (C₀+1),
        (wAxisChunk K s 0 m P)^j * (wAxisChunk K s 1 n P)^k *
          (Polynomial.aeval (X (0,0) : WP (Fin 2) s K) (U a j) *
            Polynomial.aeval (X (1,0) : WP (Fin 2) s K) (V a k) *
              monomial (slotTail a) (F.coeff a)) := by
  classical
  have hExp (i : Fin 2) (u : ℕ) (hu : 0 < u) (he : ![m,n] i = u) (a : ↥F.support) :
      ∃ T : ℕ → Polynomial K, (∀ j ≤ C₀, (T j).natDegree < u*P) ∧
        X (i,(0:Fin s))^(a.val (i,0)) =
          ∑ j ∈ Finset.range (C₀+1), (wAxisChunk K s i u P)^j *
            Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) (T j) := by
    have hb := hF.base_exponent_le a.property i
    rw [he] at hb
    have hhu : a.val (i,0) < (C₀+1)*(u*P) := by
      calc
        _ ≤ C₀*P*u := hb
        _ = C₀*(u*P) := by ring
        _ < C₀*(u*P) + u*P := Nat.lt_add_of_pos_right (Nat.mul_pos hu hP)
        _ = _ := by ring
    simpa only [wAxisChunk,algebraMap_eq] using
      (exists_eval_gridPoly_pow_expansion (K := K) (X (i,(0:Fin s)) : WP (Fin 2) s K)
        u P (a.val (i,0)) C₀ hu hP hhu)
  choose U₀ hU₀ hUe using hExp 0 m hm rfl
  choose V₀ hV₀ hVe using hExp 1 n hn rfl
  let U (a : Count.Exps s) (j : ℕ) := if ha : a ∈ F.support then U₀ ⟨a,ha⟩ j else 0
  let V (a : Count.Exps s) (j : ℕ) := if ha : a ∈ F.support then V₀ ⟨a,ha⟩ j else 0
  refine ⟨U,V,?_,?_⟩
  · intro a ha j hj
    simpa only [U,V,dite_eq_left ha] using And.intro (hU₀ ⟨a,ha⟩ j hj) (hV₀ ⟨a,ha⟩ j hj)
  · conv_lhs => rw [expand_two_base_slots F]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hUe ⟨a,ha⟩, hVe ⟨a,ha⟩, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [U,V,dite_eq_left ha]
    ring

end Singmaster
