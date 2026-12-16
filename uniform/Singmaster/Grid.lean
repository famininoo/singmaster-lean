import Singmaster.GridProof
import Singmaster.Nonvanishing
import Singmaster.TrueGrid

/-!
# The complete finite universal-multiplier lemma (manuscript §A.2)

The order of the quantifiers matters. The witness is an integer polynomial
selected *before* the characteristic, the field, the polynomial B, the
truncation order M, and the true point. The coefficient bounds in the
certificate are uniform in the characteristic and in B.

The hypotheses below impose no restriction on the prime support of t or
on the ratio of the two column indices. All size hypotheses are explicit.
-/

set_option autoImplicit false

open MvPolynomial
namespace Singmaster

/-- The integer form of weighted degree at most M - 3/4 for positive m,n. -/
def WeightedMargin (m n M : ℕ) (V : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ s ∈ V.support, 4*(s 0*n + s 1*m) + 3*(m*n) ≤ 4*M*(m*n)

theorem multiplier_margin {m n A M : ℕ} (hM : 2*cost A < M) :
    WeightedMargin m n M (multiplier ℤ m n A) := by
  intro s hs
  obtain ⟨h₀,h₁⟩ := multiplier_integral_degree m n A
  have h₀' := degreeOf_le_iff.mp h₀ _ hs
  have h₁' := degreeOf_le_iff.mp h₁ _ hs
  calc
    _ ≤ 4*((cost A*m)*n+(cost A*n)*m)+3*(m*n) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ h₀') (Nat.mul_le_mul_right _ h₁'))) _
    _ = (8*cost A+3)*(m*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- The bivariate elimination identity, with separate coordinate bounds. -/
def Certificate {K : Type*} [Field K] (m n A M : ℕ)
    (V B : MvPolynomial (Fin 2) K) : Prop :=
  ∃ (U : Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K)
    (Z : ℕ → MvPolynomial (Fin 2) K),
    (∀ i, U i ∈ box K (M*m) (M*n)) ∧
    (∀ j ≤ M, Z j ∈ box K ((cost A+A+M)*m) ((cost A+A+M)*n)) ∧
    V = (∑ i, U i * gridShifts m n B i) +
      ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(M-j) * Z j

/-- One integral polynomial works simultaneously on the entire rectangle. -/
theorem universal_grid
    {w t a b k l A m n D : ℕ}
    (h : Conflict w t (a,k) (b,l)) (ha : 0 < A)
    (hm : 2*A < m) (hmn : m ≤ n) (hn : n ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w) :
    ∃ V : MvPolynomial (Fin 2) ℤ,
      (V.degreeOf 0 ≤ cost A*m ∧ V.degreeOf 1 ≤ cost A*n) ∧
      (∀ M : ℕ, 2*cost A < M → WeightedMargin m n M V) ∧
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        eval (fun i : Fin 2 => if i=0 then (a:ℤ)+u else (b:ℤ)+v) V ≠ 0) ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K] [Infinite K] [CharP K p],
      10*n^2 < p → A*(a+b+4*(D*l)) < p →
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        MvPolynomial.map (Int.castRingHom K) V ∉ pointIdeal ((a:K)+u) ((b:K)+v)) ∧
      ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K (A*m) (A*n) →
        ∀ M : ℕ, Certificate m n A M (MvPolynomial.map (Int.castRingHom K) V) B := by
  refine ⟨multiplier ℤ m n A,multiplier_integral_degree m n A,
    fun _ hM => multiplier_margin hM,
    fun _ _ hu hv => multiplier_eval_int_ne_zero h ha hmn hn hu hv hw,?_⟩
  intro p _ K _ _ _ hp hp'
  rw [map_multiplier]
  exact ⟨fun _ _ hu hv => multiplier_not_mem_pointIdeal h ha hmn hn hu hv hw hp',
    fun B hB hbox M => universal_certificate p ha hm hmn hp B hB hbox M⟩

end Singmaster
