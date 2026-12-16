import OAI.NumberTheory.ABC.Witt.WeightsBasic

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α β K : Type*} [CommRing K] [Fintype α] [Fintype β]
variable {u : α → ℝ} {v : β → ℝ} {D : ℝ}

private def rightExps (m : α ⊕ β →₀ ℕ) : β →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp m).2

private theorem weight_eq_split (m : α ⊕ β →₀ ℕ) :
    Finsupp.weight (Sum.elim u v) m =
      (∑ i, (m (.inl i) : ℝ) * u i) + Finsupp.weight v (rightExps m) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finsupp.weight_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, rightExps,
    Finsupp.snd_sumFinsuppEquivProdFinsupp, nsmul_eq_mul]

private theorem aeval_monomial_drop (a : α → K) (m : α ⊕ β →₀ ℕ) (c : K) :
    aeval (Sum.elim (fun i => C (a i)) X) (monomial m c) =
      monomial (rightExps m) (c * ∏ i, a i ^ m (.inl i)) := by
  classical
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, algebraMap_eq, ← map_pow, ← map_prod]
  rw [← mul_assoc, ← map_mul]
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, C_mul_monomial, mul_one]
  congr 2
  change (∑ i, Finsupp.single i (rightExps m i)) = rightExps m
  rw [← Finsupp.sum_fintype (rightExps m) Finsupp.single Finsupp.single_zero]
  exact Finsupp.sum_single _

/-- Specializing the left block to constants does not increase the
weighted degree of the remaining block. -/
theorem deg_aeval_drop (hu : ∀ i, 0 ≤ u i) {P : MvPolynomial (α⊕β) K}
    (hP : Deg (Sum.elim u v) D P) (a : α → K) :
    Deg v D (aeval (Sum.elim (fun i => C (a i)) X) P) := by
  classical
  rw [P.as_sum, map_sum]
  apply Deg.sum
  intro m hm
  rw [aeval_monomial_drop]
  apply Deg.monomial
  have hd : Finsupp.weight (Sum.elim u v) m ≤ D := hP m hm
  rw [weight_eq_split] at hd
  have hn : 0 ≤ ∑ i, (m (.inl i) : ℝ) * u i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hu i))
  linarith

/-- The difference of two specializations kills every monomial independent
of the specialized block, and all remaining monomials lose at least one
unit of weight. No nonnegativity assumption is needed on the remaining axes. -/
theorem deg_aeval_drop_sub (hu : ∀ i, 1 ≤ u i) {P : MvPolynomial (α⊕β) K}
    (hP : Deg (Sum.elim u v) D P) (a b : α → K) :
    Deg v (D-1)
      (aeval (Sum.elim (fun i => C (a i)) X) P -
        aeval (Sum.elim (fun i => C (b i)) X) P) := by
  classical
  have he : aeval (Sum.elim (fun i => C (a i)) X) P -
      aeval (Sum.elim (fun i => C (b i)) X) P =
      ∑ m ∈ P.support, (aeval (Sum.elim (fun i => C (a i)) X) (monomial m (P.coeff m)) -
        aeval (Sum.elim (fun i => C (b i)) X) (monomial m (P.coeff m))) := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum]
    exact (Finset.sum_sub_distrib _ _).symm
  rw [he]
  apply Deg.sum
  intro m hm
  by_cases hz : ∀ i : α, m (.inl i) = 0
  · simp [aeval_monomial_drop, hz]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hg : 1 ≤ (m (.inl i) : ℝ) * u i := by
      have hi' : (1 : ℝ) ≤ (m (.inl i) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      simpa using mul_le_mul hi' (hu i) (by norm_num) (by positivity : 0 ≤ (m (.inl i) : ℝ))
    have hL : 1 ≤ ∑ j, (m (.inl j) : ℝ) * u j := hg.trans
      (Finset.single_le_sum (f:=fun j => (m (.inl j) : ℝ) * u j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hu j)))
        (Finset.mem_univ i))
    have hd : Finsupp.weight (Sum.elim u v) m ≤ D := hP m hm
    rw [weight_eq_split] at hd
    have hr : Finsupp.weight v (rightExps m) ≤ D-1 := by linarith
    rw [aeval_monomial_drop, aeval_monomial_drop]
    exact (Deg.monomial hr).sub (Deg.monomial hr)

theorem deg_aeval_drop_sub_zero (hu : ∀ i, 1 ≤ u i) {P : MvPolynomial (α⊕β) K}
    (hP : Deg (Sum.elim u v) D P) (a : α → K) :
    Deg v (D-1)
      (aeval (Sum.elim (fun i => C (a i)) X) P -
        aeval (Sum.elim (fun _ => C (0:K)) X) P) :=
  deg_aeval_drop_sub hu hP a (fun _ => 0)

end Singmaster.Growing.Graph
