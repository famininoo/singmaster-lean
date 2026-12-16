import Singmaster.WittTail
import Mathlib.Algebra.MvPolynomial.Expand

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ] {s : ℕ} [NeZero s]

/-- The quotient of each base-slot exponent by the chosen positive stride. -/
def baseQuotExps (P : ℕ) (a : σ × Fin s →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a (i,0) / P)

/-- Remove complete strides from the base slots, keeping all higher slots. -/
def baseRemExps (P : ℕ) (a : σ × Fin s →₀ ℕ) : σ × Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i.2 = 0 then a i % P else a i)

@[simp] theorem baseQuotExps_apply (P : ℕ) (a : σ × Fin s →₀ ℕ) (i : σ) :
    baseQuotExps P a i = a (i,0)/P := by simp [baseQuotExps]

@[simp] theorem baseRemExps_apply (P : ℕ) (a : σ × Fin s →₀ ℕ) (i : σ × Fin s) :
    baseRemExps P a i = if i.2 = 0 then a i % P else a i := by simp [baseRemExps]

omit [Fintype σ] in
private theorem base_encode_injective : Function.Injective (fun i : σ => (i,(0:Fin s))) :=
  fun _ _ he => congrArg Prod.fst he

theorem monomial_eq_base_rem_mul_quot {K : Type*} [CommRing K] (P : ℕ)
    (a : σ × Fin s →₀ ℕ) (c : K) :
    monomial a c = monomial (baseRemExps P a) c *
      aeval (fun i => (X (i,(0:Fin s)) : WP σ s K)^P) (monomial (baseQuotExps P a) (1:K)) := by
  have hh : aeval (fun i => (X (i,(0:Fin s)) : WP σ s K)^P) =
      (rename (fun i => (i,(0:Fin s)))).comp (expand P) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [hh, AlgHom.comp_apply, expand_monomial, rename_monomial, monomial_mul_monomial, mul_one]
  apply congrArg (fun m => monomial m c)
  apply Finsupp.ext
  rintro ⟨i,j⟩
  by_cases hj : j = 0
  · subst j
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective base_encode_injective]
    simpa [nsmul_eq_mul] using (Nat.mod_add_div (a (i,0)) P).symm
  · have hnr : (i,j) ∉ Set.range (fun i : σ => (i,(0:Fin s))) := by
      rintro ⟨x,hx⟩
      exact hj (congrArg Prod.snd hx).symm
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnr]
    simp [hj]

private theorem weight_as_sum_real {η : Type*} [Fintype η] [DecidableEq η]
    (w : η → ℝ) (a : η →₀ ℕ) : Finsupp.weight w a = ∑ i, (a i:ℝ)*w i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [nsmul_eq_mul]

theorem weight_energy_baseRemExps (p P : ℕ) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (energy p) (baseRemExps P a) = Finsupp.weight (energy p) a := by
  classical
  rw [weight_as_sum_real, weight_as_sum_real]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases hj : j = 0
  · subst j
    simp [energy]
  · simp [hj]

theorem weight_wt_baseRemExps_le (p P : ℕ) (hP : 0 < P) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) (baseRemExps P a) ≤
      Finsupp.weight (energy p) a + (Fintype.card σ : ℝ)*(P-1:ℕ) := by
  classical
  rw [weight_as_sum_real, weight_as_sum_real]
  have hm : (∑ i : σ × Fin s, (if i.2 = 0 then ((P-1:ℕ):ℝ) else 0)) =
      (Fintype.card σ : ℝ)*(P-1:ℕ) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', nsmul_eq_mul]
  rw [← hm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  by_cases hj : j = 0
  · subst j
    have hmod : (a (i,0)) % P ≤ P-1 := by have := Nat.mod_lt (a (i,0)) hP; omega
    simpa [wt,energy] using (Nat.cast_le.mpr hmod : (((a (i,0)) % P : ℕ):ℝ) ≤ (P-1:ℕ))
  · simp only [baseRemExps_apply, hj, ite_false, add_zero]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hj'' : (1:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hj'
    change (p:ℝ)^j.val ≤ (j.val:ℝ)*(p:ℝ)^j.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj'' (pow_nonneg (Nat.cast_nonneg _) _)

theorem weight_baseQuotExps_scaledWt (p P : ℕ) (a : σ × Fin s →₀ ℕ)
    (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (P:ℝ) * Finsupp.weight v (baseQuotExps P a) ≤
      Finsupp.weight (scaledWt p v) a := by
  classical
  rw [weight_as_sum_real, weight_as_sum_real, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  have hdiv : (P:ℝ) * (baseQuotExps P a i : ℝ) ≤ (a (i,0):ℝ) := by
    rw [baseQuotExps_apply, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  calc
    _ ≤ (a (i,0):ℝ)*v i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (hv i)
    _ = (a (i,0):ℝ)*scaledWt p v (i,0) := by simp [scaledWt,wt]
    _ ≤ ∑ j : Fin s, (a (i,j):ℝ)*scaledWt p v (i,j) :=
      Finset.single_le_sum (f := fun j : Fin s => (a (i,j):ℝ)*scaledWt p v (i,j))
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (scaledWt_nonneg p hv (i,j)))
        (Finset.mem_univ (0:Fin s))

end Singmaster
