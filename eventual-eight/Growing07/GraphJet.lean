import OAI.NumberTheory.ABC.Witt.WeightsBasic

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Classical

variable {σ τ K : Type*} [CommRing K]
variable {w : σ → ℝ} {u : τ → ℝ} {d : ℝ}

/-- Substituting weight-filtered variables preserves the weight lower bound
of a monomial. No sign condition on either weight is necessary. -/
theorem low_aeval_monomial (f : σ → MvPolynomial τ K) (hf : ∀ i, Low u (w i) (f i))
    (m : σ →₀ ℕ) (c : K) :
    Low u (Finsupp.weight w m) (aeval f (monomial m c)) := by
  rw [aeval_monomial, algebraMap_eq]
  apply Low.C_mul
  have hprod : Low u (∑ i ∈ m.support, (m i:ℝ)*w i)
      (∏ i ∈ m.support, f i ^ m i) :=
    Low.prod (fun i _ => (hf i).pow (m i))
  simpa only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, nsmul_eq_mul] using hprod

/-- A high-weight tail cannot contribute a term at or below the cutoff after
a weight-filtered substitution. -/
theorem high_aeval (f : σ → MvPolynomial τ K) (hf : ∀ i, Low u (w i) (f i))
    {P : MvPolynomial σ K} (hP : High w d P) : High u d (aeval f P) := by
  rw [P.as_sum, map_sum]
  apply OnSupp.sum
  intro m hm
  exact (low_aeval_monomial f hf m (P.coeff m)).high (hP m hm)

theorem coeff_aeval_eq_of_low (f : σ → MvPolynomial τ K) (hf : ∀ i, Low u (w i) (f i))
    {P Q : MvPolynomial σ K} (hPQ : ∀ m, Finsupp.weight w m ≤ d → P.coeff m = Q.coeff m)
    (k : τ →₀ ℕ) (hk : Finsupp.weight u k ≤ d) :
    (aeval f P).coeff k = (aeval f Q).coeff k := by
  have hsub : High w d (P-Q) := by
    intro m hm
    apply lt_of_not_ge
    intro hn
    exact mem_support_iff.mp hm (by rw [coeff_sub, hPQ m hn, sub_self])
  have hhigh := high_aeval f hf hsub
  apply sub_eq_zero.mp
  by_contra hn
  have hs : k ∈ (aeval f (P-Q)).support := mem_support_iff.mpr (by
    simpa only [map_sub, coeff_sub] using hn)
  exact (not_lt_of_ge hk) (hhigh k hs)

/-- The low-weight projection, written as a sum over a finite cover of its indices. -/
theorem keep_weight_eq_sum (P : MvPolynomial σ K) (T : Finset (σ →₀ ℕ))
    (hT : ∀ m, Finsupp.weight w m ≤ d → m ∈ T) :
    keep (fun m => Finsupp.weight w m ≤ d) P =
      ∑ m ∈ T.filter (fun m => Finsupp.weight w m ≤ d), monomial m (P.coeff m) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_keep]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases hm : Finsupp.weight w m ≤ d
  · simp [hm, hT m hm]
  · simp [hm]

/-- On a finite set covering the low-weight indices, take the coefficients
of substituted monomials against the input coefficients. High-weight
indices may be included: their contributions are zero. -/
theorem coeff_aeval_eq_sum_of_low (f : σ → MvPolynomial τ K)
    (hf : ∀ i, Low u (w i) (f i)) (P : MvPolynomial σ K)
    (T : Finset (σ →₀ ℕ)) (hT : ∀ m, Finsupp.weight w m ≤ d → m ∈ T)
    (k : τ →₀ ℕ) (hk : Finsupp.weight u k ≤ d) :
    (aeval f P).coeff k = ∑ m ∈ T, P.coeff m * (aeval f (monomial m (1:K))).coeff k := by
  have hPQ : ∀ m, Finsupp.weight w m ≤ d →
      P.coeff m = (keep (fun m => Finsupp.weight w m ≤ d) P).coeff m := by
    intro m hm
    rw [coeff_keep, ite_eq_left hm]
  rw [coeff_aeval_eq_of_low f hf hPQ k hk, keep_weight_eq_sum P T hT, map_sum, coeff_sum]
  have he (m : σ →₀ ℕ) :
      (aeval f (monomial m (P.coeff m))).coeff k =
        P.coeff m * (aeval f (monomial m (1:K))).coeff k := by
    have hm : monomial m (P.coeff m) = C (P.coeff m) * monomial m 1 := by rw [C_mul_monomial, mul_one]
    simp only [hm, map_mul, aeval_C, algebraMap_eq, coeff_C_mul]
  simp_rw [he]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m _ hm
  have hd : d < Finsupp.weight w m := lt_of_not_ge (fun h => hm (Finset.mem_filter.mpr ⟨hT m h,h⟩))
  have hz : (aeval f (monomial m (1:K))).coeff k = 0 :=
    (low_aeval_monomial f hf m (1:K)).coeff_eq_zero (hk.trans_lt hd)
  exact mul_eq_zero_of_right _ hz

/-- A canonical finite indexing set for a low-weight projection when all
weights are positive. -/
def weightLeFinset [Finite σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finset (σ →₀ ℕ) :=
  letI : Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := finite_weight_le hw d
  letI := Fintype.ofFinite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}
  (Finset.univ : Finset {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_weightLeFinset [Finite σ] (hw : ∀ i, 0 < w i) (m : σ →₀ ℕ) :
    m ∈ weightLeFinset w hw d ↔ Finsupp.weight w m ≤ d := by
  classical
  simp [weightLeFinset]

end Singmaster.Growing.Graph
