import Growing07.GraphGroup
import Mathlib.RingTheory.Ideal.Operations

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem coeff_trunc_of_lt {s : ℕ} (D : MvPolynomial σ R) {a : σ →₀ ℕ}
    (ha : a.degree < s) : (trunc s D).coeff a = D.coeff a := by
  simp [coeff_trunc, ha]

theorem coeff_trunc_of_le {s : ℕ} (D : MvPolynomial σ R) {a : σ →₀ ℕ}
    (ha : s ≤ a.degree) : (trunc s D).coeff a = 0 := by
  simp [coeff_trunc, Nat.not_lt.mpr ha]

private theorem prod_powers_mem (I : Ideal R) (h : σ → R) (hh : ∀ i, h i ∈ I)
    (b : σ →₀ ℕ) (t : Finset σ) :
    (∏ i ∈ t, h i ^ b i) ∈ I ^ (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hh i) _) ih

/-- Translation by ideal-valued coordinates preserves the decreasing
coefficient filtration of order `s`. -/
theorem coeff_translate_mem_pow (I : Ideal R) (h : σ → R) (hh : ∀ i, h i ∈ I)
    (s : ℕ) (F : MvPolynomial σ R)
    (hF : ∀ b, F.coeff b ∈ I ^ (s-b.degree)) (a : σ →₀ ℕ) :
    (translate h F).coeff a ∈ I ^ (s-a.degree) := by
  classical
  rw [coeff_translate, eval_eq]
  apply Submodule.sum_mem
  intro b _
  change coeff b (hasse a F) * _ ∈ _
  rw [coeff_hasse]
  have hC : ((b+a).choose a : R) * F.coeff (b+a) ∈ I ^ (s-(b+a).degree) :=
    Ideal.mul_mem_left _ _ (hF (b+a))
  have hP := prod_powers_mem I h hh b b.support
  rw [← Finsupp.degree_apply] at hP
  have hmul := Ideal.mul_mem_mul hC hP
  rw [← pow_add] at hmul
  apply Ideal.pow_le_pow_right (I:=I) _ hmul
  rw [map_add]
  omega

theorem graph_step_poly {s : ℕ} [NeZero s] (D : MvPolynomial σ R) (u h : σ → R) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly =
      trunc s (translate h (translate u D - trunc s (translate u D))) := by
  have hh : u+h + -u = h := by abel
  have ht : (translate (u+h) D).coeff = (translate h (translate u D)).coeff := by
    rw [translate_translate, add_comm h u]
  simp only [mul_poly, inv_poly, graph_poly, graph_u, map_neg, translate_translate, hh]
  ext a
  simp only [coeff_add_apply, coeff_neg, coeff_trunc, map_sub, coeff_sub, congrFun ht]
  split
  · abel
  · rename_i ha
    have hz : (translate h (trunc s (translate u D))).coeff a = 0 := by
      by_contra hne
      exact ha ((le_totalDegree (mem_support_iff.mpr hne)).trans_lt
        ((totalDegree_translate_le _ _).trans_lt (totalDegree_trunc_lt _)))
    simp only [hz, neg_zero, add_zero]

theorem coeff_graph_step_of_lt {s : ℕ} [NeZero s] (D : MvPolynomial σ R)
    (u h : σ → R) {a : σ →₀ ℕ} (ha : a.degree < s) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly.coeff a =
      (translate h (translate u D - trunc s (translate u D))).coeff a := by
  rw [graph_step_poly, coeff_trunc_of_lt _ ha]

theorem coeff_graph_step_mem_pow {s : ℕ} [NeZero s] (I : Ideal R) (h : σ → R)
    (hh : ∀ i, h i ∈ I) (D : MvPolynomial σ R) (u : σ → R) (a : σ →₀ ℕ) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly.coeff a ∈ I ^ (s-a.degree) := by
  have hF (b : σ →₀ ℕ) :
      (translate u D-trunc s (translate u D)).coeff b ∈ I ^ (s-b.degree) := by
    by_cases hb : b.degree < s
    · simp only [coeff_sub, coeff_trunc_of_lt _ hb, sub_self]
      exact Ideal.zero_mem _
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hb), pow_zero, Ideal.one_eq_top]
      trivial
  rw [graph_step_poly]
  by_cases ha : a.degree < s
  · rw [coeff_trunc_of_lt _ ha]
    exact coeff_translate_mem_pow I h hh s _ hF a
  · rw [coeff_trunc_of_le _ (Nat.le_of_not_gt ha)]
    exact Ideal.zero_mem _

/-- A decreasing multiplicative filtration can replace ideal powers. -/
theorem coeff_translate_mem_filtration (V : ℕ → Ideal R) (hV₀ : V 0 = ⊤)
    (hVmul : ∀ i j, V i * V j ≤ V (i+j)) (hVanti : Antitone V)
    (h : σ → R) (hh : ∀ i, h i ∈ V 1) (s : ℕ) (F : MvPolynomial σ R)
    (hF : ∀ b, F.coeff b ∈ V (s-b.degree)) (a : σ →₀ ℕ) :
    (translate h F).coeff a ∈ V (s-a.degree) := by
  classical
  have hp (n : ℕ) : (V 1)^n ≤ V n := by
    induction n with
    | zero => simp [hV₀]
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul' ih le_rfl).trans (hVmul n 1)
  rw [coeff_translate, eval_eq]
  apply Submodule.sum_mem
  intro b _
  change coeff b (hasse a F) * _ ∈ _
  rw [coeff_hasse]
  have hC : ((b+a).choose a : R) * F.coeff (b+a) ∈ V (s-(b+a).degree) :=
    Ideal.mul_mem_left _ _ (hF (b+a))
  have hP := prod_powers_mem (V 1) h hh b b.support
  rw [← Finsupp.degree_apply] at hP
  have hmul := hVmul _ _ (Ideal.mul_mem_mul hC (hp _ hP))
  apply hVanti _ hmul
  rw [map_add]
  omega

theorem coeff_graph_step_mem_filtration {s : ℕ} [NeZero s]
    (V : ℕ → Ideal R) (hV₀ : V 0 = ⊤) (hVmul : ∀ i j, V i * V j ≤ V (i+j))
    (hVanti : Antitone V) (h : σ → R) (hh : ∀ i, h i ∈ V 1)
    (D : MvPolynomial σ R) (u : σ → R) (a : σ →₀ ℕ) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly.coeff a ∈ V (s-a.degree) := by
  have hF (b : σ →₀ ℕ) :
      (translate u D-trunc s (translate u D)).coeff b ∈ V (s-b.degree) := by
    by_cases hb : b.degree < s
    · simp only [coeff_sub, coeff_trunc_of_lt _ hb, sub_self]
      exact Ideal.zero_mem _
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hb), hV₀]
      trivial
  rw [graph_step_poly]
  by_cases ha : a.degree < s
  · rw [coeff_trunc_of_lt _ ha]
    exact coeff_translate_mem_filtration V hV₀ hVmul hVanti h hh s _ hF a
  · rw [coeff_trunc_of_le _ (Nat.le_of_not_gt ha)]
    exact Ideal.zero_mem _

end Singmaster.Growing.Graph
