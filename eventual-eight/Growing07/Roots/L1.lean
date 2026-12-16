import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The coefficient 1-norm is the upstream OAI MvPolynomial norm at all
radii one.  The univariate specialization uses the canonical one-variable
equivalence; it is not a new norm instance. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ ι : Type*}

def l1 (p : MvPolynomial σ ℤ) : ℝ := ∑ m ∈ p.support, |((p.coeff m : ℤ) : ℝ)|

theorem l1_eq_norm (p : MvPolynomial σ ℤ) : l1 p = ‖p‖ := by
  rw [norm_eq_sum]
  exact sum_congr rfl fun _ _ => (Int.norm_eq_abs _).symm

theorem l1_nonneg (p : MvPolynomial σ ℤ) : 0 ≤ l1 p := by
  rw [l1_eq_norm]; exact norm_nonneg _

theorem l1_add_le (p q : MvPolynomial σ ℤ) : l1 (p+q) ≤ l1 p + l1 q := by
  simp only [l1_eq_norm]; exact norm_add_le _ _

theorem l1_mul_le (p q : MvPolynomial σ ℤ) : l1 (p*q) ≤ l1 p * l1 q := by
  simp only [l1_eq_norm]; exact norm_mul_le _ _

theorem l1_pow_le (p : MvPolynomial σ ℤ) (n : ℕ) : l1 (p^n) ≤ l1 p ^ n := by
  simp only [l1_eq_norm]; exact norm_pow_le _ _

theorem l1_sum_le (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  simp only [l1_eq_norm]; exact norm_sum_le _ _

theorem coeff_le_l1 (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) : |((p.coeff m : ℤ) : ℝ)| ≤ l1 p := by
  rw [l1_eq_norm,← Int.norm_eq_abs]
  exact norm_coeff_le m p

def ul1 (p : Polynomial ℤ) : ℝ := ‖(uniqueAlgEquiv ℤ Unit).symm p‖

private theorem coeff_as_one (p : Polynomial ℤ) (m : Unit →₀ ℕ) :
    MvPolynomial.coeff m ((uniqueAlgEquiv ℤ Unit).symm p) = p.coeff (m default) :=
  coeff_uniqueAlgEquiv_symm ℤ p m

theorem ul1_eq_sum (p : Polynomial ℤ) : ul1 p = ∑ j ∈ p.support, |(p.coeff j : ℝ)| := by
  rw [ul1,← l1_eq_norm,l1]
  refine sum_bij (fun m _ => m default) ?_ ?_ ?_ ?_
  · intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_uniqueAlgEquiv_symm] at hm
    exact Polynomial.mem_support_iff.mpr hm
  · intro x _ y _ h
    rw [Finsupp.unique_single x,Finsupp.unique_single y,h]
  · intro j hj
    refine ⟨Finsupp.single default j,?_,Finsupp.single_eq_same⟩
    rw [MvPolynomial.mem_support_iff,coeff_uniqueAlgEquiv_symm,Finsupp.single_eq_same]
    exact Polynomial.mem_support_iff.mp hj
  · intro m _
    rw [coeff_as_one]

theorem ul1_nonneg (p : Polynomial ℤ) : 0 ≤ ul1 p := norm_nonneg _

theorem coeff_le_ul1 (p : Polynomial ℤ) (j : ℕ) : |(p.coeff j : ℝ)| ≤ ul1 p := by
  have h := coeff_le_l1 ((uniqueAlgEquiv ℤ Unit).symm p) (Finsupp.single default j)
  rw [coeff_as_one,Finsupp.single_eq_same,l1_eq_norm] at h
  exact h

theorem ul1_eq_range {p : Polynomial ℤ} {n : ℕ} (h : p.natDegree < n) :
    ul1 p = ∑ j ∈ range n, |(p.coeff j : ℝ)| := by
  rw [ul1_eq_sum]
  apply sum_subset
  · intro j hj
    exact mem_range.mpr ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans_lt h)
  · intro j _ hj
    simp [Polynomial.notMem_support_iff.mp hj]

theorem ul1_le_of_coeff {p : Polynomial ℤ} {n : ℕ} {B : ℝ} (h : p.natDegree < n)
    (hb : ∀ j < n, |(p.coeff j : ℝ)| ≤ B) : ul1 p ≤ n * B := by
  rw [ul1_eq_range h]
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range n) (fun j => |(p.coeff j : ℝ)|) B
      (fun j hj => hb j (mem_range.mp hj))

theorem ul1_add_le (p q : Polynomial ℤ) : ul1 (p+q) ≤ ul1 p + ul1 q := by
  simp only [ul1, map_add]; exact norm_add_le _ _

theorem ul1_sub_le (p q : Polynomial ℤ) : ul1 (p-q) ≤ ul1 p + ul1 q := by
  simp only [ul1, map_sub]; exact norm_sub_le _ _

theorem ul1_mul_le (p q : Polynomial ℤ) : ul1 (p*q) ≤ ul1 p * ul1 q := by
  simp only [ul1, map_mul]; exact norm_mul_le _ _

theorem ul1_pow_le (p : Polynomial ℤ) (n : ℕ) : ul1 (p^n) ≤ ul1 p ^ n := by
  simp only [ul1, map_pow]; exact norm_pow_le _ _

theorem ul1_sum_le (s : Finset ι) (f : ι → Polynomial ℤ) :
    ul1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ul1 (f i) := by
  simp only [ul1, map_sum]; exact norm_sum_le _ _

theorem ul1_prod_le (s : Finset ι) (f : ι → Polynomial ℤ) :
    ul1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ul1 (f i) := by
  simp only [ul1, map_prod]; exact norm_prod_le _ _

@[simp] theorem ul1_C (a : ℤ) : ul1 (Polynomial.C a) = |(a:ℝ)| := by
  rw [ul1_eq_range (n:=1) (by simp)]
  simp

@[simp] theorem ul1_X : ul1 (Polynomial.X : Polynomial ℤ) = 1 := by
  rw [ul1_eq_range (n:=2) (by simp)]
  simp [sum_range_succ]

@[simp] theorem ul1_zero : ul1 (0 : Polynomial ℤ) = 0 := by
  simp [ul1]

@[simp] theorem ul1_one : ul1 (1 : Polynomial ℤ) = 1 := by
  simp [ul1]

end Singmaster.Growing.Roots
