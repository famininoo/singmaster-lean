import Growing07.Roots.Flat
import Growing07.Roots.L1
import Mathlib.Data.Nat.Choose.Bounds

/-! Explicit, s-only degree and height constants for the bivariate flat chart.
A single budget controls the X-degree in units of U, W-degree in units of
one, and coefficient 1-norm logarithm in units of log B. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace Newton
local notation "Biv" => MvPolynomial (Fin 2) ℤ

structure Budget (U : ℕ) (B : ℝ) (n : ℕ) (P : Biv) : Prop where
  first : degreeOf 0 P ≤ n*U
  second : degreeOf 1 P ≤ n
  size : ‖P‖ ≤ B^n

structure Scale (s U : ℕ) (B : ℝ) : Prop where
  two : 2 ≤ B
  len : (8:ℝ)*U + 1 ≤ B
  cut : (s:ℝ) ≤ B

theorem Scale.one {s U : ℕ} {B : ℝ} (h : Scale s U B) : 1 ≤ B := by
  linarith [h.two]

variable {s U n m : ℕ} {B : ℝ} {P Q : Biv}

theorem Budget.raise (h : Budget U B n P) (hB : 1 ≤ B) (hm : n ≤ m) :
    Budget U B m P :=
  ⟨h.first.trans (Nat.mul_le_mul_right _ hm),h.second.trans hm,
    h.size.trans (pow_le_pow_right₀ hB hm)⟩

theorem Budget.mul (hp : Budget U B n P) (hq : Budget U B m Q) :
    Budget U B (n+m) (P*Q) := by
  refine ⟨?_,?_,?_⟩
  · rw [add_mul]
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hp.first hq.first)
  · exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hp.second hq.second)
  · rw [pow_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul hp.size hq.size (norm_nonneg _) ((norm_nonneg _).trans hp.size))

theorem Budget.sub (hp : Budget U B n P) (hq : Budget U B m Q) (hB : 2 ≤ B) :
    Budget U B (n+m+1) (P-Q) := by
  have hn := hp.raise (by linarith) (Nat.le_add_right n m)
  have hm := hq.raise (by linarith) (Nat.le_add_left m n)
  refine ⟨?_,?_,?_⟩
  · exact (degreeOf_sub_le _ _ _).trans
      ((max_le hn.first hm.first).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  · exact (degreeOf_sub_le _ _ _).trans
      ((max_le hn.second hm.second).trans (Nat.le_succ _))
  · rw [pow_succ]
    exact (norm_sub_le _ _).trans ((add_le_add hn.size hm.size).trans
      (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hB ((norm_nonneg _).trans hn.size)))

theorem Budget.pow (hp : Budget U B n P) (j : ℕ) :
    Budget U B (j*n) (P^j) := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hp.first)
  · exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hp.second)
  · rw [mul_comm j n,pow_mul]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hp.size _)

theorem budget_sum {f : ℕ → Biv} (h : ∀ j < m, Budget U B n (f j)) (hm : (m:ℝ) ≤ B) :
    Budget U B (n+1) (∑ j ∈ range m, f j) := by
  refine ⟨?_,?_,?_⟩
  · exact (degreeOf_sum_le _ _ _).trans ((Finset.sup_le (fun j hj => (h j (mem_range.mp hj)).first)).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  · exact (degreeOf_sum_le _ _ _).trans ((Finset.sup_le (fun j hj => (h j (mem_range.mp hj)).second)).trans
      (Nat.le_succ _))
  · have hsum := sum_le_card_nsmul (range m) (fun j => ‖f j‖) (B^n)
      (fun j hj => (h j (mem_range.mp hj)).size)
    rw [card_range,nsmul_eq_mul,mul_comm] at hsum
    have : 0 ≤ B := (Nat.cast_nonneg _).trans hm
    rw [pow_succ]
    exact (norm_sum_le _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left hm (by positivity)))

theorem budget_zero : Budget U B 0 0 := by constructor <;> simp

theorem budget_one : Budget U B 0 1 := by constructor <;> simp

theorem budget_W (hB : 1 ≤ B) : Budget U B 1 (X 1) := by
  constructor
  · rw [degreeOf_X_of_ne (by decide : (0:Fin 2) ≠ 1)]; omega
  · simp
  · simpa only [norm_X,pow_one] using hB

structure Input (U : ℕ) (B : ℝ) (A : Polynomial ℤ) : Prop where
  degree : A.natDegree ≤ 8*U
  size : ∀ j, |(A.coeff j : ℝ)| ≤ B^2

variable {A Q₀ : Polynomial ℤ}

theorem input (hB : 1 ≤ B) (hd : A.natDegree ≤ 8*U) (hn : ul1 A ≤ B) :
    Input U B A :=
  ⟨hd,fun j => (coeff_le_ul1 A j).trans
    (hn.trans (by simpa using pow_le_pow_right₀ hB (by decide : 1 ≤ 2)))⟩

theorem input_deriv (h : Scale s U B) (hd : A.natDegree ≤ 8*U) (hn : ul1 A ≤ B) :
    Input U B (Polynomial.derivative A) := by
  refine ⟨(Polynomial.natDegree_derivative_le _).trans (by omega),?_⟩
  intro j
  rw [Polynomial.coeff_derivative]
  by_cases hj : j+1 ≤ 8*U
  · push_cast
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity),sq]
    have hj' : (j:ℝ)+1 ≤ 8*U := by exact_mod_cast hj
    exact mul_le_mul ((coeff_le_ul1 _ _).trans hn) (hj'.trans (by linarith [h.len]))
      (by positivity) (by linarith [h.two])
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,Int.cast_zero,abs_zero]
    exact sq_nonneg _

theorem Input.hasse_size (h : Input U B A) (hs : Scale s U B) {j : ℕ} (hj : j < s) (m : ℕ) :
    |((Polynomial.hasseDeriv j A).coeff m : ℝ)| ≤ B^(s+2) := by
  rw [Polynomial.hasseDeriv_coeff]
  have hpos : 0 ≤ B := by linarith [hs.two]
  by_cases hm : m+j ≤ 8*U
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_add]
    have hc : (((m+j).choose j):ℝ) ≤ ((m:ℝ)+j)^j := by exact_mod_cast Nat.choose_le_pow (m+j) j
    have hm' : (m:ℝ)+j ≤ 8*U := by exact_mod_cast hm
    refine mul_le_mul (hc.trans ?_) (h.size _) (abs_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (by linarith [hs.len] : (m:ℝ)+j ≤ B) j).trans
      (pow_le_pow_right₀ hs.one hj.le)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (lt_of_not_ge hm)),mul_zero,
      Int.cast_zero,abs_zero]
    positivity

theorem Input.hasse_eval (h : Input U B A) (hs : Scale s U B) {j : ℕ} (hj : j < s) :
    Budget U B (s+11) ((Polynomial.hasseDeriv j (A.map C)).eval (X 0)) := by
  have hd : ((Polynomial.hasseDeriv j A).map (C (σ:=Fin 2))).natDegree < 8*U+1 := by
    apply Polynomial.natDegree_map_le.trans_lt
    exact (Polynomial.natDegree_hasseDeriv_le _ _).trans_lt (by have := h.degree; omega)
  rw [Polynomial.hasseDeriv_map,Polynomial.eval_eq_sum_range' hd]
  apply budget_sum (n:=s+10) _ (by simpa using hs.len)
  intro i hi
  rw [Polynomial.coeff_map]
  refine ⟨?_,?_,?_⟩
  · apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,zero_add]
    apply (degreeOf_pow_le _ _ _).trans
    rw [degreeOf_X,ite_eq_left rfl,mul_one]
    exact (Nat.le_of_lt_succ hi).trans (Nat.mul_le_mul_right _ (by omega))
  · apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,zero_add]
    apply (degreeOf_pow_le _ _ _).trans
    rw [degreeOf_X_of_ne (by decide : (1:Fin 2) ≠ 0),mul_zero]
    omega
  · apply (norm_mul_le _ _).trans
    rw [norm_C,Int.norm_eq_abs]
    have h₁ : ‖((X 0:Biv)^i)‖ ≤ 1 :=
      (norm_pow_le _ _).trans (by rw [norm_X,one_pow])
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans
      ((h.hasse_size hs hj i).trans (pow_le_pow_right₀ hs.one (by omega)))

/-- These cost functions are independent of U, of the prime and of the
actual coefficients.  Their magnitude as functions of s is immaterial. -/
def jetCost (s n : ℕ) := s+11 + s*n + 1

def stepCost (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stepCost s n + (1 + jetCost s (stepCost s n)) + 1

def freezeCost (s : ℕ) := jetCost s (stepCost s (s-1))

def cost (s : ℕ) := freezeCost s + (1 + (s * (0 + (1 + freezeCost s) + 1) + 1))

theorem jet_budget (h : Input U B A) (hs : Scale s U B) (hp : Budget U B n P) :
    Budget U B (jetCost s n) (jet s (A.map C) (X 0) P) := by
  apply budget_sum _ hs.cut
  intro j hj
  exact (h.hasse_eval hs hj).mul ((hp.pow j).raise hs.one (Nat.mul_le_mul_right _ hj.le))

theorem step_budget (h : Input U B A) (hs : Scale s U B) (k : ℕ) :
    Budget U B (stepCost s k) (step s (A.map C) (X 0) (X 1) k) := by
  induction k with
  | zero => exact budget_zero
  | succ k ih =>
    rw [stepCost,step]
    exact ih.sub ((budget_W hs.one).mul (jet_budget h hs ih)) hs.two

theorem frozen_budget (h : Input U B A) (hs : Scale s U B) (hq : Input U B Q₀) :
    Budget U B (freezeCost s) (frozen s (A.map C) (Q₀.map C) (X 0) (X 1)) :=
  jet_budget hq hs (step_budget h hs (s-1))

theorem form_budget (hs : Scale s U B) (ha : A.natDegree ≤ 8*U) (hq : Q₀.natDegree ≤ 8*U)
    (ha' : ul1 A ≤ B) (hq' : ul1 Q₀ ≤ B) :
    Budget U B (cost s) (form s A Q₀) := by
  have h := input hs.one ha ha'
  have hq₁ := frozen_budget h hs (input hs.one hq hq')
  have hd := frozen_budget h hs (input_deriv hs ha ha')
  rw [form,result,Polynomial.derivative_map]
  apply hq₁.mul
  apply (budget_W hs.one).mul
  apply budget_sum _ hs.cut
  intro j hj
  exact ((budget_one.sub ((budget_W hs.one).mul hd) hs.two).pow j).raise hs.one
    (Nat.mul_le_mul_right _ hj.le)

end Newton

namespace Chart

theorem flat_growth (D : Chart) {s U : ℕ} {B : ℝ} (hs : Newton.Scale s U B)
    (ha : D.A.natDegree ≤ 8*U) (hq : D.Q.natDegree ≤ 8*U)
    (ha' : ul1 D.A ≤ B) (hq' : ul1 D.Q ≤ B) :
    degreeOf 0 (D.flat s) ≤ Newton.cost s * U ∧
    degreeOf 1 (D.flat s) ≤ Newton.cost s ∧ ‖D.flat s‖ ≤ B^(Newton.cost s) := by
  have h := Newton.form_budget hs ha hq ha' hq'
  exact ⟨h.first,h.second,h.size⟩

theorem flat_log (D : Chart) {s U : ℕ} {B : ℝ} (hs : Newton.Scale s U B)
    (ha : D.A.natDegree ≤ 8*U) (hq : D.Q.natDegree ≤ 8*U)
    (ha' : ul1 D.A ≤ B) (hq' : ul1 D.Q ≤ B) :
    Real.log (2 + ‖D.flat s‖) ≤ (Newton.cost s + (2:ℝ))*Real.log B := by
  have h := (D.flat_growth hs ha hq ha' hq').2.2
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_add,← Real.log_pow,pow_add]
  apply Real.log_le_log (by positivity)
  change (2:ℝ) + ‖D.flat s‖ ≤ B^(Newton.cost s) * B^2
  have h2 : (2:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num) hs.two 2
  have h3 : 1 ≤ B^(Newton.cost s) := one_le_pow₀ hs.one
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ B^(Newton.cost s) by linarith)]

end Chart

end Singmaster.Growing.Roots
