import Growing07.Roots.Table
import Growing07.Roots.L1

/-! Height estimates for polynomial division, avoiding complex Laurent
series.  Reversed coefficients of a monic divisor cost only the relevant
power of the radius.  One long-division step at a time doubles the slack;
this costs O(m) in the logarithm, not O(m log ‖divisor‖). -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset


variable {n m k : ℕ} {B R H : ℝ} {f p : ℤ[X]}

/-- Coefficient of X^j is at most B^(n-j) in absolute value. -/
def Rev (f : ℤ[X]) (n : ℕ) (B : ℝ) : Prop :=
   ∀ j ≤ n, |(f.coeff j:ℝ)| ≤ B^(n-j)

theorem Rev.mono (h : Rev f n B) (hB : 0 ≤ B) (hR : B ≤ R) : Rev f n R :=
  fun j hj => (h j hj).trans (pow_le_pow_left₀ hB hR _)

theorem Rev.mul_linear (h : Rev f n B) (hd : f.natDegree ≤ n)
    (hB : 0 ≤ B) {x : ℤ} (hx : |(x:ℝ)| ≤ R) :
    Rev (f * (X - C x)) (n+1) (B+R) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  intro j hj
  rw [mul_sub,coeff_sub,coeff_mul_C,Int.cast_sub,Int.cast_mul]
  rcases j with _|j
  · rw [coeff_mul_X_zero, Int.cast_zero,zero_sub,abs_neg,abs_mul,Nat.sub_zero,pow_succ]
    exact mul_le_mul ((h 0 (Nat.zero_le _)).trans
      (pow_le_pow_left₀ hB (le_add_of_nonneg_right hR) _))
      (hx.trans (le_add_of_nonneg_left hB)) (abs_nonneg _) (by positivity)
  rw [coeff_mul_X,Nat.succ_sub_succ_eq_sub]
  by_cases hj' : j = n
  · subst j
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),Int.cast_zero,
      zero_mul,sub_zero,Nat.sub_self,pow_zero]
    simpa using h n le_rfl
  have hjn : j+1 ≤ n := by omega
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ B^(n-j) + B^(n-(j+1))*R :=
      add_le_add (h j (by omega))
        (mul_le_mul (h _ hjn) hx (abs_nonneg _) (by positivity))
    _ = B^(n-(j+1)) * (B+R) := by
      rw [show n-j = n-(j+1)+1 by omega,pow_succ,mul_add]
    _ ≤ (B+R)^(n-j) := by
      rw [show n-j = n-(j+1)+1 by omega,pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (by linarith) _) (by positivity)

theorem node_bound (a : ℕ) {U j : ℕ} (hj : j < U) :
    |(node a j:ℝ)| ≤ (a:ℝ)+U := by
  rw [node,Int.cast_add,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact add_le_add_right (by exact_mod_cast hj.le) _

theorem rev_grid_aux (a : ℕ) {U : ℕ} (h : n ≤ U) :
    Rev (grid a n) n (1 + n*((a:ℝ)+U)) := by
  induction n with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    simp [grid,hj']
  | succ n ih =>
    have he : grid a (n+1) = grid a n * (X-C (node a n)) := by
      rw [grid,prod_range_succ,grid]
    rw [he,Nat.cast_succ,add_mul,one_mul,←add_assoc]
    apply (ih (by omega)).mul_linear (natDegree_grid _ _).le (by positivity)
    exact node_bound a h

theorem rev_grid (a n : ℕ) : Rev (grid a n) n (1 + n*((a:ℝ)+n)) :=
  rev_grid_aux _ le_rfl

theorem grid_bound (a n : ℕ) : ul1 (grid a n) ≤ (1 + (a:ℝ)+n)^n := by
  unfold grid
  apply (ul1_prod_le _ _).trans
  have ha : ∀ j ∈ range n, ul1 (X - C (node a j)) ≤ 1+(a:ℝ)+n := by
    intro j hj
    apply (ul1_sub_le _ _).trans
    rw [ul1_X,ul1_C,add_assoc]
    exact add_le_add_right (node_bound a (mem_range.mp hj)) _
  exact (prod_le_prod₀ (fun _ _ => ul1_nonneg _) ha).trans_eq (by simp)


private theorem cancel_lead (h : f.Monic) (hk : p.natDegree ≤ k+1)
    (hn : f.natDegree ≤ k+1) :
    (p - f*(C (p.coeff (k+1)) * X^(k+1-f.natDegree))).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_sub,← mul_assoc,coeff_mul_X_pow',ite_eq_left (by omega),coeff_mul_C]
  by_cases hjk : j = k+1
  · rw [hjk,show k+1-(k+1-f.natDegree) = f.natDegree by omega,h.coeff_natDegree,one_mul,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hk.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < j - (k + 1 - f.natDegree) by omega)]
    simp

private theorem cancel_bound (h : Rev f f.natDegree B) (hk : k ≤ m) (hn : f.natDegree ≤ k)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (hp : ∀ j ≤ k, |(p.coeff j:ℝ)| ≤ H * B^(m-j)) :
    ∀ j ≤ k, |((p - f*(C (p.coeff k) * X^(k-f.natDegree))).coeff j:ℝ)| ≤
      (2*H) * B^(m-j) := by
  have hB' := zero_le_one.trans hB
  intro j hj
  rw [coeff_sub,Int.cast_sub,← mul_assoc,coeff_mul_X_pow',mul_assoc, two_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (hp j hj) ?_
  split
  · next hle =>
      rw [coeff_mul_C,Int.cast_mul,abs_mul]
      apply (mul_le_mul (h _ (by omega)) (hp k le_rfl) (abs_nonneg _) (by positivity)).trans
      rw [mul_left_comm,←pow_add,show f.natDegree-(j-(k-f.natDegree))+(m-k) = m-j by omega]
  · simp only [Int.cast_zero,abs_zero]; positivity

private theorem division_bound_aux (hf : f.Monic) (hn : 0 < f.natDegree)
    (h : Rev f f.natDegree B) (hB : 1 ≤ B) (hk : k ≤ m)
    (hd : p.natDegree ≤ k) (hH : 0 ≤ H) (hp : ∀ j ≤ k, |(p.coeff j:ℝ)| ≤ H * B^(m-j)) :
    ul1 (p /ₘ f) + ul1 (p %ₘ f) ≤ H * B^m * ((m:ℝ)+1) * 3^k := by
  have hB' := zero_le_one.trans hB
  induction k generalizing H p
  all_goals
    by_cases hsmall : p.natDegree < f.natDegree
    · rw [(divByMonic_eq_zero_iff hf).mpr (degree_lt_degree hsmall),
        (modByMonic_eq_self_iff hf).mpr (degree_lt_degree hsmall),ul1_zero,zero_add]
      refine (ul1_le_of_coeff (n:=m+1) (B:=H*B^m) ((hd.trans hk).trans_lt (Nat.lt_succ_self _))
        ?_).trans ?_
      · intro j _
        by_cases hj : j ≤ p.natDegree
        · exact (hp _ (hj.trans hd)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le _ _)) hH)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega),Int.cast_zero,abs_zero]
          positivity
      · rw [Nat.cast_succ,mul_comm]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · omega
  · rename_i k ih
    have hle : f.natDegree ≤ k+1 := by omega
    let q := C (p.coeff (k+1)) * X ^ (k+1-f.natDegree)
    have hi := ih (by omega) (cancel_lead hf hd hle) (by positivity : 0 ≤ 2*H)
      (fun j hj => cancel_bound h hk hle hB hH hp j (by omega))
    change ul1 ((p - f*q) /ₘ f) + ul1 ((p - f*q) %ₘ f) ≤ _ at hi
    rw [sub_divByMonic,mul_divByMonic_cancel_left _ hf,sub_modByMonic,
      self_mul_modByMonic hf,sub_zero] at hi
    have hq : ul1 q ≤ H * B^m := by
      refine (ul1_mul_le _ _).trans ?_
      have hx := ul1_pow_le (X:ℤ[X]) (k+1-f.natDegree)
      rw [ul1_X,one_pow] at hx
      apply (mul_le_of_le_one_right (ul1_nonneg _) hx).trans
      rw [ul1_C]
      exact (hp _ le_rfl).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le _ _)) hH)
    have hq' : ul1 q ≤ H * B^m * ((m:ℝ)+1) * 3^k :=
      (hq.trans (le_mul_of_one_le_right (by positivity) (by simp))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hsum := ul1_add_le (p /ₘ f - q) q
    rw [sub_add_cancel] at hsum
    rw [pow_succ]
    linarith

theorem division_bound (hf : f.Monic) (hn : 0 < f.natDegree)
    (h : Rev f f.natDegree B) (hB : 1 ≤ B) (hd : p.natDegree ≤ m) :
    ul1 (p /ₘ f) + ul1 (p %ₘ f) ≤ ul1 p * B^m * ((m:ℝ)+1) * 3^m := by
  apply division_bound_aux hf hn h hB le_rfl hd (ul1_nonneg _)
  exact fun j _ => (coeff_le_ul1 _ _).trans
    (le_mul_of_one_le_right (ul1_nonneg _) (one_le_pow₀ hB))

end Singmaster.Growing.Roots
