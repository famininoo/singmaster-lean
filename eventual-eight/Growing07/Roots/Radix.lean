import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform small integer radix with exactly k digits, including k=1.
No comparison prime is involved in selecting the digits. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open Real Finset

namespace Expansion

def radix (N k : ℕ) := ⌊exp (log N / k)⌋₊ + 1
def digit (N k : ℕ) (i : Fin k) := N / radix N k ^ i.val % radix N k

theorem radix_pos (N k : ℕ) : 0 < radix N k := Nat.succ_pos _
theorem digit_lt (N k : ℕ) (i : Fin k) : digit N k i < radix N k :=
  Nat.mod_lt _ (radix_pos N k)

theorem sum_quot (N θ k : ℕ) :
    (∑ i ∈ range k, θ^i * (N / θ^i % θ)) + θ^k * (N / θ^k) = N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ,←Nat.div_div_eq_div_mul,
      add_assoc,mul_assoc (θ^k) θ,←mul_add,Nat.mod_add_div]
    exact ih

theorem radix_pow {N k : ℕ} (hN : 0 < N) (hk : 0 < k) : N < (radix N k)^k := by
  have he : exp (log N/k) < (radix N k:ℝ) := by
    rw [radix,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h := pow_lt_pow_left₀ he (exp_pos _).le hk.ne'
  rw [←exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_log (by positivity)] at h
  exact_mod_cast h

theorem repr {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (∑ i : Fin k, radix N k ^ i.val * digit N k i) = N := by
  have h := sum_quot N (radix N k) k
  rw [Nat.div_eq_of_lt (radix_pow hN hk),mul_zero,add_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun i => radix N k ^ i * (N / radix N k ^ i % radix N k)) k).trans h

theorem log_radix {N k : ℕ} (hN : 0 < N) :
    log (2+(radix N k:ℝ)) ≤ log 4 + log N/k := by
  have h0 := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))
  have he : 1 ≤ exp (log N/k) := Real.one_le_exp_iff.mpr (by positivity)
  have h : (radix N k:ℝ) ≤ exp (log N/k) + 1 := by
    rw [radix,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (exp_pos _).le) _
  rw [← Real.log_exp (log N/k),←Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

theorem log_digit {N k : ℕ} (hN : 0 < N) (i : Fin k) :
    log (2+(digit N k i:ℝ)) ≤ log 4 + log N/k :=
  (Real.log_le_log (by positivity) (add_le_add_right
    (Nat.cast_le.mpr (digit_lt N k i).le) _)).trans (log_radix hN)

end Expansion

/-- Elementary lower bound for a binomial coefficient in the left half. -/
theorem row_power {a l N : ℕ} (ha : 2*l ≤ a) (hc : a.choose l = N) :
    (2+a)^l ≤ (2*l)^l*N := by
  have hi := Nat.pow_le_pow_left (by omega : 2+a ≤ 2*(a+1-l)) l
  rw [mul_pow] at hi
  rw [mul_pow,mul_assoc]
  apply hi.trans
  apply Nat.mul_le_mul_left
  have hh := Nat.pow_sub_le_descFactorial a l
  rw [Nat.descFactorial_eq_factorial_mul_choose,hc] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))

theorem log_row {a l N : ℕ} (hl : 0 < l) (hN : 0 < N)
    (ha : 2*l ≤ a) (hc : a.choose l = N) :
    (l:ℝ) * log (2+a) ≤ (l:ℝ)*log (2*l)+log N := by
  have h : (2+(a:ℝ))^l ≤ (2*l)^l*(N:ℝ) := by exact_mod_cast row_power ha hc
  have hh := log_le_log (by positivity) h
  rwa [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hh

end Singmaster.Growing.Roots
