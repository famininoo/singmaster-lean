import Growing07.Transport.Clear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Row cost over the ring of integers of a number field

Bounds are uniform in complex embeddings. For integral clearing with
‖a‖, ‖d‖, m ≤ exp T, ‖wₗ‖ ≤ exp W, the cost is bounded by
W + 6 m ν (T+1), including all columns. Compare OpenAI math
ABC.Transport.HermiteHeight for uncorrected integer nodes.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open OAI.NumberTheory.ABC.Transport.Hermite
open Real (exp exp_pos exp_add exp_nat_mul exp_monotone)
open Polynomial

variable {R I J D : Type} [CommRing R] {m ν b : ℕ}

def Cost [Fintype J] (t : ℝ) (A : Matrix I J R) : Prop :=
  ∀ (f : R →+* ℂ) (i : I), ∑ j, ‖f (A i j)‖ ≤ exp t

namespace Cost
variable [Fintype J] {r t : ℝ} {A : Matrix I J R}

theorem mono (h : Cost r A) (hrt : r ≤ t) : Cost t A :=
  fun f i => (h f i).trans (exp_monotone hrt)

theorem entry (h : Cost r A) (f : R →+* ℂ) (i : I) (j : J) :
    ‖f (A i j)‖ ≤ exp r :=
  (Finset.single_le_sum (fun j _ => norm_nonneg (f (A i j))) (Finset.mem_univ j)).trans (h f i)

theorem one [DecidableEq J] : Cost 0 (1 : Matrix J J R) := by
  intro f i
  simp [Matrix.one_apply,apply_ite]

theorem submatrix [Fintype D] {H : Type} (h : Cost r A) (e : H → I) (e' : D ≃ J) :
    Cost r (A.submatrix e e') := by
  intro f i
  exact (e'.sum_comp (fun j => ‖f (A (e i) j)‖)).le.trans (h f _)

theorem block [Fintype D] [DecidableEq D] {Q : D → Matrix I J R}
    (h : ∀ d, Cost t (Q d)) : Cost t (Matrix.blockDiagonal Q) := by
  rintro f ⟨i,d⟩
  simpa [Fintype.sum_prod_type, Matrix.blockDiagonal_apply,apply_ite] using h d f i

theorem mul [Fintype D] {B : Matrix J D R} (h : Cost r A) (h' : Cost t B) :
    Cost (r+t) (A * B) := by
  intro f i
  calc
    _ ≤ ∑ d, ∑ j, ‖f (A i j)‖ * ‖f (B j d)‖ := by
      simp only [Matrix.mul_apply, _root_.map_sum, _root_.map_mul, ← norm_mul]
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ j, ‖f (A i j)‖ * exp t := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h' f j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, exp_add]
      exact mul_le_mul_of_nonneg_right (h f i) (exp_pos _).le

end Cost

namespace Axis
private def Bound (p : ℂ[X]) (B : ℝ) : Prop := ∀ k : ℕ, ‖p.coeff k‖ ≤ B

private lemma bound_step {p : ℂ[X]} {A B : ℝ} {a d : ℂ} {i j : ℕ}
    (hp : Bound p B) (h : ‖d‖ + ‖a+d*i-d*j‖ ≤ A) :
    Bound (factor a d i j * p) (A*B) := by
  have hB := (norm_nonneg _).trans (hp 0)
  intro k
  rw [factor,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  refine (norm_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul,norm_mul,norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _))
  cases k with
  | zero => simpa using hB
  | succ k => simpa only [coeff_X_mul] using hp k

private lemma bound_power {p : ℂ[X]} {A : ℝ} {a d : ℂ} {i j c : ℕ}
    (hp : Bound p (A^c)) (h : ‖d‖ + ‖a+d*i-d*j‖ ≤ A) (r : ℕ) :
    Bound (factor a d i j ^ r * p) (A^(r+c)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add,pow_succ']
    exact bound_step ih h

private lemma bound_chart {a d : ℂ} {A : ℝ} (i : Fin m) (j : Slot m ν)
    (h : ∀ k : Fin m, ‖d‖ + ‖a+d*i.val-d*k.val‖ ≤ A) :
    Bound (chart a d i j) (A^(m*ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound (∏ k ∈ s, factor a d i.val k.val ^ ν) (A^(s.card*ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.card_empty,zero_mul,pow_zero]
      intro k
      simp only [coeff_one]
      split <;> simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk,Finset.card_insert_of_notMem hk,add_mul,one_mul,add_comm]
      exact bound_power ih (h k) ν
  have h₀ : ‖d‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg _)).trans (h j.1)
  intro k
  have hp := bound_power (prod (Finset.univ.erase j.1)) (h j.1) j.2.val k
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hp
  rw [chart,← _root_.map_pow,coeff_C_mul,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₀ _) hp
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans h₀) _)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel (slot_bound j).le]

private lemma factor_estimate {a d : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hm : m ≤ exp T) (ha : ‖a‖ ≤ exp T) (hd : ‖d‖ ≤ exp T)
    (i k : Fin m) :
    ‖d‖ + ‖a+d*i.val-d*k.val‖ ≤ exp (T+1)^2 := by
  have step (j : Fin m) : ‖d*j.val‖ ≤ exp T ^ 2 := by
    rw [norm_mul,Complex.norm_natCast,pow_two]
    exact mul_le_mul hd ((Nat.cast_le.mpr j.isLt.le).trans hm)
      (Nat.cast_nonneg _) (exp_pos _).le
  have h' : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have e := Real.one_le_exp hT
  calc
    _ ≤ 4 * exp T ^ 2 := by
      linarith only [step i,step k,hd,ha, norm_sub_le (a+d*i.val) (d*k.val),
        norm_add_le a (d*i.val), mul_le_mul_of_nonneg_right e (exp_pos T).le]
    _ ≤ _ := by
      rw [exp_add,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h']) (sq_nonneg _)

private lemma card_bound (D : ℕ) {H : ℝ} (h : 2 ≤ H) : (D:ℝ) ≤ H^D := by
  have h' := Nat.lt_two_pow_self (n:=D)
  exact le_trans (by exact_mod_cast h'.le : (D:ℝ) ≤ (2:ℝ)^D)
    (pow_le_pow_left₀ (by norm_num) h _)

private lemma clear_entry {a d : ℂ} {w : ℕ → ℂ} {T W : ℝ} (hT : 0 ≤ T)
    (hm : m ≤ exp T) (ha : ‖a‖ ≤ exp T) (hd : ‖d‖ ≤ exp T)
    (hw : ∀ l < b, ‖w l‖ ≤ exp W) (hb : b ≤ ν)
    (i j : Slot m ν) :
    ‖clear b w a d i j‖ ≤ exp W * exp (T+1)^(5*(m*ν)) := by
  have hH : 2 ≤ exp (T+1) := by linarith only [Real.add_one_le_exp (T+1),hT]
  have hn : ν ≤ m*ν := Nat.le_mul_of_pos_left ν i.1.pos
  have ht := hb.trans hn
  rw [clear,Matrix.of_apply]
  refine (norm_sum_le ..).trans ?_
  let D := m*ν
  let H := exp (T+1)
  calc
    _ ≤ ∑ _l ∈ Finset.range b, (exp W * H^(2*D)) * (H^2)^D := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      have hl' := Finset.mem_range.mp hl
      have hc : ((i.2.val+l).choose l:ℝ) ≤ H^(2*D) := by
        have hle : i.2.val+l ≤ 2*D := by dsimp [D]; omega
        exact le_trans (by exact_mod_cast Nat.choose_le_two_pow (i.2.val+l) l :
            ((i.2.val+l).choose l:ℝ) ≤ (2:ℝ)^(i.2.val+l))
          ((pow_le_pow_left₀ (by norm_num) hH _).trans
            (pow_le_pow_right₀ (by linarith only [hH]) hle))
      exact mul_le_mul (mul_le_mul (hw l hl') hc (Nat.cast_nonneg _) (exp_pos _).le)
        (bound_chart i.1 j (factor_estimate hT hm ha hd _) _) (norm_nonneg _) (by positivity)
    _ ≤ H^D * ((exp W * H^(2*D)) * (H^2)^D) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ht).trans (card_bound D hH)) (by positivity)
    _ = exp W * H^(5*D) := by
      rw [← pow_mul]
      ring

theorem clear_cost {a d : R} {w : ℕ → R} {T W : ℝ} (hT : 0 ≤ T)
    (hm : m ≤ exp T) (ha : ∀ f : R →+* ℂ, ‖f a‖ ≤ exp T)
    (hd : ∀ f : R →+* ℂ, ‖f d‖ ≤ exp T)
    (hw : ∀ (f : R →+* ℂ) (l : ℕ), l < b → ‖f (w l)‖ ≤ exp W) (hb : b ≤ ν) :
    Cost (W+6*m*ν*(T+1)) (clear (m:=m) (ν:=ν) b w a d) := by
  intro f i
  have hH : 2 ≤ exp (T+1) := by linarith only [Real.add_one_le_exp (T+1),hT]
  calc
    _ ≤ ∑ _j : Slot m ν, exp W * exp (T+1)^(5*(m*ν)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change ‖((clear b w a d).map f) i j‖ ≤ _
      rw [map_clear]
      exact clear_entry hT hm (ha f) (hd f) (hw f) hb i j
    _ ≤ exp (T+1)^(m*ν) * (exp W * exp (T+1)^(5*(m*ν))) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_bound _ hH) (by positivity)
    _ = exp (W + 6*m*ν*(T+1)) := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
      congr 1
      push_cast
      ring

end Axis
end Singmaster.Growing.Transport
