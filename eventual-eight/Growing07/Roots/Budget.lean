import Growing07.Roots.Corrected

/-! Explicit common size regime for both kinds of channel.  The constants
here are deliberately not optimized.  Only the distinction between O(U)
and O(1) in the two directions, and the log-radius loss, matter. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {B : ℝ} {n m U s : ℕ} {p q : ℤ[X]}

def UL (B : ℝ) (n : ℕ) (p : ℤ[X]) : Prop := ul1 p ≤ B^n

theorem add_bound {x y : ℝ} (hb : 2 ≤ B) (hx : x ≤ B^n) (hy : y ≤ B^n) :
    x + y ≤ B^(n+1) := by
  rw [pow_succ']
  exact (add_le_add hx hy).trans (by rw [← two_mul]; gcongr)

theorem UL.raise (hp : UL B n p) (hb : 1 ≤ B) (hn : n ≤ m) : UL B m p :=
  le_trans hp (pow_le_pow_right₀ hb hn)

theorem UL.mul (hp : UL B n p) (hq : UL B m q) : UL B (n+m) (p*q) := by
  unfold UL
  rw [pow_add]
  exact (ul1_mul_le _ _).trans (mul_le_mul hp hq (ul1_nonneg _) ((ul1_nonneg _).trans hp))

theorem UL.add (hp : UL B n p) (hq : UL B n q) (hb : 2 ≤ B) : UL B (n+1) (p+q) :=
  (ul1_add_le _ _).trans (add_bound hb hp hq)

theorem UL.sub (hp : UL B n p) (hq : UL B n q) (hb : 2 ≤ B) : UL B (n+1) (p-q) :=
  (ul1_sub_le _ _).trans (add_bound hb hp hq)

theorem UL.deriv (hp : UL B n p) (h : (p.natDegree:ℝ) + 1 ≤ B) :
    UL B (n+2) (derivative p) := by
  have hb : 0 ≤ B := (by positivity : 0 ≤ (p.natDegree:ℝ)+1).trans h
  have hd : (derivative p).natDegree < p.natDegree+1 := by
    have := natDegree_derivative_le p; omega
  have hcoeff (j : ℕ) (hj : j < p.natDegree+1) :
      |((derivative p).coeff j:ℝ)| ≤ B^n * B := by
    rw [coeff_derivative,Int.cast_mul,abs_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
      abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]
    exact mul_le_mul ((coeff_le_ul1 _ _).trans hp)
      ((by exact_mod_cast (show j+1 ≤ p.natDegree+1 by omega) : (j:ℝ)+1 ≤ p.natDegree+1).trans h)
      (by positivity) (by positivity)
  apply (ul1_le_of_coeff hd hcoeff).trans
  rw [Nat.cast_succ,pow_succ',pow_succ]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem UL.given (hp : ul1 p ≤ B) : UL B 1 p := by rwa [UL,pow_one]

theorem UL.ofSmallLift {M : ℕ} [NeZero M] {f : (ZMod M)[X]}
    (hm : (M:ℝ) ≤ B) (hd : ((smallLift f).natDegree:ℝ)+1 ≤ B) :
    UL B 2 (smallLift f) := by
  have h (j : ℕ) (_ : j < (smallLift f).natDegree+1) :
      |((smallLift f).coeff j:ℝ)| ≤ (M:ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast (smallLift_bounds f j).1)]
    exact_mod_cast (smallLift_bounds f j).2.le
  apply (ul1_le_of_coeff (Nat.lt_succ_self _) h).trans
  rw [Nat.cast_succ,sq]
  exact mul_le_mul hd hm (by positivity) ((Nat.cast_nonneg _).trans hm)

theorem Newton.Scale.hdeg (h : Newton.Scale s U B) {d : ℕ} (hd : d ≤ 8*U) :
    (d:ℝ)+1 ≤ B := by
  apply le_trans _ h.len
  exact_mod_cast Nat.add_le_add_right hd 1

theorem Newton.Scale.pow (h : Newton.Scale s U B) (hn : 1 ≤ n) :
    Newton.Scale s U (B^n) := by
  have hh := le_self_pow₀ h.one (by omega : n ≠ 0)
  exact ⟨h.two.trans hh,h.len.trans hh,h.cut.trans hh⟩

structure Body (U : ℕ) (B : ℝ) (D : Chart) : Prop where
  df : D.F.natDegree ≤ 3*U
  dv : D.V.natDegree ≤ 2*U
  dj : D.J.natDegree ≤ 5*U
  f : UL B 7 D.F
  v : UL B 6 D.V
  j : UL B 11 D.J

namespace Body
variable {D : Chart} (h : Body U B D)
include h

theorem deg : D.A.natDegree ≤ 5*U ∧ D.Q.natDegree ≤ 8*U :=
  D.degrees h.df h.dv h.dj

theorem size_A : UL B 13 D.A := h.v.mul h.f

theorem size_Q (hb : Newton.Scale s U B) : UL B 20 D.Q :=
  h.j.mul (h.f.deriv (hb.hdeg (h.df.trans (by omega))))

theorem size_D (hb : Newton.Scale s U B) : UL B 15 D.D₁ :=
  h.size_A.deriv (hb.hdeg (h.deg.1.trans (by omega)))

theorem flat_bounds (hb : Newton.Scale s U B) :
    MvPolynomial.degreeOf 0 (D.flat s) ≤ Newton.cost s * U ∧
    MvPolynomial.degreeOf 1 (D.flat s) ≤ Newton.cost s ∧
    ‖D.flat s‖ ≤ B^(20 * Newton.cost s) := by
  rw [pow_mul]
  exact D.flat_growth (hb.pow (by decide : 1 ≤ 20)) (h.deg.1.trans (by omega)) h.deg.2
    (h.size_A.raise hb.one (by decide)) (h.size_Q hb)

theorem flat_log (hb : Newton.Scale s U B) :
    Real.log (2 + ‖D.flat s‖) ≤ (Newton.cost s + (2:ℝ))*(20 * Real.log B) := by
  have he := D.flat_log (hb.pow (by decide : 1 ≤ 20)) (h.deg.1.trans (by omega)) h.deg.2
    (h.size_A.raise hb.one (by decide)) (h.size_Q hb)
  rwa [Real.log_pow,Nat.cast_ofNat] at he

theorem den_eval (hb : Newton.Scale s U B) (x : ℂ)
    (hx : (1+‖x‖)^(3*U) ≤ B) :
    ‖(D.D₁.map (Int.castRingHom ℂ)).eval x‖ ≤ B^17 := by
  have hdeg : D.D₁.natDegree ≤ 3*U*2 := by
    have := h.deg.1
    unfold Chart.D₁
    have := natDegree_derivative_le D.A
    omega
  apply (norm_eval_le _ (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left zero_le_one) hdeg).trans
  rw [pow_mul,show (17:ℕ) = 15+2 by decide,pow_add]
  exact mul_le_mul (h.size_D hb) (pow_le_pow_left₀ (by positivity) hx _)
    (by positivity) ((ul1_nonneg _).trans (h.size_D hb))

end Body

theorem omit_bound (a U u : ℕ) :
    ul1 (omitNode a U u) ≤ (1+(a:ℝ)+U)^U := by
  unfold omitNode
  apply (ul1_prod_le _ _).trans
  have ha : ∀ j ∈ (range U).erase u, ul1 (X - C (node a j)) ≤ 1+(a:ℝ)+U := by
    intro j hj
    apply (ul1_sub_le _ _).trans
    rw [ul1_X,ul1_C,add_assoc]
    exact add_le_add_right (node_bound a (mem_range.mp (mem_erase.mp hj).2)) _
  apply (prod_le_prod₀ (fun _ _ => ul1_nonneg _) ha).trans
  rw [prod_const]
  apply pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U])
  exact (card_le_card (erase_subset _ _)).trans_eq (card_range _)

theorem abs_ediv (a b : ℤ) : |((a / b:ℤ):ℝ)| ≤ |(a:ℝ)| := by
  rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs a b

theorem interpolate_bound {a : ℕ} {c : ℤ} {f : ℕ → ℤ} (hb : Newton.Scale s U B)
    (hc : |(c:ℝ)| ≤ B) (hf : ∀ u < U, |(f u:ℝ)| ≤ B^2)
    (ha : (1+(a:ℝ)+U)^U ≤ B) : UL B 5 (interpolate a U c f) := by
  apply (ul1_sum_le _ _).trans
  have ht (u : ℕ) (hu : u ∈ range U) :
      ul1 (C (c / (derivative (grid a U)).eval (node a u) * f u) * omitNode a U u) ≤ B^4 := by
    apply (ul1_mul_le _ _).trans
    rw [ul1_C,Int.cast_mul,abs_mul]
    have hle : |((c / (derivative (grid a U)).eval (node a u):ℤ):ℝ)| * |(f u:ℝ)| ≤ B*B^2 :=
      mul_le_mul ((abs_ediv _ _).trans hc) (hf _ (mem_range.mp hu)) (abs_nonneg _) (by linarith [hb.one])
    exact (mul_le_mul hle ((omit_bound _ _ _).trans ha) (ul1_nonneg _)
      (mul_nonneg (by linarith [hb.one]) (sq_nonneg _))).trans_eq (by ring)
  apply (sum_le_card_nsmul (range U) _ _ ht).trans
  rw [card_range,nsmul_eq_mul,pow_succ' B 4]
  exact mul_le_mul_of_nonneg_right (by linarith [hb.len,Nat.cast_nonneg (α:=ℝ) U]) (by positivity)

theorem val_bound {a : ℕ} {e e' : ℤ} {y : ℕ → ℤ} (hb : Newton.Scale s U B)
    (he : |(e:ℝ)| ≤ 1) (he' : |(e':ℝ)| ≤ 1) (hy : ∀ u < U, |(y u:ℝ)| ≤ B)
    (hU : 0 < U) (ha : (1+(a:ℝ)+U)^U ≤ B) :
    ∀ u < U, |(val a e e' y u:ℝ)| ≤ B^2 := by
  intro u hu
  rw [val,Int.cast_add, Int.cast_mul, Int.cast_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx : |(node a u:ℝ)| ≤ B :=
    (node_bound a hu).trans ((show (a:ℝ)+U ≤ 1+a+U by linarith).trans
      ((le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U]) hU.ne').trans ha))
  have h1 := mul_le_mul he hx (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul he' (hy u hu) (abs_nonneg _) zero_le_one
  exact (add_le_add h1 h2).trans (by nlinarith [hb.two])

end Singmaster.Growing.Roots
