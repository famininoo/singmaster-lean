import Growing07.Roots.Precision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Operations

/-! Singmaster v2.4, tables.tex, flat chart.  A fixed inverse derivative
variable suffices.  All estimates here hold over arbitrary commutative rings
and ordinary ideal powers; there are no factorial inverses. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

namespace Newton
variable {R T : Type*} [CommRing R] [CommRing T]

def jet (s : ℕ) (P : R[X]) (x d : R) :=
  ∑ j ∈ range s, (hasseDeriv j P).eval x * d^j

def step (s : ℕ) (A : R[X]) (x w : R) : ℕ → R
  | 0 => 0
  | n + 1 => step s A x w n - w * jet s A x (step s A x w n)

def frozen (s : ℕ) (A P : R[X]) (x w : R) :=
  jet s P x (step s A x w (s-1))

def recover (s : ℕ) (D w : R) := w * ∑ j ∈ range s, (1-w*D)^j

def result (s : ℕ) (A Q : R[X]) (x w : R) :=
  frozen s A Q x w * recover s (frozen s A (derivative A) x w) w

theorem map_jet (φ : R →+* T) (s : ℕ) (P : R[X]) (x d : R) :
    φ (jet s P x d) = jet s (P.map φ) (φ x) (φ d) := by
  simp only [jet, _root_.map_sum,_root_.map_mul,_root_.map_pow,hasseDeriv_map,eval_map_apply]

theorem map_step (φ : R →+* T) (s : ℕ) (A : R[X]) (x w : R) (n : ℕ) :
    φ (step s A x w n) = step s (A.map φ) (φ x) (φ w) n := by
  induction n with
  | zero => rw [step,step,map_zero]
  | succ n ih => rw [step,map_sub,map_mul,map_jet,ih,step]

theorem map_result (φ : R →+* T) (s : ℕ) (A Q : R[X]) (x w : R) :
    φ (result s A Q x w) = result s (A.map φ) (Q.map φ) (φ x) (φ w) := by
  simp only [result,frozen,recover, _root_.map_sum,_root_.map_mul,_root_.map_sub,_root_.map_one,
    _root_.map_pow,map_jet,map_step,derivative_map]

variable {x d t w v : R} {s n : ℕ} {I : Ideal R} {A : R[X]}

theorem jet_error (s : ℕ) (P : R[X]) (x : R) (hd : d ∈ I) :
    P.eval (x + d) - jet s P x d ∈ I^s := by
  rw [add_comm x d,← taylor_eval x P d,
      eval_eq_sum_range' (n:=s+((taylor x P).natDegree+1)) (by omega),sum_range_add]
  simp only [taylor_coeff,jet, add_sub_cancel_left]
  apply Submodule.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  exact Ideal.pow_le_pow_right (Nat.le_add_right s j) (Ideal.pow_mem_pow hd (s+j))

theorem linear_error (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hw : w - v ∈ I) (hn : 0 < n) {z : R} (hz : z-t ∈ I^n) :
    z - t - w * A.eval z ∈ I^(n+1) := by
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add A t (z-t)
  rw [add_sub_cancel,hA,add_zero] at hc
  have h₁ : 1-w*(derivative A).eval t ∈ I := by
    rw [← hv]
    convert I.mul_mem_left (-((derivative A).eval t)) hw using 1
    ring
  have h₂ : z-t ∈ I := Ideal.pow_le_self hn.ne' hz
  have h₃ : 1-w*(derivative A).eval t - w*c*(z-t) ∈ I :=
    I.sub_mem h₁ (I.mul_mem_left _ h₂)
  rw [← hc, show z - t - w * (c * (z - t)^2 + (derivative A).eval t * (z-t)) =
       (z-t) * (1-w*(derivative A).eval t - w*c*(z-t)) by ring, pow_succ]
  exact Ideal.mul_mem_mul hz h₃

theorem step_order (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hx : x-t ∈ I) (hw : w-v ∈ I) (hn : n < s) :
    x + step s A x w n - t ∈ I^(n+1) := by
  induction n with
  | zero => simpa only [step,add_zero,Nat.zero_add,pow_one] using hx
  | succ n ih =>
    have h := ih (by omega)
    have hq : step s A x w n ∈ I := by
      convert I.sub_mem (Ideal.pow_le_self (Nat.succ_ne_zero n) h) hx using 1
      ring
    have h₁ := linear_error hA hv hw (by omega : 0 < n+1) h
    have h₂ := Ideal.pow_le_pow_right (I:=I) (show n+1+1 ≤ s by omega) (jet_error s A x hq)
    rw [step]
    convert (I^(n+1+1)).add_mem h₁ ((I^(n+1+1)).mul_mem_left w h₂) using 1
    ring

theorem frozen_order (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hx : x-t ∈ I) (hw : w-v ∈ I) (hs : 0 < s) (P : R[X]) :
    frozen s A P x w - P.eval t ∈ I^s := by
  have h := step_order hA hv hx hw (show s-1 < s by omega)
  rw [Nat.sub_add_cancel hs] at h
  have hq : step s A x w (s-1) ∈ I := by
    convert I.sub_mem (Ideal.pow_le_self hs.ne' h) hx using 1
    ring
  have h₁ := (I^s).mem_of_dvd (sub_dvd_eval_sub _ _ P) h
  rw [frozen]
  convert (I^s).sub_mem h₁ (jet_error s P x hq) using 1
  ring

theorem recover_order {D d₀ : R} (hd : d₀ * v = 1) (hw : w-v ∈ I)
    (hs : 0 < s) (hD : D-d₀ ∈ I^s) : recover s D w - v ∈ I^s := by
  have he : 1 - w*D ∈ I := by
    rw [← hd]
    convert I.sub_mem (I.mul_mem_left (-d₀) hw)
      (I.mul_mem_left w (Ideal.pow_le_self hs.ne' hD)) using 1
    ring
  have hge : D * recover s D w = 1 - (1-w*D)^s := by
    rw [recover,← mul_assoc, mul_comm D w,← mul_neg_geom_sum (1-w*D) s, sub_sub_cancel]
  have h₁ : D * recover s D w - 1 ∈ I^s := by
    rw [hge, sub_right_comm, sub_self, zero_sub]
    exact (I^s).neg_mem (Ideal.pow_mem_pow he s)
  have h₂ := (I^s).mul_mem_left v ((I^s).sub_mem h₁ ((I^s).mul_mem_right (recover s D w) hD))
  convert h₂ using 1
  linear_combination -(recover s D w) * hd

theorem result_order (hA : A.eval t = 0) (hv : (derivative A).eval t * v = 1)
    (hx : x-t ∈ I) (hw : w-v ∈ I) (hs : 0 < s) (Q : R[X]) :
    result s A Q x w - Q.eval t * v ∈ I^s := by
  have hq := frozen_order hA hv hx hw hs Q
  have hd := frozen_order hA hv hx hw hs (derivative A)
  have hrec := recover_order hv hw hs hd
  rw [result]
  convert (I^s).add_mem ((I^s).mul_mem_left (frozen s A Q x w) hrec)
    ((I^s).mul_mem_right v hq) using 1
  ring

end Newton

end Singmaster.Growing.Roots
