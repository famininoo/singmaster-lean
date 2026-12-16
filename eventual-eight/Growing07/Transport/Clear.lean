import Growing07.Transport.CorrectLeak

/-!
# Uniform integral clearing on one axis

For a shift with numerator a and denominator d the polynomial `chart`
is a product of integral linear factors. It is homogeneous of degree
m*ν in (a,d), independent of the input and output slots. Thus the
*same* scalar d^(m*ν) is paid on every block. The identities are valid
even in a nonreduced residue ring.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Axis

open Polynomial Finset
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m ν b : ℕ}

def factor (a d : R) (i j : ℕ) : R[X] :=
  C d * X + C (a + d*i - d*j)

def chart (a d : R) (i : Fin m) (j : Slot m ν) : R[X] :=
  C d ^ (m*ν - (j.2.val + (m-1)*ν)) * (factor a d i.val j.1.val ^ j.2.val *
    ∏ k ∈ univ.erase j.1, factor a d i.val k.val ^ ν)

def clear (b : ℕ) (w : ℕ → R) (a d : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => ∑ l ∈ range b, (w l * ((i.2.val+l).choose l:R)) *
    (chart a d i.1 j).coeff (i.2.val+l)

theorem map_clear (f : R →+* S) (b : ℕ) (w : ℕ → R) (a d : R) :
    (clear (m:=m) (ν:=ν) b w a d).map f = clear b (f ∘ w) (f a) (f d) := by
  ext i j
  simp only [clear, Matrix.map_apply, Matrix.of_apply, Function.comp_apply,
    _root_.map_sum, _root_.map_mul, map_natCast, ← coeff_map, chart, factor,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_natCast,
    map_C, map_X, _root_.map_add, _root_.map_sub]

theorem factor_eq (z d : R) (i j : ℕ) :
    factor (d*z) d i j = C d * taylor (z+i) (X-C (j:R)) := by
  simp only [factor, _root_.map_sub, _root_.map_add,
    _root_.map_mul, taylor_X, taylor_C]
  ring

theorem chart_eq (z d : R) (i : Fin m) (j : Slot m ν) :
    chart (d*z) d i j = C (d^(m*ν)) * taylor (z+i.val) (fundamental R j) := by
  rw [chart,fundamental, taylor_mul, taylor_pow]
  have tp :
      taylor (z+i.val) (∏ k ∈ univ.erase j.1, (X - C (k.val:R)) ^ ν) =
      ∏ k ∈ univ.erase j.1, taylor (z+i.val) (X - C (k.val:R)) ^ ν := by
    change taylorAlgHom (z+i.val) _ = _
    rw [_root_.map_prod]
    exact Finset.prod_congr rfl fun k _ => taylor_pow _ _ _
  rw [tp]
  simp only [factor_eq,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,← pow_mul, _root_.map_pow]
  rw [Nat.mul_comm ν (m-1),mul_mul_mul_comm (C d ^ j.2.val),← pow_add,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel (slot_bound j).le]

theorem clear_eq (b : ℕ) (w : ℕ → R) (z d : R) :
    clear (m:=m) (ν:=ν) b w (d*z) d = d^(m*ν) • corrected b w z := by
  ext i j
  rw [clear,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,corrected_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [chart_eq,coeff_C_mul,mul_left_comm]

theorem map_clear_eq (f : R →+* S) (b : ℕ) (w : ℕ → R)
    {a d : R} {z : S} (hz : f a = f d * z) :
    (clear (m:=m) (ν:=ν) b w a d).map f = (f d)^(m*ν) • corrected b (f ∘ w) z := by
  rw [map_clear,hz,clear_eq]

theorem clear_det (f : R →+* K)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    {a d : R} (hd : f d ≠ 0) {w : ℕ → R} (hb : 0 < b) (hw : w 0 = 1) :
    (clear (m:=m) (ν:=ν) b w a d).det ≠ 0 := by
  intro hz
  have e : ((clear (m:=m) (ν:=ν) b w a d).map f).det = 0 := by
    change (f.mapMatrix _).det = 0
    rw [← f.map_det,hz,map_zero]
  rw [map_clear_eq f b w (z:=f a/f d) (mul_div_cancel₀ _ hd).symm,Matrix.det_smul] at e
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd))
    (corrected_det_ne_zero hinj _ hb (by simp [hw])) e

theorem clear_simulate (f : R →+* S) {a d : R} {z z' : S} (hz : f a = f d * z)
    (h : (z'-z)^b = 0) {w : ℕ → R} (hw : ∀ l < b, f (w l) = (z'-z)^l) :
    (clear (m:=m) (ν:=ν) b w a d).map f = (f d)^(m*ν) • matrix z' := by
  rw [map_clear_eq f b w hz,corrected_eq_matrix h (w:=f ∘ w) hw]

theorem clear_leak {V B : Type} [Fintype V] [Fintype B] (f : R →+* K)
    {a d : R} {z : K} (hz : f a = f d * z) (b : ℕ) (w : ℕ → R)
    {x : Slot m ν → Matrix V B K} {y : Fin m → Matrix V B K} {r : ℝ}
    (h : LowRank r (discrepancy x (fun j => y j.1) (matrix z))) :
    LowRank (r + m * b * (Fintype.card V:ℝ))
      (discrepancy x (fun j => y j.1) ((clear b w a d).map f)) := by
  rw [map_clear_eq f b w hz]
  have e : discrepancy x (fun j => y j.1) ((f d)^(m*ν) • corrected b (f ∘ w) z) =
      (f d)^(m*ν) • discrepancy x (fun j => y j.1) (corrected b (f ∘ w) z) := by
    ext i j
    rw [discrepancy_apply, Matrix.smul_apply, Matrix.smul_apply, discrepancy_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [e]
  exact (corrected_leak b _ h).smul _

end Singmaster.Growing.Transport.Axis
