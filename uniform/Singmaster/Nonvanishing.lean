import Singmaster.Multiplier
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Singmaster
open MvPolynomial

private theorem eval_multiplier_nonzero_aux {R : Type*} [CommRing R] [IsDomain R]
    {w t a b k l A m n D u v : ℕ}
    (h : Conflict w t (a,k) (b,l)) (hA : 0 < A)
    (hmn : m ≤ n) (hn : n ≤ D*l) (hu : u ≤ D*l) (hv : v ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w)
    (hcast : ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ A*(a+b+4*(D*l)) → (z:R) ≠ 0) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (a:R)+u else (b:R)+v)
      (multiplier R m n A) ≠ 0 := by
  let E := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (a:R)+u else (b:R)+v)
  have hEC (r : R) : E (C r) = r := by simp [E]
  have hE0 : E (X 0) = (a:R)+u := by simp [E]
  have hE1 : E (X 1) = (b:R)+v := by simp [E]
  have hlin (c d : ℤ) (i j : ℕ) (hcd : c ≠ 0 ∨ d ≠ 0)
      (hc : c.natAbs ≤ A) (hd : d.natAbs ≤ A) (hi : i ≤ D*l) (hj : j ≤ D*l) :
      (c:R)*((a:R)+u)+(d:R)*((b:R)+v) -
        ((c:R)*(i:R)+(d:R)*(j:R)) ≠ 0 := by
    let z : ℤ := c*((a:ℤ)+u)+d*((b:ℤ)+v) - (c*(i:ℤ)+d*(j:ℤ))
    have hz : z ≠ 0 := sub_ne_zero.mpr (bounded_direction_nonzero h hcd hc hd hu hv hi hj hw)
    have hbound : z.natAbs ≤ A*(a+b+4*(D*l)) := by
      have hrew : z = c*((a:ℤ)+u-i)+d*((b:ℤ)+v-j) := by dsimp [z]; ring
      rw [hrew]
      have h1 : ((a:ℤ)+u-i).natAbs ≤ a+u+i := by omega
      have h2 : ((b:ℤ)+v-j).natAbs ≤ b+v+j := by omega
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have hh1 := Nat.mul_le_mul hc h1
      have hh2 := Nat.mul_le_mul hd h2
      exact (Nat.add_le_add hh1 hh2).trans (by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega))
    simpa only [z,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast] using hcast z hz hbound
  change E (multiplier R m n A) ≠ 0
  simp only [multiplier, allLines, lineBlock, map_mul, map_pow, map_prod, map_sub,
    map_add, hEC, hE0, hE1]
  apply mul_ne_zero
  · apply pow_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hr' : r ≤ D*l := ((Finset.mem_range.mp hr).le.trans hmn).trans hn
    simpa using hlin 1 0 r 0 (Or.inl (by decide)) (by omega)
      (by simp) hr' (by omega)
  · apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    obtain ⟨c,d⟩ := z
    have had := mem_normals.mp hz
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    apply pow_ne_zero
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact hlin c d i j had.2.2.1 had.1 had.2.1
      (((Finset.mem_range.mp hi).le.trans hmn).trans hn)
      ((Finset.mem_range.mp hj).le.trans hn)

/-- The grid multiplier does not vanish at the designated true point
in a characteristic above the explicit coefficient-value bound. -/
theorem multiplier_not_mem_pointIdeal {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {w t a b k l A m n D u v : ℕ}
    (h : Conflict w t (a,k) (b,l)) (hA : 0 < A)
    (hmn : m ≤ n) (hn : n ≤ D*l) (hu : u ≤ D*l) (hv : v ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w)
    (hp : A*(a+b+4*(D*l)) < p) :
    multiplier K m n A ∉ pointIdeal ((a:K)+u) ((b:K)+v) := by
  rw [mem_pointIdeal]
  apply eval_multiplier_nonzero_aux h hA hmn hn hu hv hw
  intro z hz hbound he
  have hdiv := (CharP.intCast_eq_zero_iff K p z).mp he
  exact hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    (by simpa using hbound.trans_lt hp))

theorem multiplier_eval_int_ne_zero
    {w t a b k l A m n D u v : ℕ}
    (h : Conflict w t (a,k) (b,l)) (hA : 0 < A)
    (hmn : m ≤ n) (hn : n ≤ D*l) (hu : u ≤ D*l) (hv : v ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (a:ℤ)+u else (b:ℤ)+v)
      (multiplier ℤ m n A) ≠ 0 := by
  exact eval_multiplier_nonzero_aux h hA hmn hn hu hv hw (fun _ hz _ => hz)

end Singmaster
