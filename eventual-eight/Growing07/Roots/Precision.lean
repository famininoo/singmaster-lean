import Growing07.Roots.Fraction
import Mathlib.Algebra.Ring.GeomSum

/-! Singmaster candidate v2.4, tables.tex, "Simultaneous high precision".
We do not need to choose Hensel branches.  Interpolate in a nilpotent
neighbourhood of each true node, then reduce modulo the common monic
simulation table.  This gives degree < 3U (rather than < U), still O(U),
with the same coefficient bound and one polynomial for all places. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

section Nil
variable {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
variable {b : ℕ} {t : T} {x : R}

/-- A polynomial vanishing at x also vanishes to the prescribed powered
precision at any t on that branch. -/
theorem nil_eval (h : (t - φ x)^b = 0) (P : R[X]) (hP : P.eval x = 0) :
    ((P.map φ).eval t)^b = 0 := by
  have hh := pow_dvd_pow_of_dvd (sub_dvd_eval_sub t (φ x) (P.map φ)) b
  rw [eval_map_apply, hP, map_zero, sub_zero, h, zero_dvd_iff] at hh
  exact hh

/-- Flatten the values 0 and 1 to order b without factorial denominators. -/
def mask (b : ℕ) (P : R[X]) := 1 - (1 - P^b)^b

theorem mask_zero (h : (t - φ x)^b = 0) (P : R[X])
    (hP : P.eval x = 0) : ((mask b P).map φ).eval t = 0 := by
  simp only [mask, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one, eval_sub,
    eval_one, eval_pow, nil_eval φ h P hP, sub_zero, one_pow, sub_self]

theorem mask_one (h : (t - φ x)^b = 0) (P : R[X]) (hP : P.eval x = 1) :
    ((mask b P).map φ).eval t = 1 := by
  have he := nil_eval φ h (1-P^b) (by rw [eval_sub,eval_one,eval_pow,hP,one_pow,sub_self])
  rw [mask,Polynomial.map_sub,Polynomial.map_one,eval_sub,eval_one,
    Polynomial.map_pow,eval_pow,he,sub_zero]

def localInv (b : ℕ) (x : R) (D : R[X]) : R[X] :=
  C (Ring.inverse (D.eval x)) * ∑ j ∈ range b, (1 - D * C (Ring.inverse (D.eval x)))^j

theorem localInv_spec (h : (t - φ x)^b = 0) (D : R[X]) (hD : IsUnit (D.eval x)) :
    (D.map φ).eval t * ((localInv b x D).map φ).eval t = 1 := by
  let E := 1 - D * C (Ring.inverse (D.eval x))
  have he := nil_eval φ h E (by
    rw [show E = _ from rfl,eval_sub,eval_one,eval_mul,eval_C,
      Ring.mul_inverse_cancel _ hD, sub_self])
  have hs : D * localInv b x D = 1 - E^b := by
    rw [localInv,← mul_assoc]
    change _ * ∑ j ∈ range b, E^j = _
    conv_lhs =>
      lhs
      rw [← sub_sub_cancel (1:R[X]) (D * C (Ring.inverse (D.eval x)))]
    exact mul_neg_geom_sum E b
  rw [← eval_mul,← Polynomial.map_mul,hs,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_pow,eval_sub,eval_one,eval_pow,he,sub_zero]

theorem ringInverse_unique {a z : T} (he : a * z = 1) : Ring.inverse a = z :=
  (IsUnit.of_mul_eq_one _ he).mul_left_cancel
    ((Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ he)).trans he.symm)

theorem map_inverse (a : R) (ha : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) :=
  (ringInverse_unique (by rw [← map_mul, Ring.mul_inverse_cancel _ ha,map_one])).symm

theorem localInv_eq (h : (t - φ x)^b = 0) (D : R[X]) (hD : IsUnit (D.eval x)) :
    ((localInv b x D).map φ).eval t = Ring.inverse ((D.map φ).eval t) :=
  (ringInverse_unique (localInv_spec φ h D hD)).symm

end Nil

variable {a U N M G b u : ℕ} {R : Type*} [CommRing R] (φ : ZMod N →+* R)

def sel (a U N i : ℕ) : (ZMod N)[X] :=
  C (Ring.inverse (red N ((derivative (grid a U)).eval (node a i)))) *
    (omitNode a U i).map (red N)

theorem sel_self {S : Star a U} (hS : S.Good N) (hu : u < U) :
    (sel a U N u).eval (red N (node a u)) = 1 := by
  rw [sel,eval_mul,eval_C,eval_map_apply,omit_own a hu]
  exact Ring.inverse_mul_cancel _ (S.good_grid hS hu)

theorem sel_other {i : ℕ} (hu : u < U) (h : u ≠ i) :
    (sel a U N i).eval (red N (node a u)) = 0 := by
  rw [sel,eval_mul,eval_map_apply,omit_other a hu h,map_zero,mul_zero]

def patch (a U b : ℕ) (f : ℕ → (ZMod N)[X]) :=
  ∑ i ∈ range U, mask b (sel a U N i) * f i

theorem patch_eval {S : Star a U} (hS : S.Good N) (hu : u < U)
    (f : ℕ → (ZMod N)[X]) {t : R} (ht : (t - φ (red N (node a u)))^b = 0) :
    ((patch a U b f).map φ).eval t = ((f u).map φ).eval t := by
  rw [patch, Polynomial.map_sum, eval_finsetSum, sum_eq_single_of_mem u (mem_range.mpr hu)]
  · rw [Polynomial.map_mul, eval_mul, mask_one φ ht _ (sel_self hS hu),one_mul]
  · intro i _ hne
    rw [Polynomial.map_mul, eval_mul, mask_zero φ ht _ (sel_other hu hne.symm), zero_mul]

/-- The correction is independent of the place and of the matched node. -/
def correct (a U b : ℕ) (F : ℤ[X]) (f : ℕ → (ZMod N)[X]) : ℤ[X] :=
  smallLift (patch a U b f %ₘ F.map (red N))

theorem correct_eval [NeZero N] {S : Star a U} (hS : S.Good N)
    (hu : u < U) {F : ℤ[X]} {t : R} (hF : (F.map (φ.comp (red N))).eval t = 0)
    (ht : (t - φ (red N (node a u)))^b = 0) (f : ℕ → (ZMod N)[X]) :
    ((correct a U b F f).map (φ.comp (red N))).eval t = ((f u).map φ).eval t := by
  rw [correct, ← Polynomial.map_map, map_smallLift, eval_map]
  rw [← Polynomial.map_map, eval_map] at hF
  rw [eval₂_modByMonic_eq_self_of_root hF,eval₂_eq_eval_map]
  exact patch_eval φ hS hu f ht

theorem correct_degree [Nontrivial (ZMod N)] (a U b : ℕ) {F : ℤ[X]} (hm : F.Monic)
    (hd : 0 < F.natDegree) (f : ℕ → (ZMod N)[X]) :
    (correct a U b F f).natDegree < F.natDegree := by
  have he : (F.map (red N)).natDegree = F.natDegree := hm.natDegree_map _
  have hn : F.map (red N) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at he
    omega
  exact (degree_smallLift _).trans_lt
    ((natDegree_modByMonic_lt _ (hm.map (red N)) hn).trans_le he.le)

theorem correct_bounds [NeZero N] (a U b : ℕ) (F : ℤ[X]) (f : ℕ → (ZMod N)[X]) (j : ℕ) :
    0 ≤ (correct a U b F f).coeff j ∧ (correct a U b F f).coeff j < (N:ℤ) :=
  smallLift_bounds _ _


/-- Raw branch shifts for the variable and for the reciprocal coordinate.
The integer sign `e` accounts for either direction of transport. -/
def onX (a N : ℕ) (e : ℤ) (l i : ℕ) : (ZMod N)[X] :=
  (C (red N e) * (C (red N (node a i)) - X))^l

def onW (a N b : ℕ) (e : ℤ) (l : ℕ) (D D' : ℤ[X]) (i : ℕ) : (ZMod N)[X] :=
  (C (red N e) * (C (Ring.inverse (red N (D.eval (node a i)))) -
    localInv b (red N (node a i)) (D'.map (red N))))^l

theorem correct_X [NeZero N] {S : Star a U} (hS : S.Good N)
    (hu : u < U) {F : ℤ[X]} {t : R} (hF : (F.map (φ.comp (red N))).eval t = 0)
    (ht : (t - φ (red N (node a u)))^b = 0) (e : ℤ) (l : ℕ) :
    ((correct a U b F (onX a N e l)).map (φ.comp (red N))).eval t =
      (φ (red N e) * (φ (red N (node a u)) - t))^l := by
  rw [correct_eval φ hS hu hF ht,onX, Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_sub,map_C,map_C,map_X,eval_pow,eval_mul,eval_sub,eval_C,eval_C,eval_X]

theorem correct_W [NeZero N] {S : Star a U} (hS : S.Good N)
    (hu : u < U) {F : ℤ[X]} {t : R} (hF : (F.map (φ.comp (red N))).eval t = 0)
    (ht : (t - φ (red N (node a u)))^b = 0) (e : ℤ) (l : ℕ) (D D' : ℤ[X])
    (hD : IsUnit (red N (D.eval (node a u)))) (hD' : IsUnit (red N (D'.eval (node a u)))) :
    ((correct a U b F (onW a N b e l D D')).map (φ.comp (red N))).eval t =
      (φ (red N e) * (Ring.inverse (φ (red N (D.eval (node a u)))) -
       Ring.inverse ((D'.map (φ.comp (red N))).eval t)))^l := by
  have hu' : IsUnit ((D'.map (red N)).eval (red N (node a u))) := by
    rw [eval_map_apply]
    exact hD'
  rw [correct_eval φ hS hu hF ht,onW,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_sub,map_C,map_C,eval_pow,eval_mul,eval_sub,eval_C,eval_C,
    map_inverse φ _ hD,localInv_eq φ ht _ hu',Polynomial.map_map]


/-- Changing the exponent at the same rational prime preserves units. -/
theorem unit_change_power {ℓ r : ℕ} [Fact ℓ.Prime] {z : ℤ} (hr : 0 < r)
    (hz : IsUnit (red (ℓ^r) z)) (k : ℕ) : IsUnit (red (ℓ^k) z) := by
  let φ₀ := ZMod.castHom (dvd_pow_self ℓ hr.ne') (ZMod ℓ)
  have hn : red ℓ z ≠ 0 := by
    rw [RingHom.ext_int (red ℓ) (φ₀.comp (red (ℓ^r)))]
    exact (hz.map φ₀).ne_zero
  have hco : z.natAbs.Coprime ℓ := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).mpr
    intro hd
    apply hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z ℓ).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  apply isUnit_of_dvd_unit _ (isUnit_mod (hco.pow_right k))
  rw [← map_natCast (red (ℓ^k))]
  exact _root_.map_dvd _ (Int.dvd_natAbs.mpr (dvd_refl z))

namespace Star
variable {ℓ r : ℕ} [Fact ℓ.Prime] (S : Star a U) (h : G.Coprime (ℓ^r))

theorem aux_unit (hr : 0 < r) (hbad : ¬ ℓ ∣ S.bad) (hu : u < U)
    (H H' : ℤ[X]) (k : ℕ) :
    IsUnit (red (ℓ^k) ((S.aux h H H').D₁.eval (node a u))) := by
  apply unit_change_power hr
  rw [← eval_map_apply,S.aux_D₁,eval_map_apply]
  exact S.base_unit (S.good_power Fact.out hbad r) hu H

theorem all_matches_W (hr : 0 < r) (hbad : ¬ ℓ ∣ S.bad) (hu : u < U)
    (ψ : ZMod (ℓ^b) →+* R) {t : R}
    (hF : ((S.sim h).map (ψ.comp (red (ℓ^b)))).eval t = 0)
    (ht : (t - ψ (red (ℓ^b) (node a u)))^b = 0) (e : ℤ) (l : ℕ) (H H' : ℤ[X]) :
    ((correct a U b (S.sim h)
      (onW a (ℓ^b) b e l (S.base H).D₁ (S.aux h H H').D₁)).map
        (ψ.comp (red (ℓ^b)))).eval t =
      (ψ (red (ℓ^b) e) * (Ring.inverse (ψ (red (ℓ^b) ((S.base H).D₁.eval (node a u)))) -
       Ring.inverse (((S.aux h H H').D₁.map (ψ.comp (red (ℓ^b)))).eval t)))^l :=
  correct_W ψ (S.good_power Fact.out hbad b) hu hF ht e l _ _
    (S.base_unit (S.good_power Fact.out hbad b) hu H) (S.aux_unit h hr hbad hu H H' b)

end Star

end Singmaster.Growing.Roots
