import Growing07.Roots.Interpolation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Singmaster v2.4, tables.tex: congruent fractions and the single reciprocal.
The excluded integer is the product of derivatives at the designated nodes,
rather than a discriminant. No hypothesis on the other roots is used. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

def raw (c e e' : ℤ) (P : ℤ[X]) : ℤ[X] := C c * (C e * X + C e' * P)

def val (a : ℕ) (e e' : ℤ) (y : ℕ → ℤ) (u : ℕ) : ℤ :=
  e * node a u + e' * y u

namespace Star

variable {a U G M m : ℕ} (S : Star a U) (h : G.Coprime M)

def bad : ℕ := ∏ u ∈ range U, ((derivative S.F).eval (node a u)).natAbs

theorem bad_pos : 0 < S.bad := by
  apply prod_pos
  intro u hu
  exact Int.natAbs_pos.mpr (S.simple (mem_range.mp hu))

def Good (M : ℕ) : Prop :=
  ∀ u < U, IsUnit (red M ((derivative S.F).eval (node a u)))

theorem good_of_coprime (hc : S.bad.Coprime M) : S.Good M := by
  intro u hu
  apply isUnit_of_dvd_unit _ (isUnit_mod hc)
  rw [← map_natCast (red M)]
  apply _root_.map_dvd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact dvd_prod_of_mem _ (mem_range.mpr hu)

theorem good_power {ℓ : ℕ} (hℓ : ℓ.Prime) (hbad : ¬ ℓ ∣ S.bad) (b : ℕ) :
    S.Good (ℓ ^ b) :=
  S.good_of_coprime ((hℓ.coprime_iff_not_dvd.mpr hbad).symm.pow_right b)

theorem good_V (hS : S.Good M) {u : ℕ} (hu : u < U) :
    IsUnit (red M (S.V.eval (node a u))) := by
  have ht := hS u hu
  rw [S.derivative_F hu,map_mul] at ht
  exact isUnit_of_dvd_unit (dvd_mul_left _ _) ht

theorem good_grid (hS : S.Good M) {u : ℕ} (hu : u < U) :
    IsUnit (red M ((derivative (grid a U)).eval (node a u))) := by
  have ht := hS u hu
  rw [S.derivative_F hu,map_mul] at ht
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) ht

theorem good_diff (hS : S.Good M) {u j : ℕ} (hu : u < U) (hj : j < U) (hne : u ≠ j) :
    IsUnit (red M (node a u) - red M (node a j)) := by
  have ht := S.good_grid hS hu
  rw [derivative_grid a hu,_root_.map_prod] at ht
  rw [← map_sub]
  exact isUnit_of_dvd_unit (dvd_prod_of_mem (fun i => red M (node a u - node a i)) (mem_erase.mpr ⟨hne.symm,mem_range.mpr hj⟩)) ht

theorem grid_dvd_of_vanish (hS : S.Good M) {P : (ZMod M)[X]}
    (hv : ∀ u < U, P.eval (red M (node a u)) = 0) :
    (grid a U).map (red M) ∣ P := by
  simp only [grid, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  apply prod_dvd_of_coprime
  · intro u hu j hj hne
    exact isCoprime_X_sub_C_of_isUnit_sub
      (S.good_diff hS (mem_range.mp hu) (mem_range.mp hj) hne)
  · intro u hu
    exact dvd_iff_isRoot.mpr (hv u (mem_range.mp hu))

theorem eval_P_red [NeZero M] (hU : 0 < U) (hm : 3*U ≤ m) {u : ℕ} (hu : u < U)
    {N y : ℤ} (hN : red M N = (G:ZMod M))
    (hy : (grid 0 m).eval (node a u) = N*y) :
    ((S.P h hU hm).map (red M)).eval (red M (node a u)) = red M y := by
  have ht : ((S.sim h).map (red M)).eval (red M (node a u)) = 0 := by
    rw [S.map_sim h,eval_map_apply,S.eval_F hu,map_zero]
  have hh := S.eval_P h (red M) hU hm ht
  rw [← map_falling_eval (red M) _ m,eval_map_apply,hy,map_mul,hN] at hh
  exact (isUnit_mod h).mul_left_cancel hh.symm

theorem raw_match [NeZero M] (hU : 0 < U) (hm : 3*U ≤ m)
    {N c : ℤ} (hN : red M N = (G:ZMod M)) (hc : ((U-1).factorial:ℤ) ∣ c)
    (e e' : ℤ) (y : ℕ → ℤ) (hy : ∀ u < U, (grid 0 m).eval (node a u) = N * y u)
    {u : ℕ} (hu : u < U) :
    ((raw c e e' (S.P h hU hm)).map (red M)).eval (red M (node a u)) =
      ((interpolate a U c (val a e e' y)).map (red M)).eval (red M (node a u)) := by
  rw [eval_map_apply,eval_map_apply,eval_interpolate a hu hc]
  simp only [raw, eval_mul,eval_C,eval_add,eval_X,val,map_mul,map_add]
  rw [← eval_map_apply, S.eval_P_red h hU hm hu hN (hy _ hu)]

/-- The auxiliary denominator. -/
def denom (M : ℕ) := smallLift (S.V.map (red M))

theorem denom_map [NeZero M] : (S.denom M).map (red M) = S.V.map (red M) :=
  map_smallLift _

theorem denom_degree (hU : 0 < U) : (S.denom M).natDegree ≤ 2*U :=
  (degree_smallLift _).trans (natDegree_map_le.trans (S.degree_V hU).le)

/-- The modular, not integer, quotient of the difference. -/
def adjust (a U M : ℕ) (H H' : ℤ[X]) :=
  smallLift ((H' - H).map (red M) /ₘ (grid a U).map (red M))

theorem adjust_spec [NeZero M] (hS : S.Good M) {H H' : ℤ[X]}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) :
    (grid a U).map (red M) * (adjust a U M H H').map (red M) =
      (H' - H).map (red M) := by
  have hd : (grid a U).map (red M) ∣ (H' - H).map (red M) := by
    apply S.grid_dvd_of_vanish hS
    intro u hu
    rw [Polynomial.map_sub,eval_sub,hval u hu, sub_self]
  rw [adjust,map_smallLift]
  obtain ⟨P,hP⟩ := hd
  rw [hP, mul_divByMonic_cancel_left _ ((monic_grid _ _).map _)]

theorem adjust_degree [Nontrivial (ZMod M)] {H H' : ℤ[X]} :
    (adjust a U M H H').natDegree ≤ max H'.natDegree H.natDegree - U := by
  apply (degree_smallLift _).trans
  rw [natDegree_divByMonic _ ((monic_grid a U).map _)]
  have hde : ((grid a U).map (red M)).natDegree = U := by
    rw [((monic_grid a U).natDegree_map _),natDegree_grid]
  rw [hde]
  exact Nat.sub_le_sub_right (natDegree_map_le.trans (natDegree_sub_le _ _)) _

def num (H H' : ℤ[X]) := S.denom M * H' - adjust a U M H H' * S.sim h

theorem num_map [NeZero M] (hS : S.Good M) {H H' : ℤ[X]}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) :
    (S.num h H H').map (red M) = (S.V * H).map (red M) := by
  have he := S.adjust_spec hS hval
  rw [Polynomial.map_sub] at he
  rw [num, Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul, S.denom_map,
    S.map_sim h,F,Polynomial.map_mul,Polynomial.map_mul]
  linear_combination -S.V.map (red M) * he

theorem num_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) (H H' : ℤ[X])
    {t : R} (ht : ((S.sim h).map φ).eval t = 0) :
    ((S.num h H H').map φ).eval t =
      ((S.denom M).map φ).eval t * (H'.map φ).eval t := by
  rw [num,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    eval_sub,eval_mul,eval_mul,ht,mul_zero,sub_zero]

theorem degree_raw (hU : 0 < U) (hG : 0 < G) (hm : 3*U ≤ m) (c e e' : ℤ) :
    (raw c e e' (S.P h hU hm)).natDegree ≤ 3*U-1 := by
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_C_mul_le _ _).trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
  · rw [natDegree_X]; omega
  · have := S.degree_P h hU hG hm
    omega

theorem degree_num [Nontrivial (ZMod M)] (hU : 0 < U) {H H' : ℤ[X]}
    (h₁ : H.natDegree ≤ 3*U-1) (h₂ : H'.natDegree ≤ 3*U-1) :
    (S.num h H H').natDegree ≤ 5*U-1 := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · have hh := S.denom_degree (M:=M) hU
    omega
  · have hh := adjust_degree (a:=a) (M:=M) (U:=U) (H:=H) (H':=H')
    rw [S.degree_sim h hU]
    omega

end Star

/-- Integral chart inputs, before evaluating in any one coefficient ring. -/
structure Chart where
  F : ℤ[X]
  V : ℤ[X]
  J : ℤ[X]

namespace Chart
variable (D : Chart)

def A := D.V * D.F
def Q := D.J * derivative D.F
def D₁ := derivative D.A

theorem derivative_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) {t : R}
    (ht : (D.F.map φ).eval t = 0) :
    (D.D₁.map φ).eval t = (D.V.map φ).eval t * ((derivative D.F).map φ).eval t := by
  rw [D₁,A,derivative_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    eval_add,eval_mul,eval_mul,ht,mul_zero,zero_add]

theorem root_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) {t : R}
    (ht : (D.F.map φ).eval t = 0) : (D.A.map φ).eval t = 0 := by
  rw [A,Polynomial.map_mul,eval_mul,ht,mul_zero]

theorem value_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) {t y : R}
    (ht : (D.F.map φ).eval t = 0) (hy : (D.J.map φ).eval t = (D.V.map φ).eval t * y) :
    (D.Q.map φ).eval t = (D.D₁.map φ).eval t * y := by
  rw [Q,D.derivative_eval φ ht,Polynomial.map_mul,eval_mul,hy]
  ring

theorem derivative_unit {R : Type*} [CommRing R] (φ : ℤ →+* R) {t : R}
    (ht : (D.F.map φ).eval t = 0) (hV : IsUnit ((D.V.map φ).eval t))
    (hd : IsUnit (((derivative D.F).map φ).eval t)) : IsUnit ((D.D₁.map φ).eval t) := by
  rw [D.derivative_eval φ ht]
  exact hV.mul hd

theorem degrees {U : ℕ} (hf : D.F.natDegree ≤ 3*U)
    (hv : D.V.natDegree ≤ 2*U) (hj : D.J.natDegree ≤ 5*U) :
    D.A.natDegree ≤ 5*U ∧ D.Q.natDegree ≤ 8*U := by
  constructor
  · exact natDegree_mul_le.trans (by omega)
  · have := natDegree_derivative_le D.F
    exact natDegree_mul_le.trans (by omega)

end Chart

namespace Star
variable {a U G M m : ℕ} (S : Star a U) (h : G.Coprime M)

def base (H : ℤ[X]) : Chart := ⟨S.F, S.V, S.V * H⟩
def aux (H H' : ℤ[X]) : Chart := ⟨S.sim h,S.denom M,S.num h H H'⟩

theorem base_eq {u : ℕ} (hu : u < U) (H : ℤ[X]) :
    (S.base H).Q.eval (node a u) =
      (S.base H).D₁.eval (node a u) * H.eval (node a u) := by
  simp only [base,Chart.Q,Chart.D₁,Chart.A,derivative_mul,eval_add,eval_mul,S.eval_F hu]
  ring

theorem base_unit (hS : S.Good M) {u : ℕ} (hu : u < U) (H : ℤ[X]) :
    IsUnit (red M ((S.base H).D₁.eval (node a u))) := by
  simp only [base,Chart.D₁,Chart.A,derivative_mul,eval_add,eval_mul,S.eval_F hu,
    mul_zero,zero_add,map_mul]
  exact (S.good_V hS hu).mul (hS u hu)

theorem aux_eq {R : Type*} [CommRing R] (φ : ℤ →+* R) (H H' : ℤ[X])
    {t : R} (ht : ((S.sim h).map φ).eval t = 0) :
    ((S.aux h H H').Q.map φ).eval t =
      ((S.aux h H H').D₁.map φ).eval t * (H'.map φ).eval t :=
  (S.aux h H H').value_eval φ ht (S.num_eval h φ H H' ht)

theorem aux_A [NeZero M] (H H' : ℤ[X]) :
    (S.aux h H H').A.map (red M) = (S.base H).A.map (red M) := by
  simp only [aux,base,Chart.A,Polynomial.map_mul,S.map_sim h,S.denom_map]

theorem aux_D₁ [NeZero M] (H H' : ℤ[X]) :
    (S.aux h H H').D₁.map (red M) = (S.base H).D₁.map (red M) := by
  rw [Chart.D₁,Chart.D₁,← derivative_map,← derivative_map,S.aux_A]

theorem aux_Q [NeZero M] (hS : S.Good M) {H H' : ℤ[X]}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) :
    (S.aux h H H').Q.map (red M) = (S.base H).Q.map (red M) := by
  unfold aux base Chart.Q
  dsimp only
  rw [Polynomial.map_mul,S.num_map h hS hval,← derivative_map,S.map_sim h,
    derivative_map,← Polynomial.map_mul]

end Star

end Singmaster.Growing.Roots
