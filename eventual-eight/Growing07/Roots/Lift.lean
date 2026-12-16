import Growing07.Roots.Table

/-! Singmaster v2.4, tables.tex. Integral coefficient lifts and short simulation
tables over ℤ; M stands for the prime power, G for the digit polynomial. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

abbrev red (M : ℕ) : ℤ →+* ZMod M := Int.castRingHom (ZMod M)

/-- Canonical small nonnegative lift of an entire polynomial. -/
def smallLift {M : ℕ} (f : (ZMod M)[X]) : ℤ[X] :=
  ∑ j ∈ f.support, monomial j ((f.coeff j).val : ℤ)

theorem coeff_smallLift {M : ℕ} (f : (ZMod M)[X]) (j : ℕ) :
    (smallLift f).coeff j = ((f.coeff j).val : ℤ) := by
  unfold smallLift
  rw [finsetSum_coeff, sum_eq_single j]
  · simp only [coeff_monomial, ite_true]
  · intro k _ hkj
    simp [coeff_monomial, hkj]
  · intro hj
    simp [notMem_support_iff.mp hj]

theorem degree_smallLift {M : ℕ} (f : (ZMod M)[X]) :
    (smallLift f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_smallLift,coeff_eq_zero_of_natDegree_lt hj]
  simp

theorem map_smallLift {M : ℕ} [NeZero M] (f : (ZMod M)[X]) :
    (smallLift f).map (red M) = f := by
  ext j
  rw [coeff_map, coeff_smallLift, map_natCast, ZMod.natCast_zmod_val]

theorem smallLift_bounds {M : ℕ} [NeZero M] (f : (ZMod M)[X]) (j : ℕ) :
    0 ≤ (smallLift f).coeff j ∧ (smallLift f).coeff j < (M:ℤ) := by
  rw [coeff_smallLift]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast ZMod.val_lt _⟩

theorem map_red_eq_zero_iff {M : ℕ} {f : ℤ[X]} :
    f.map (red M) = 0 ↔ C (M:ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp only [coeff_map, coeff_zero, red, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem isUnit_mod {G M : ℕ} (h : G.Coprime M) : IsUnit (G:ZMod M) :=
  ⟨ZMod.unitOfCoprime G h, ZMod.coe_unitOfCoprime G h⟩

/-- CRT by lifting after division by G. No inverse with large coefficients
is ever multiplied in ℤ. -/
def perturb {G M : ℕ} (h : G.Coprime M) (f : ℤ[X]) : ℤ[X] :=
  C (G:ℤ) * smallLift (C (↑(ZMod.unitOfCoprime G h)⁻¹ : ZMod M) * f.map (red M))

theorem perturb_bound {G M : ℕ} [NeZero M] (h : G.Coprime M) (hG : 0 < G)
    (f : ℤ[X]) (j : ℕ) :
    0 ≤ (perturb h f).coeff j ∧ (perturb h f).coeff j < (G:ℤ) * M := by
  unfold perturb
  rw [coeff_C_mul]
  exact ⟨mul_nonneg (by positivity) (smallLift_bounds _ _).1,
    mul_lt_mul_of_pos_left (smallLift_bounds _ _).2 (by positivity)⟩

theorem degree_perturb {G M : ℕ} (h : G.Coprime M) (f : ℤ[X]) :
    (perturb h f).natDegree ≤ f.natDegree :=
  (natDegree_C_mul_le _ _).trans ((degree_smallLift _).trans
    ((natDegree_C_mul_le _ _).trans natDegree_map_le))

theorem map_perturb {G M : ℕ} [NeZero M] (h : G.Coprime M) (f : ℤ[X]) :
    (perturb h f).map (red M) = f.map (red M) := by
  rw [perturb, Polynomial.map_mul, map_C, map_natCast, map_smallLift,
    ← ZMod.coe_unitOfCoprime G h, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem map_perturb_zero {G M : ℕ} (h : G.Coprime M) (f : ℤ[X]) :
    (perturb h f).map (red G) = 0 :=
  map_red_eq_zero_iff.mpr (dvd_mul_right _ _)

namespace Star
variable {a U G M : ℕ} (S : Star a U) (h : G.Coprime M)

def E : ℤ[X] := perturb h (S.F - grid 0 (3*U))
def sim : ℤ[X] := grid 0 (3*U) + S.E h

theorem degree_E : (S.E h).natDegree ≤ U :=
  (degree_perturb _ _).trans S.short

theorem degree_sim (hU : 0 < U) : (S.sim h).natDegree = 3*U := by
  have hd : (S.E h).natDegree < (grid 0 (3*U)).natDegree := by
    rw [natDegree_grid]
    exact (S.degree_E h).trans_lt (by omega)
  rw [sim,natDegree_add_eq_left_of_natDegree_lt hd,natDegree_grid]

theorem monic_sim (hU : 0 < U) : (S.sim h).Monic := by
  apply (monic_grid 0 (3*U)).add_of_left
  apply degree_lt_degree
  rw [natDegree_grid]
  exact (S.degree_E h).trans_lt (by omega)

theorem map_sim [NeZero M] : (S.sim h).map (red M) = S.F.map (red M) := by
  rw [sim, E, Polynomial.map_add, map_perturb, Polynomial.map_sub, add_sub_cancel]

theorem map_sim_G : (S.sim h).map (red G) = (grid 0 (3*U)).map (red G) := by
  rw [sim, E, Polynomial.map_add, map_perturb_zero, add_zero]

theorem divides_rem (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) :
    C (G:ℤ) ∣ grid 0 m %ₘ S.sim h := by
  rw [← map_red_eq_zero_iff,map_modByMonic _ (S.monic_sim h hU),S.map_sim_G h]
  exact (modByMonic_eq_zero_iff_dvd ((monic_grid _ _).map _)).mpr
    (Polynomial.map_dvd _ (grid_dvd_grid _ hm))

/-- Integral quotient `P_ℓ`; its coefficient identity works before any choice of roots. -/
def P (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) : ℤ[X] :=
  (S.divides_rem h hU hm).choose

theorem P_spec (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) :
    grid 0 m %ₘ S.sim h = C (G:ℤ) * S.P h hU hm :=
  (S.divides_rem h hU hm).choose_spec

theorem degree_P (hU : 0 < U) (hG : 0 < G) {m : ℕ} (hm : 3*U ≤ m) :
    (S.P h hU hm).natDegree < 3*U := by
  have hne : S.sim h ≠ 1 := by
    intro h1
    have h2 := S.degree_sim h hU
    rw [h1,natDegree_one] at h2
    omega
  have ht := natDegree_modByMonic_lt (grid 0 m) (S.monic_sim h hU) hne
  rw [S.P_spec h hU hm,S.degree_sim h hU,natDegree_C_mul (by positivity)] at ht
  exact ht

theorem eval_P {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) {t : R}
    (ht : ((S.sim h).map φ).eval t = 0) :
    (∏ j : Fin m, (t - (j.val:R))) = (G:R) * ((S.P h hU hm).map φ).eval t := by
  rw [← map_falling_eval φ t m]
  have he := eval₂_modByMonic_eq_self_of_root (p:=grid 0 m) ((eval_map φ t).symm.trans ht)
  rw [S.P_spec h hU hm,eval₂_eq_eval_map,eval₂_eq_eval_map,
    Polynomial.map_mul,map_C,map_natCast,eval_mul,eval_C] at he
  exact he.symm

end Star

end Singmaster.Growing.Roots
