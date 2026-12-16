/-
SPDX-License-Identifier: Apache-2.0
The lemma eventually_red_ne_zero below adapts the algebraic integer argument in
openai/math (d8a83e95f2784780115951f4e26343f0de305676),
lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/AlgebraicTransport/Coefficients.lean.
All subsequent lifting is by the Newton lemma in Mathlib and a conductor argument.
-/
import Growing07.Price.Primes
import Mathlib.Dynamics.Newton
import OAI.NumberTheory.ABC.Witt.Basic

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price

open Polynomial NumberField Filter OAI.NumberTheory.ABC.Witt

/-- The same finite exceptional set works for every residue map. -/
theorem eventually_red_ne_zero {K : Type*} [Field K] {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {A : Type*} [CommRing A]

private lemma aeval_int_hom {B : Type*} [CommRing B] (g : A →+* B) (x : A) (P : ℤ[X]) :
    g (aeval x P) = aeval (g x) P :=
  (aeval_algHom_apply g.toIntAlgHom x P).symm

private lemma powerLift (B : PowerBasis ℤ A) (red : A →+* ZMod p)
    (hd : red (aeval B.gen (derivative (minpoly ℤ B.gen))) ≠ 0) :
    ∃ φ : A →+* W p s (ZMod p), W.base.comp φ = red := by
  let x : W p s (ZMod p) := W.teich (red B.gen)
  have hx : W.base x = red B.gen := W.base_teich _
  have h₀ : IsNilpotent (aeval x (minpoly ℤ B.gen)) := by
    refine ⟨s, W.pow_s_eq_zero ?_⟩
    rw [aeval_int_hom, hx, ← aeval_int_hom, minpoly.aeval, map_zero]
  have h₁ : IsUnit (aeval x (derivative (minpoly ℤ B.gen))) := by
    rw [W.isUnit_iff, aeval_int_hom, hx, ← aeval_int_hom]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨r, hr, he⟩ := (existsUnique_nilpotent_sub_and_aeval_eq_zero h₀ h₁).exists
  have hbr : W.base r = red B.gen := by
    have hh := (hr.map W.base).eq_zero
    rwa [map_sub, hx, sub_eq_zero, eq_comm] at hh
  let φ := B.lift r he
  have hagree : W.base.toIntAlgHom.comp φ = red.toIntAlgHom := by
    apply B.algHom_ext
    simp [φ, B.lift_gen, hbr]
  exact ⟨φ.toRingHom, RingHom.ext fun a => DFunLike.congr_fun hagree a⟩

private lemma descale (S : Subalgebra ℤ A) (d : ℤ)
    (h : ∀ x : A, (d : A) * x ∈ S) (red : A →+* ZMod p) (hu : (d : ZMod p) ≠ 0)
    (φ : S →+* W p s (ZMod p)) (hag : W.base.comp φ = red.comp S.val.toRingHom) :
    ∃ ψ : A →+* W p s (ZMod p), W.base.comp ψ = red := by
  let f : A → S := fun x => ⟨d * x, h x⟩
  let c := (d : W p s (ZMod p))
  have hc : IsUnit c := by
    rw [W.isUnit_iff, show c = _ from rfl, map_intCast]
    exact isUnit_iff_ne_zero.mpr hu
  let g : A → W p s (ZMod p) := fun x => Ring.inverse c * φ (f x)
  have hg (x) : c * g x = φ (f x) := by
    rw [show g x = _ from rfl, ← mul_assoc, Ring.mul_inverse_cancel _ hc, one_mul]
  let ψ : A →+* W p s (ZMod p) := {
    toFun := g
    map_zero' := hc.mul_left_cancel (by
      rw [hg, show f 0 = 0 by ext; simp [f], map_zero, mul_zero])
    map_one' := hc.mul_left_cancel (by
      rw [hg, show f 1 = (d : S) by ext; simp [f], map_intCast, mul_one])
    map_add' := fun x y => hc.mul_left_cancel (by
      rw [hg, show f (x + y) = f x + f y by ext; simp [f, mul_add], map_add, mul_add, hg, hg])
    map_mul' := fun x y => hc.mul_left_cancel (hc.mul_left_cancel (by
      rw [hg, show c * (c * (g x * g y)) = c * g x * (c * g y) by ac_rfl, hg, hg,
        ← map_mul, show f x * f y = (d : S) * f (x * y) by ext; simp [f]; ac_rfl,
        map_mul, map_intCast])) }
  refine ⟨ψ, RingHom.ext fun x => ?_⟩
  change W.base (g x) = red x
  apply mul_left_cancel₀ hu
  have e : W.base (φ (f x)) = red ((d : A) * x) := DFunLike.congr_fun hag (f x)
  rw [← hg, map_mul W.base, map_mul red, map_intCast red, show W.base c = d by simp [c]] at e
  exact e

/-- Lift every degree-one reduction, not just a handpicked subsequence.
The lift respects all ring operations on the chosen centres: the Teichmüller
section is used only as a Newton starting point, never as the resulting map. -/
theorem eventually_redW (K : Type*) [Field K] [NumberField K] (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ redW : 𝓞 K →+* W p s (ZMod p), W.base.comp redW = red := by
  obtain ⟨S, B, d, hd, h⟩ := exists_order K
  have hdeg : (minpoly ℤ B.gen).natDegree ≠ 0 :=
    (minpoly.natDegree_pos B.isIntegral_gen).ne'
  let δ := aeval B.gen (derivative (minpoly ℤ B.gen))
  have hδ : δ ≠ 0 := by
    intro hzero
    have hdiv := minpoly.isIntegrallyClosed_dvd B.isIntegral_gen hzero
    exact (natDegree_derivative_lt hdeg).not_ge
      (natDegree_le_of_dvd hdiv (derivative_ne_zero.mpr hdeg))
  have hδ' : (δ : 𝓞 K) ≠ 0 := fun h0 => hδ (Subtype.ext h0)
  have hd' : (d : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hd
  filter_upwards [eventually_red_ne_zero hδ', eventually_red_ne_zero hd'] with p hp hp' _ red
  obtain ⟨φ, hφ⟩ := powerLift (s := s) B (red.comp S.val.toRingHom) (hp red)
  exact descale S d h red (by simpa using hp' red) φ hφ

/-- Arbitrarily large primes with a compatible reduction and a full
length-`s` Witt lift of that same reduction. -/
theorem frequently_redW (K : Type*) [Field K] [NumberField K] (s : ℕ) [NeZero s] :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p)
      (redW : 𝓞 K →+* W p s (ZMod p)), W.base.comp redW = red := by
  refine ((frequently_red K).and_eventually (eventually_redW K s)).mono ?_
  rintro p ⟨⟨hp, ⟨red⟩⟩, h⟩
  exact ⟨hp, red, h red⟩

end Singmaster.Growing.Price
