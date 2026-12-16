module

public import OAI.NumberTheory.ABC.HeightPrice.Close
public import OAI.NumberTheory.ABC.Cost.UpperMatrix
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
A single cold price, its finite-place samples and the exact soft-addition
rule used for both local transfer and residue comparison. Inputs are the
actual OAI sources at the pin in the build manifest; no price axiom.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


variable {K X : Type} [Field K] [NumberField K] [Finite X]

/-- Bundle *properties* of one and the same cold price. -/
structure Coherent (H : ColdPrice K) : Prop where
  menu : HeightPrice.Menu H
  product : H.ProductFormulaAt (RingHom.id K)

theorem exists_coherent (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, Coherent H := by
  obtain ⟨H, hm, hp⟩ := HeightPrice.exists_price K
  exact ⟨H, hm, hp⟩

section Soft
open Real
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}
  (P : PlanePrice v) {L : Layout Plane X} {s : Finset Plane}
  {a b c ε δ : ℝ} {T U : X → F}

/-- Ordinary sum with distinct costs. Works unchanged for zero summands. -/
theorem val_add_exp (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s)
    (hT : P.val L T ≤ ↑a) (hU : P.val L U ≤ ↑b)
    (hc : exp (a / Flat.width s) + exp (b / Flat.width s) ≤ exp (c / Flat.width s)) :
    P.val L (T + U) ≤ ↑c := by
  have h := P.val_sum_le_soft hs hL ![T,U]
  rw [Fin.sum_univ_two] at h
  refine h.trans ?_
  refine le_trans (soft_mono hw.le (d := ![↑a,↑b]) ?_) ?_
  · intro i
    fin_cases i
    · exact hT
    · exact hU
  · rw [← scaleBot_le_scaleBot (inv_pos.mpr hw), ← expBot_le_expBot,
      expBot_soft hw.ne', Fin.sum_univ_two]
    change exp ((Flat.width s)⁻¹ * a) + exp ((Flat.width s)⁻¹ * b) ≤ exp ((Flat.width s)⁻¹ * c)
    simpa only [div_eq_inv_mul] using hc

theorem val_add_small (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s)
    (hT : P.val L T ≤ ↑a) (hU : P.val L U ≤ ↑(a - δ))
    (hε : Flat.width s * exp (-δ / Flat.width s) ≤ ε) :
    P.val L (T + U) ≤ ↑(a + ε) := by
  refine val_add_exp P hs hL hw hT hU ?_
  rw [add_div, sub_eq_add_neg, add_div, exp_add, exp_add, ← mul_one (exp (a / _))]
  have h : exp (-δ / Flat.width s) ≤ ε / Flat.width s :=
    (le_div_iff₀' hw).mpr hε
  nlinarith only [mul_le_mul_of_nonneg_left
    (show 1 + exp (-δ / Flat.width s) ≤ exp (ε / Flat.width s) by
      linarith only [h, add_one_le_exp (ε / Flat.width s)]) (exp_pos (a / Flat.width s)).le]

end Soft

variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} (P : H.Sample (RingHom.id K) t v)

lemma av_eq (x : K) : P.av x = v.abv x ^ t := P.av_map x

/-- Divide by a largest entry, then apply the uniform local domination.
The hypothesis uses the ordinary number-field valuation, not the hot one. -/
theorem sample_bound (ht : 0 < t) (L : Layout Plane X) {T : X → K} {a : ℝ}
    (h : ∀ x, v.abv (T x) ≤ Real.exp a) :
    P.price.val L T ≤ H.val L T + ↑(t * a) := by
  rcases eq_or_ne T 0 with rfl|hne
  · simp
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have : Nonempty X := ⟨y⟩
  obtain ⟨x, hx⟩ := Finite.exists_max (v.abv ∘ T)
  have hpos : 0 < v.abv (T x) := (v.abv.pos hy).trans_le (hx y)
  have hnx : T x ≠ 0 := v.abv.pos_iff.mp hpos
  have hi (i : X) : P.av (((T x)⁻¹ • T) i) ≤ 1 := by
    rw [av_eq, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    exact Real.rpow_le_one (by positivity) ((inv_mul_le_iff₀ hpos).mpr (by
      rw [mul_one]; exact hx i)) ht.le
  have hp := P.upper L hi
  rw [P.price.val_smul, H.val_smul, trivAV_eq_one (inv_ne_zero hnx), logBot_one, zero_add] at hp
  have heq : P.av (T x)⁻¹ ≠ 0 := (P.av.pos (inv_ne_zero hnx)).ne'
  rw [logBot_of_ne_zero heq, map_inv₀, av_eq, Real.log_inv, Real.log_rpow hpos,
    P.price.val_eq_real L hne, H.val_eq_real L hne, ← WithBot.coe_add,
    WithBot.coe_le_coe] at hp
  rw [P.price.val_eq_real L hne, H.val_eq_real L hne, ← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [hp, mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hpos).mpr (h x)) ht.le]

end Singmaster.Growing.Price
