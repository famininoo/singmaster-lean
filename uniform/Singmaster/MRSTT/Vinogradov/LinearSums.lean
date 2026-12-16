-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Vinogradov.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vinogradov's estimate: the linear sums (IK Step VI)

We prove `vino_dBound : VinoDBound`, i.e. `vinoD α X ≤ 3 X²` and
`vinoD α X ≤ C (|α| X² + |α|⁻¹) log (3 X)`.

Each inner sum is bounded by `hfun X (θ - round θ)` where `hfun X x = min (X, 1 / (2 |x|))`
(geometric sum).  For `α > 0` the integers `s ∈ [-X, X]` are grouped by `r = round (α s)`; on
the part of such a fibre lying on one side of `r` the distances `|α s - r|` are at least
`α j`, `j = 0, 1, …` (rank argument), which gives the harmonic sum.
-/

namespace Singmaster

open Finset
open scoped Real

namespace VinoD

theorem vinoE_nat_mul (x : ℝ) (n : ℕ) : vinoE (x * n) = vinoE x ^ n := by
  induction n with
  | zero => simp [vinoE_zero]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, vinoE_add, ih, pow_succ]

theorem vinoE_int (n : ℤ) : vinoE n = 1 := by
  rw [vinoE, show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℤ → M) (X : ℕ) :
    ∑ t ∈ Icc (1 : ℤ) X, f t = ∑ i ∈ range X, f ((i : ℤ) + 1) := by
  refine Finset.sum_nbij' (fun t => (t - 1).toNat) (fun i : ℕ => (i : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp only [mem_Icc] at ht; simp only [mem_range]; omega
  · intro i hi; simp only [mem_Icc]; simp only [mem_range] at hi; omega
  · intro t ht; simp only [mem_Icc] at ht; omega
  · intro i _; omega
  · intro t ht; simp only [mem_Icc] at ht; congr 1; omega

theorem norm_vinoE_sub_one (x : ℝ) : ‖vinoE x - 1‖ = ‖2 * Real.sin (π * x)‖ := by
  have : vinoE x = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
    rw [vinoE]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one]
  congr 3; ring

theorem four_mul_abs_le (x : ℝ) (h2 : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖vinoE x - 1‖ := by
  have hπ := Real.pi_pos
  have hpx : |π * x| = π * |x| := by rw [abs_mul, abs_of_pos hπ]
  have h1 : |π * x| ≤ π := by rw [hpx]; nlinarith [abs_nonneg x]
  have h3 : 2 / π * (π * |x|) ≤ Real.sin (π * |x|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [abs_nonneg x])
  have h4 : 2 / π * (π * |x|) = 2 * |x| := by field_simp
  rw [norm_vinoE_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi h1, hpx]
  linarith

/-- Geometric sum bound. -/
theorem norm_geom_le (x : ℝ) (hx : x ≠ 0) (h2 : |x| ≤ 1 / 2) (X : ℕ) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (x * t)‖ ≤ 1 / (2 * |x|) := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have h4 := four_mul_abs_le x h2
  have hz1 : vinoE x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at h4; linarith
  have hsum : ∑ t ∈ Icc (1 : ℤ) X, vinoE (x * t) =
      vinoE x * ((vinoE x ^ X - 1) / (vinoE x - 1)) := by
    rw [sum_Icc_one]
    have : ∀ i : ℕ, vinoE (x * (((i : ℤ) + 1 : ℤ) : ℝ)) = vinoE x * vinoE x ^ i := by
      intro i
      have := vinoE_nat_mul x (i + 1)
      push_cast at this ⊢
      rw [this, pow_succ, mul_comm]
    simp only [this]
    rw [← mul_sum, geom_sum_eq (sub_ne_zero.1 hz1)]
  rw [hsum, norm_mul, norm_vinoE, one_mul, norm_div]
  have hn : ‖vinoE x ^ X - 1‖ ≤ 2 := by
    calc ‖vinoE x ^ X - 1‖ ≤ ‖vinoE x ^ X‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_vinoE]; norm_num
  have hpos : 0 < ‖vinoE x - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-- `min (X, 1 / (2 |x|))`, written so as to be total. -/
noncomputable def hfun (X : ℕ) (x : ℝ) : ℝ := 1 / max (2 * |x|) (1 / (X : ℝ))

theorem hfun_zero {X : ℕ} (hX : 1 ≤ X) : hfun X 0 = X := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold hfun
  rw [abs_zero, mul_zero, max_eq_right (by positivity)]
  field_simp

theorem hfun_neg (X : ℕ) (x : ℝ) : hfun X (-x) = hfun X x := by
  rw [hfun, hfun, abs_neg]

theorem hfun_anti {X : ℕ} (hX : 1 ≤ X) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    hfun X y ≤ hfun X x := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold hfun
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  refine one_div_le_one_div_of_le (lt_max_of_lt_right (by positivity)) ?_
  exact max_le_max (by linarith) le_rfl

theorem hfun_le_inv {X : ℕ} (hX : 1 ≤ X) {x : ℝ} (hx : x ≠ 0) :
    hfun X x ≤ 1 / (2 * |x|) := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hx' : 0 < |x| := abs_pos.2 hx
  unfold hfun
  exact one_div_le_one_div_of_le (by positivity) (le_max_left _ _)

theorem norm_sum_le_X (θ : ℝ) (X : ℕ) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ X := by
  calc ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ ∑ t ∈ Icc (1 : ℤ) X, ‖vinoE (θ * t)‖ :=
        norm_sum_le _ _
    _ = X := by simp [norm_vinoE]

theorem norm_sum_le_hfun (θ : ℝ) {X : ℕ} (hX : 1 ≤ X) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ hfun X (θ - round θ) := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hshift : ∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t) =
      ∑ t ∈ Icc (1 : ℤ) X, vinoE ((θ - round θ) * t) := by
    refine sum_congr rfl fun t _ => ?_
    have : θ * t = (θ - round θ) * t + ((round θ * t : ℤ) : ℝ) := by push_cast; ring
    rw [this, vinoE_add, vinoE_int, mul_one]
  rw [hshift]
  by_cases hc : 2 * |θ - round θ| ≤ 1 / (X : ℝ)
  · have : hfun X (θ - round θ) = X := by
      unfold hfun; rw [max_eq_right hc]; field_simp
    rw [this]
    exact norm_sum_le_X _ X
  · rw [not_le] at hc
    have hne : θ - round θ ≠ 0 := by
      intro h; rw [h, abs_zero, mul_zero] at hc
      exact absurd hc (not_lt.2 (by positivity))
    have hm : hfun X (θ - round θ) = 1 / (2 * |θ - round θ|) := by
      unfold hfun; rw [max_eq_left hc.le]
    rw [hm]
    exact norm_geom_le _ hne (abs_sub_round θ) X

/-- Rank argument: integers `s` with `α s ≥ r` have `α s - r ≥ α j` for their rank `j`. -/
theorem rank_bound {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℝ) (T : Finset ℤ)
    (hT : ∀ s ∈ T, r ≤ α * s) :
    ∑ s ∈ T, hfun X (α * s - r) ≤ ∑ j ∈ range T.card, hfun X (α * j) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl _ (hlt a h)
    rw [sum_insert haT, card_insert_of_notMem haT, sum_range_succ]
    have ih' := ih fun s hs => hT s (mem_insert_of_mem hs)
    have hra := hT a (mem_insert_self _ _)
    set m : ℤ := ⌈r / α⌉ with hm
    have hmr : r ≤ α * m := by
      have := Int.le_ceil (r / α)
      rw [← hm] at this
      rw [div_le_iff₀ hα] at this
      linarith
    have hma : m ≤ a := by
      rw [hm, Int.ceil_le, div_le_iff₀ hα]; linarith
    have hsub : T ⊆ Ico m a := by
      intro x hx
      rw [mem_Ico]
      refine ⟨?_, hlt x hx⟩
      have h1 := hT x (mem_insert_of_mem hx)
      rw [hm, Int.ceil_le, div_le_iff₀ hα]; linarith
    have hcard : (T.card : ℤ) ≤ a - m := by
      have := card_le_card hsub
      rw [Int.card_Ico] at this
      omega
    have hcard' : (T.card : ℝ) ≤ a - m := by exact_mod_cast hcard
    have : hfun X (α * a - r) ≤ hfun X (α * (T.card : ℕ)) := by
      refine hfun_anti hX (by positivity) ?_
      nlinarith
    linarith

theorem range_sum_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) {n N : ℕ} (hn : n ≤ N)
    (hN : 1 ≤ N) :
    ∑ j ∈ range n, hfun X (α * j) ≤ X + (1 + Real.log N) / (2 * α) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hpos : 0 ≤ (1 + Real.log N) / (2 * α) := by positivity
  cases n with
  | zero => simp only [range_zero, sum_empty, ge_iff_le]; positivity
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, hfun_zero hX]
    have h1 : ∀ j ∈ range n,
        hfun X (α * ((j + 1 : ℕ) : ℝ)) ≤ (1 / (2 * α)) * (1 / ((j : ℝ) + 1)) := by
      intro j _
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hne : α * ((j + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      refine (hfun_le_inv hX hne).trans (le_of_eq ?_)
      rw [abs_of_pos (by push_cast; positivity)]
      push_cast
      field_simp
    have h2 := sum_le_sum h1
    rw [← mul_sum] at h2
    have h3 : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) = ((harmonic n : ℚ) : ℝ) := by
      simp [harmonic]
    rw [h3] at h2
    have h4 : ((harmonic n : ℚ) : ℝ) ≤ 1 + Real.log N := by
      refine (harmonic_le_one_add_log n).trans ?_
      have : Real.log n ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos n with rfl | hpn
        · simpa using hlog
        · exact Real.log_le_log (by exact_mod_cast hpn) (by exact_mod_cast (by omega : n ≤ N))
      linarith
    have h5 : (1 / (2 * α)) * ((harmonic n : ℚ) : ℝ) ≤ (1 + Real.log N) / (2 * α) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    linarith

theorem one_sided {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℝ) (T : Finset ℤ) {N : ℕ}
    (hN : 1 ≤ N) (hc : T.card ≤ N) (hT : ∀ s ∈ T, r ≤ α * s) :
    ∑ s ∈ T, hfun X (α * s - r) ≤ X + (1 + Real.log N) / (2 * α) :=
  (rank_bound hX hα r T hT).trans (range_sum_le hX hα hc hN)

theorem card_Icc_X (X : ℕ) : (Icc (-(X : ℤ)) X).card = 2 * X + 1 := by
  rw [Int.card_Icc]; omega

theorem fiber_bound {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℤ) :
    ∑ s ∈ (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r),
        hfun X (α * s - round (α * s)) ≤
      2 * (X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α)) := by
  set T := (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r) with hTdef
  have hN : 1 ≤ 3 * X := by omega
  have hTc : T.card ≤ 3 * X := by
    have : T.card ≤ (Icc (-(X : ℤ)) X).card := card_le_card (filter_subset _ _)
    rw [card_Icc_X] at this
    omega
  have hcongr : ∑ s ∈ T, hfun X (α * s - round (α * s)) = ∑ s ∈ T, hfun X (α * s - r) := by
    refine sum_congr rfl fun s hs => ?_
    rw [hTdef, mem_filter] at hs
    rw [hs.2]
  rw [hcongr, ← sum_filter_add_sum_filter_not T (fun s : ℤ => r ≤ α * s)]
  have hpos : ∑ s ∈ T.filter (fun s : ℤ => r ≤ α * s), hfun X (α * s - r) ≤
      X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α) :=
    one_sided hX hα r _ hN ((card_le_card (filter_subset _ _)).trans hTc)
      fun s hs => (mem_filter.1 hs).2
  have hneg : ∑ s ∈ T.filter (fun s : ℤ => ¬ r ≤ α * s), hfun X (α * s - r) ≤
      X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α) := by
    set U := T.filter (fun s : ℤ => ¬ r ≤ α * s) with hU
    have hinj : Function.Injective (fun s : ℤ => -s) := neg_injective
    have hsum : ∑ s ∈ U, hfun X (α * s - r) =
        ∑ y ∈ U.image (fun s : ℤ => -s), hfun X (α * y - ((-r : ℤ) : ℝ)) := by
      rw [sum_image (fun a _ b _ h => hinj h)]
      refine sum_congr rfl fun s _ => ?_
      rw [← hfun_neg]
      congr 1
      push_cast
      ring
    rw [hsum]
    refine one_sided hX hα _ _ hN ?_ ?_
    · refine (card_image_le).trans ?_
      exact (card_le_card (filter_subset _ _)).trans hTc
    · intro y hy
      rw [mem_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have := (mem_filter.1 hs).2
      rw [not_le] at this
      push_cast
      linarith
  linarith

theorem sum_hfun_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) :
    ∑ s ∈ Icc (-(X : ℤ)) X, hfun X (α * s - round (α * s)) ≤
      (2 * α * X + 2) * (2 * (X + (1 + Real.log (3 * X)) / (2 * α))) := by
  set R : ℤ := ⌊α * X + 1 / 2⌋ with hR
  have hRle : (R : ℝ) ≤ α * X + 1 / 2 := Int.floor_le _
  have hR0 : 0 ≤ R := Int.floor_nonneg.2 (by positivity)
  have hmaps : ∀ s ∈ Icc (-(X : ℤ)) X, round (α * s) ∈ Icc (-R) R := by
    intro s hs
    rw [mem_Icc] at hs
    have hs1 : |(s : ℝ)| ≤ X := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have h1 : |α * s| ≤ α * X := by
      rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hs1 hα.le
    have h2 := abs_sub_round (α * s)
    have h3 : |((round (α * s) : ℤ) : ℝ)| ≤ α * X + 1 / 2 := by
      calc |((round (α * s) : ℤ) : ℝ)| = |α * s - (α * s - round (α * s))| := by ring_nf
        _ ≤ |α * s| + |α * s - round (α * s)| := abs_sub _ _
        _ ≤ α * X + 1 / 2 := by linarith
    rw [abs_le] at h3
    rw [mem_Icc]
    constructor
    · have : -(round (α * s)) ≤ R := Int.le_floor.2 (by push_cast; linarith [h3.1])
      omega
    · exact Int.le_floor.2 h3.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hbound : ∀ r ∈ Icc (-R) R,
      ∑ s ∈ (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r),
        hfun X (α * s - round (α * s)) ≤ 2 * (X + (1 + Real.log (3 * X)) / (2 * α)) := by
    intro r _
    have := fiber_bound hX hα r
    push_cast at this
    exact this
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  have hc : (((R + 1 - -R).toNat : ℕ) : ℝ) ≤ 2 * α * X + 2 := by
    have : (((R + 1 - -R).toNat : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
      have : ((R + 1 - -R).toNat : ℤ) = 2 * R + 1 := by omega
      have h2 : (((R + 1 - -R).toNat : ℕ) : ℝ) = (((R + 1 - -R).toNat : ℤ) : ℝ) := by norm_cast
      rw [h2, this]; push_cast; ring
    rw [this]; linarith
  have hnn : 0 ≤ 2 * (X + (1 + Real.log (3 * X)) / (2 * α)) := by
    have : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX
      linarith)
    positivity
  exact mul_le_mul_of_nonneg_right hc hnn

theorem alg_bound {α x L : ℝ} (hα : 0 < α) (hx : 1 ≤ x) (hL : 1 ≤ L) :
    (2 * α * x + 2) * (2 * (x + (1 + L) / (2 * α))) ≤ 8 * (α * x ^ 2 + α⁻¹) * L := by
  have hx0 : 0 < x := by linarith
  have hamgm : 2 * x ≤ α * x ^ 2 + α⁻¹ := by
    have : α * x ^ 2 + α⁻¹ - 2 * x = (α * x - 1) ^ 2 / α := by field_simp; ring
    have h2 : 0 ≤ (α * x - 1) ^ 2 / α := by positivity
    linarith
  have hexp : (2 * α * x + 2) * (2 * (x + (1 + L) / (2 * α))) =
      4 * α * x ^ 2 + 2 * x * (1 + L) + 4 * x + 2 * (1 + L) * α⁻¹ := by
    field_simp; ring
  rw [hexp]
  have hi : 0 < α⁻¹ := inv_pos.2 hα
  have h1 : 4 * α * x ^ 2 ≤ 4 * (α * x ^ 2) * L := by nlinarith [mul_pos hα (pow_pos hx0 2)]
  have h2 : 2 * x * (1 + L) + 4 * x ≤ 8 * x * L := by nlinarith
  have h3 : 8 * x * L ≤ 4 * (α * x ^ 2 + α⁻¹) * L := by nlinarith
  have h4 : 2 * (1 + L) * α⁻¹ ≤ 4 * L * α⁻¹ := by nlinarith
  nlinarith [mul_pos hα (pow_pos hx0 2)]

theorem vinoD_neg (α : ℝ) (X : ℕ) : vinoD (-α) X = vinoD α X := by
  unfold vinoD
  refine sum_equiv (Equiv.neg ℤ) (fun i => by simp [mem_Icc]; omega) fun s _ => ?_
  refine congrArg (‖·‖) (sum_congr rfl fun t _ => ?_)
  congr 1
  simp

theorem vinoD_le_sum {X : ℕ} (hX : 1 ≤ X) (α : ℝ) :
    vinoD α X ≤ ∑ s ∈ Icc (-(X : ℤ)) X, hfun X (α * s - round (α * s)) :=
  sum_le_sum fun s _ => norm_sum_le_hfun (α * s) hX

theorem vinoD_le_triv (α : ℝ) (X : ℕ) : vinoD α X ≤ 3 * (X : ℝ) ^ 2 := by
  have h : vinoD α X ≤ ∑ s ∈ Icc (-(X : ℤ)) X, (X : ℝ) :=
    sum_le_sum fun s _ => norm_sum_le_X (α * s) X
  rw [sum_const, card_Icc_X, nsmul_eq_mul] at h
  push_cast at h
  have : (X : ℝ) ≤ X ^ 2 ∨ X = 0 := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · right; exact h0
    · left; have : (1 : ℝ) ≤ X := by exact_mod_cast h0
      nlinarith
  rcases this with h1 | h1
  · nlinarith [sq_nonneg (X : ℝ)]
  · subst h1; simp at h ⊢; linarith

theorem vinoD_le_log {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) :
    vinoD α X ≤ 8 * (α * (X : ℝ) ^ 2 + α⁻¹) * Real.log (3 * X) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 1 ≤ Real.log (3 * X) := by
    have h3 : Real.exp 1 ≤ 3 * X := by
      have := Real.exp_one_lt_d9
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  exact (vinoD_le_sum hX α).trans ((sum_hfun_le hX hα).trans (alg_bound hα hX1 hL))

end VinoD

theorem vino_dBound : VinoDBound := by
  refine ⟨8, by norm_num, fun α X hα hX => ⟨VinoD.vinoD_le_triv α X, ?_⟩⟩
  rcases hα.lt_or_gt with hneg | hpos
  · rw [← VinoD.vinoD_neg, abs_of_neg hneg]
    exact VinoD.vinoD_le_log hX (neg_pos.2 hneg)
  · have := VinoD.vinoD_le_log hX hpos
    rwa [abs_of_pos hpos]

end Singmaster
