-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Digamma, trigamma and Stirling asymptotics on the positive reals

Facts (2.1)–(2.4) of Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture in the
interior of Pascal's triangle*: the derivatives `ψ = (log Γ)'`, `ψ'`, `ψ''` on `(0, ∞)` and their
asymptotics `ψ(x) = log x + O(1/x)`, `ψ'(x) = 1/x + O(1/x²)`, `ψ''(x) = -1/x² + O(1/x³)`, together
with Stirling's formula `log Γ(x) = x log x - x - (log x) / 2 + log √(2π) + O(1/x)`.

Proof outline. Log-convexity of `Γ` gives `ψ(x) ≤ log x ≤ ψ(x + 1) = ψ(x) + 1/x`. The recurrence
yields `ψ(x) - ψ(1) = ∑ₙ (1/(n+1) - 1/(n+x))`, which is differentiated term by term. The tails of
`∑ 1/(n+x)^2` and `∑ 1/(n+x)^3` are compared with telescoping sums. For Stirling, the remainder
`E` satisfies `E(x) - E(x+1) = (x + 1/2) log (1 + 1/x) - 1 ∈ [0, 1/x²]`, and `E(n) → 0` along the
integers by the factorial form of Stirling's formula, while `|E'| ≤ 3 / (2x)` controls `E` between
integers.
-/

namespace Singmaster

open Real Filter Topology

/-- The real digamma function `ψ = (log Γ)'`. -/
noncomputable def digammaR (x : ℝ) : ℝ := deriv (fun y => Real.log (Real.Gamma y)) x

/-- The real trigamma function `ψ'`. -/
noncomputable def trigammaR (x : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ 2

/-- `ψ''`. -/
noncomputable def tetragammaR (x : ℝ) : ℝ := -2 * ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ 3

theorem hasDerivAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (Real.Gamma y)) (digammaR x) x := by
  have hG : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  exact (hG.log (Real.Gamma_pos_of_pos hx).ne').hasDerivAt

private theorem log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

theorem digammaR_add_one {x : ℝ} (hx : 0 < x) : digammaR (x + 1) = digammaR x + 1 / x := by
  have h1 : HasDerivAt (fun y => Real.log (Real.Gamma (y + 1))) (digammaR (x + 1)) x := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < x + 1)).comp x ((hasDerivAt_id x).add_const 1)
    exact this.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun y => Real.log (Real.Gamma y) + Real.log y) (digammaR x + 1 / x) x := by
    convert (hasDerivAt_log_Gamma hx).add (Real.hasDerivAt_log hx.ne') using 1
    simp
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hx] with y hy using log_Gamma_add_one hy

private theorem digammaR_add_nat {x : ℝ} (hx : 0 < x) (N : ℕ) :
    digammaR (x + N) = digammaR x + ∑ k ∈ Finset.range N, 1 / (x + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hxN : 0 < x + N := by positivity
    rw [show x + ((N + 1 : ℕ) : ℝ) = (x + N) + 1 by push_cast; ring, digammaR_add_one hxN, ih,
      Finset.sum_range_succ]
    ring

/-- Slope bounds from log-convexity: `ψ(x) ≤ log x ≤ ψ(x+1)`. -/
private theorem digammaR_le_log {x : ℝ} (hx : 0 < x) : digammaR x ≤ Real.log x := by
  have hc := Real.convexOn_log_Gamma
  have h := hc.deriv_le_slope (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith : 0 < x + 1))
    (by linarith) (hasDerivAt_log_Gamma hx).differentiableAt
  have hd : deriv (Real.log ∘ Real.Gamma) x = digammaR x := rfl
  rw [hd, slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rwa [log_Gamma_add_one hx, add_sub_cancel_left] at h

private theorem log_le_digammaR_add_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ digammaR (x + 1) := by
  have hc := Real.convexOn_log_Gamma
  have h := hc.slope_le_deriv (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith : 0 < x + 1))
    (by linarith) (hasDerivAt_log_Gamma (by linarith : 0 < x + 1)).differentiableAt
  have hd : deriv (Real.log ∘ Real.Gamma) (x + 1) = digammaR (x + 1) := rfl
  rw [hd, slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rwa [log_Gamma_add_one hx, add_sub_cancel_left] at h

private theorem abs_digammaR_sub_log_le_of_pos {x : ℝ} (hx : 0 < x) :
    |digammaR x - Real.log x| ≤ 1 / x := by
  have h1 := digammaR_le_log hx
  have h2 := log_le_digammaR_add_one hx
  rw [digammaR_add_one hx] at h2
  rw [abs_le]
  constructor <;> simp only [one_div] at * <;> linarith

theorem abs_digammaR_sub_log_le : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |digammaR x - Real.log x| ≤ C / x :=
  ⟨1, fun _ hx => abs_digammaR_sub_log_le_of_pos (by linarith)⟩

private theorem summable_inv_add_pow {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + a) ^ k := by
  have h := (Real.summable_one_div_nat_add_rpow a k).2 (by exact_mod_cast hk)
  refine h.congr fun n => ?_
  rw [abs_of_pos (by positivity), Real.rpow_natCast]

private theorem tendsto_digammaR_sub {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => digammaR (x + N) - digammaR (1 + N)) atTop (𝓝 0) := by
  have hinv : ∀ a : ℝ, 0 < a → Tendsto (fun N : ℕ => 1 / (a + N)) atTop (𝓝 0) := fun a ha =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
  have hD : ∀ a : ℝ, 0 < a →
      Tendsto (fun N : ℕ => digammaR (a + N) - Real.log (a + N)) atTop (𝓝 0) := fun a ha =>
    squeeze_zero_norm (fun N => by
      simpa [Real.norm_eq_abs] using
        abs_digammaR_sub_log_le_of_pos (by positivity : 0 < a + (N : ℝ))) (hinv a ha)
  have hratio : Tendsto (fun N : ℕ => (x + N) / (1 + N)) atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x - 1)
    have h2 := h.const_add 1
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun N => ?_
    have : (0 : ℝ) < 1 + N := by positivity
    field_simp
    ring
  have hlog : Tendsto (fun N : ℕ => Real.log (x + N) - Real.log (1 + N)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simp only [Real.log_one] at this
    refine this.congr fun N => ?_
    simp only [Function.comp]
    rw [Real.log_div (by positivity) (by positivity)]
  have := ((hD x hx).sub (hD 1 one_pos)).add hlog
  simp only [sub_self, add_zero] at this
  refine this.congr fun N => ?_
  ring

private theorem summable_dgTerm {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x) := by
  have hs := ((summable_inv_add_pow one_pos le_rfl).add
    (summable_inv_add_pow hx le_rfl)).mul_left (|x - 1| / 2)
  refine Summable.of_norm_bounded hs fun n => ?_
  have hu : (0 : ℝ) < n + 1 := by positivity
  have hv : (0 : ℝ) < n + x := by positivity
  have h1 : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x) =
      (x - 1) * ((1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + x))) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, h1, abs_mul, abs_of_pos (by positivity : 0 < (1 / ((n : ℝ) + 1)) *
    (1 / ((n : ℝ) + x)))]
  have h2 : (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + x)) ≤
      (1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + x) ^ 2) / 2 := by
    have := sq_nonneg (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x))
    have e1 : (1 / ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by rw [one_div_pow]
    have e2 : (1 / ((n : ℝ) + x)) ^ 2 = 1 / ((n : ℝ) + x) ^ 2 := by rw [one_div_pow]
    nlinarith
  calc |x - 1| * ((1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + x)))
      ≤ |x - 1| * ((1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + x) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |x - 1| / 2 * (1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + x) ^ 2) := by ring

/-- Partial sums of the series for `ψ(x) - ψ(1)`. -/
private theorem sum_dgTerm {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + x)) =
      (digammaR (1 + N) - digammaR 1) - (digammaR (x + N) - digammaR x) := by
  rw [digammaR_add_nat one_pos, digammaR_add_nat hx, Finset.sum_sub_distrib]
  simp only [add_sub_cancel_left, add_comm (1 : ℝ), add_comm x]

private theorem digammaR_eq_series {x : ℝ} (hx : 0 < x) :
    digammaR x = digammaR 1 + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x)) := by
  have h1 := (summable_dgTerm hx).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => (digammaR (1 + N) - digammaR 1) - (digammaR (x + N) - digammaR x))
      atTop (𝓝 (digammaR x - digammaR 1)) := by
    have := (tendsto_digammaR_sub hx).neg.add_const (digammaR x - digammaR 1)
    simp only [neg_zero, zero_add] at this
    refine this.congr fun N => ?_
    ring
  have h3 := tendsto_nhds_unique h1 (h2.congr fun N => (sum_dgTerm hx N).symm)
  linarith

private theorem hasDerivAt_dgSeries {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + y))) (trigammaR x) x := by
  set m := min x 1 / 2 with hm
  have hm0 : 0 < m := by positivity
  have hxm : m < x := by
    have := min_le_left x 1
    simp only [hm]; linarith
  have h1m : m < 1 := by
    have := min_le_right x 1
    simp only [hm]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => 1 / ((n : ℝ) + m) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => 1 / ((n : ℝ) + y) ^ 2) (t := Set.Ioi m)
    (summable_inv_add_pow hm0 le_rfl) isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (Set.mem_Ioi.2 h1m) (by simp) (Set.mem_Ioi.2 hxm) |>.congr_deriv rfl
  · intro n y hy
    have hy1 : 0 < y := hm0.trans (Set.mem_Ioi.1 hy)
    have hy0 : 0 < (n : ℝ) + y := by positivity
    have := (((hasDerivAt_id y).const_add (n : ℝ)).inv hy0.ne').const_sub (1 / ((n : ℝ) + 1))
    convert this using 1
    · simp [one_div]
    · simp only [id]
      ring
  · intro n y hy
    have hy := Set.mem_Ioi.1 hy
    have hy1 : 0 < y := hm0.trans hy
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr

theorem hasDerivAt_digammaR {x : ℝ} (hx : 0 < x) : HasDerivAt digammaR (trigammaR x) x := by
  refine ((hasDerivAt_dgSeries hx).const_add (digammaR 1)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using digammaR_eq_series hy

theorem hasDerivAt_trigammaR {x : ℝ} (hx : 0 < x) : HasDerivAt trigammaR (tetragammaR x) x := by
  set m := x / 2 with hm
  have hm0 : 0 < m := by positivity
  have hxm : m < x := by simp only [hm]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => 2 * (1 / ((n : ℝ) + m) ^ 3))
    (g := fun (n : ℕ) (y : ℝ) => 1 / ((n : ℝ) + y) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => -2 * (1 / ((n : ℝ) + y) ^ 3)) (t := Set.Ioi m)
    ((summable_inv_add_pow hm0 (by norm_num)).mul_left 2) isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (Set.mem_Ioi.2 hxm) (summable_inv_add_pow (hm0.trans hxm) le_rfl) (Set.mem_Ioi.2 hxm)
  · rw [tsum_mul_left] at h
    exact h
  · intro n y hy
    have hy1 : 0 < y := hm0.trans (Set.mem_Ioi.1 hy)
    have hy0 : 0 < (n : ℝ) + y := by positivity
    have hp : HasDerivAt (fun y : ℝ => ((n : ℝ) + y) ^ 2) (2 * ((n : ℝ) + y)) y := by
      have h1 : HasDerivAt (fun y : ℝ => (n : ℝ) + y) 1 y := (hasDerivAt_id y).const_add (n : ℝ)
      exact ((hasDerivAt_pow 2 ((n : ℝ) + y)).comp y h1).congr_deriv (by simp)
    have := (hasDerivAt_const y (1 : ℝ)).fun_div hp (by positivity)
    convert this using 1
    field_simp
    ring
  · intro n y hy
    have hy := Set.mem_Ioi.1 hy
    have hy1 : 0 < y := hm0.trans hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + y) ^ 3)]
    have : (1 : ℝ) / ((n : ℝ) + y) ^ 3 ≤ 1 / ((n : ℝ) + m) ^ 3 := by
      gcongr
    simp only [abs_neg, abs_two]
    linarith

theorem trigammaR_pos {x : ℝ} (hx : 0 < x) : 0 < trigammaR x :=
  (summable_inv_add_pow hx le_rfl).tsum_pos (fun n => by positivity) 0 (by positivity)

private theorem hasSum_telescope {f : ℕ → ℝ} (h0 : ∀ n, f (n + 1) ≤ f n)
    (hf : Tendsto f atTop (𝓝 0)) : HasSum (fun n => f n - f (n + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.2 (h0 n))]
  simp only [Finset.sum_range_sub']
  simpa using hf.const_sub (f 0)

private theorem tendsto_inv_add_nat {a : ℝ} :
    Tendsto (fun N : ℕ => 1 / (a + N)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)

/-- `∑ₙ 1 / ((n + x) (n + x + 1)) = 1 / x`. -/
private theorem hasSum_inv_mul_succ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + x) * ((n : ℝ) + x + 1))) (1 / x) := by
  have h := hasSum_telescope (f := fun n : ℕ => 1 / ((n : ℝ) + x)) (fun n => by
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith))
    (by simpa [add_comm] using tendsto_inv_add_nat (a := x))
  simp only [Nat.cast_zero, zero_add] at h
  refine h.congr_fun fun n => ?_
  have : (0 : ℝ) < (n : ℝ) + x := by positivity
  push_cast
  field_simp
  ring

/-- `∑ₙ 2 / ((n + x) (n + x + 1) (n + x + 2)) = 1 / (x (x + 1))`. -/
private theorem hasSum_inv_mul_succ_succ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 2 / (((n : ℝ) + x) * ((n : ℝ) + x + 1) * ((n : ℝ) + x + 2)))
      (1 / (x * (x + 1))) := by
  have h := hasSum_telescope
    (f := fun n : ℕ => 1 / (((n : ℝ) + x) * ((n : ℝ) + x + 1))) (fun n => by
      push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (0 : ℝ) < (n : ℝ) + x := by positivity
      nlinarith)
    (by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (tendsto_inv_add_nat (a := x) |>.congr fun N => by rw [add_comm])
      have : (0 : ℝ) < (n : ℝ) + x := by positivity
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith)
  simp only [Nat.cast_zero, zero_add] at h
  refine h.congr_fun fun n => ?_
  have : (0 : ℝ) < (n : ℝ) + x := by positivity
  push_cast
  field_simp
  ring

private theorem trigammaR_eq_add {x : ℝ} (hx : 0 < x) :
    trigammaR x = 1 / x ^ 2 + trigammaR (x + 1) := by
  unfold trigammaR
  rw [(summable_inv_add_pow hx le_rfl).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  push_cast
  ring_nf

private theorem tetragammaSum_eq_add {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ 3 =
      1 / x ^ 3 + ∑' n : ℕ, 1 / ((n : ℝ) + (x + 1)) ^ 3 := by
  rw [(summable_inv_add_pow hx (by norm_num)).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  push_cast
  ring_nf

private theorem inv_le_trigammaR {x : ℝ} (hx : 0 < x) : 1 / x ≤ trigammaR x := by
  refine hasSum_le (fun n => ?_) (hasSum_inv_mul_succ hx) (summable_inv_add_pow hx le_rfl).hasSum
  have : (0 : ℝ) < (n : ℝ) + x := by positivity
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem trigammaR_add_one_le {x : ℝ} (hx : 0 < x) : trigammaR (x + 1) ≤ 1 / x := by
  refine hasSum_le (fun n => ?_) (summable_inv_add_pow (by linarith : 0 < x + 1) le_rfl).hasSum
    (hasSum_inv_mul_succ hx)
  have : (0 : ℝ) < (n : ℝ) + x := by positivity
  rw [show (n : ℝ) + (x + 1) = (n : ℝ) + x + 1 by ring]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem abs_trigammaR_sub_inv_le : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |trigammaR x - 1 / x| ≤ C / x ^ 2 := by
  refine ⟨1, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 := inv_le_trigammaR hx0
  have h2 := trigammaR_add_one_le hx0
  have h3 := trigammaR_eq_add hx0
  rw [abs_le]
  constructor <;> linarith [one_div_nonneg.2 (sq_nonneg x)]

private theorem tetragammaSum_ge {x : ℝ} (hx : 0 < x) :
    1 / (x * (x + 1)) ≤ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ 3 := by
  refine hasSum_le (fun n => ?_) (hasSum_inv_mul_succ_succ hx)
    ((summable_inv_add_pow hx (by norm_num)).hasSum.mul_left 2)
  have : (0 : ℝ) < (n : ℝ) + x := by positivity
  rw [mul_one_div]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  nlinarith [sq_nonneg ((n : ℝ) + x)]

private theorem tetragammaSum_succ_le {x : ℝ} (hx : 0 < x) :
    2 * ∑' n : ℕ, 1 / ((n : ℝ) + (x + 1)) ^ 3 ≤ 1 / (x * (x + 1)) := by
  refine hasSum_le (fun n => ?_)
    ((summable_inv_add_pow (by linarith : 0 < x + 1) (by norm_num)).hasSum.mul_left 2)
    (hasSum_inv_mul_succ_succ hx)
  have : (0 : ℝ) < (n : ℝ) + x := by positivity
  rw [show (n : ℝ) + (x + 1) = (n : ℝ) + x + 1 by ring, mul_one_div]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  nlinarith [sq_nonneg ((n : ℝ) + x)]

theorem abs_tetragammaR_add_inv_sq_le :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |tetragammaR x + 1 / x ^ 2| ≤ C / x ^ 3 := by
  refine ⟨2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 := tetragammaSum_ge hx0
  have h2 := tetragammaSum_succ_le hx0
  have h3 := tetragammaSum_eq_add hx0
  have hw1 : 1 / (x * (x + 1)) ≤ 1 / x ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hw2 : 1 / x ^ 2 - 1 / (x * (x + 1)) ≤ 1 / x ^ 3 := by
    have : 1 / x ^ 2 - 1 / (x * (x + 1)) = 1 / (x ^ 2 * (x + 1)) := by
      field_simp
      ring
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
  have h4 : (0 : ℝ) ≤ 1 / x ^ 3 := by positivity
  have h5 : 2 / x ^ 3 = 2 * (1 / x ^ 3) := by ring
  unfold tetragammaR
  rw [abs_le, h5]
  constructor <;> nlinarith

/-- The remainder in Stirling's formula for `log Γ`. -/
private noncomputable def stirlingRem (y : ℝ) : ℝ :=
  Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (Real.sqrt (2 * π)))

private theorem stirlingRem_sub {y : ℝ} (hy : 0 < y) :
    stirlingRem y - stirlingRem (y + 1) = (y + 1 / 2) * Real.log (1 + 1 / y) - 1 := by
  have hG := log_Gamma_add_one hy
  have hL : Real.log (1 + 1 / y) = Real.log (y + 1) - Real.log y := by
    rw [← Real.log_div (by positivity) hy.ne']
    congr 1
    field_simp
  rw [hL]
  unfold stirlingRem
  linear_combination (-1 : ℝ) * hG

/-- The step `a(y) = (y + 1/2) log (1 + 1/y) - 1` lies in `[0, 1/y²]`. -/
private theorem stirling_step_bounds {y : ℝ} (hy : 0 < y) :
    0 ≤ (y + 1 / 2) * Real.log (1 + 1 / y) - 1 ∧
      (y + 1 / 2) * Real.log (1 + 1 / y) - 1 ≤ 1 / y ^ 2 := by
  have hs0 : 0 < 1 / (2 * y + 1) := by positivity
  set s := 1 / (2 * y + 1) with hs
  have hs1 : s < 1 := by
    rw [hs, div_lt_one (by positivity)]
    linarith
  have hsy : (y + 1 / 2) * (2 * s) = 1 := by
    rw [hs]
    field_simp
  have hH := Real.hasSum_log_one_add_inv hy
  rw [← one_div] at hH
  refine ⟨?_, ?_⟩
  · have hle := le_hasSum hH 0 (fun j _ => by positivity)
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at hle
    nlinarith
  · have hr : s ^ 2 < 1 := by nlinarith
    have hg : HasSum (fun k : ℕ => 2 * s / 3 * (s ^ 2) ^ k + (if k = 0 then 4 * s / 3 else 0))
        (2 * s / 3 * (1 - s ^ 2)⁻¹ + 4 * s / 3) :=
      ((hasSum_geometric_of_lt_one (by positivity) hr).mul_left (2 * s / 3)).add
        (hasSum_ite_eq 0 (4 * s / 3))
    have hle := hasSum_le (fun k => ?_) hH hg
    · have hval : (y + 1 / 2) * (2 * s / 3 * (1 - s ^ 2)⁻¹ + 4 * s / 3) =
          1 + 1 / (12 * y * (y + 1)) := by
        have hden : 1 - s ^ 2 = (4 * y * (y + 1)) / (2 * y + 1) ^ 2 := by
          rw [hs]
          field_simp
          ring
        rw [hden, hs]
        field_simp
        ring
      have h1 : (y + 1 / 2) * Real.log (1 + 1 / y) ≤ 1 + 1 / (12 * y * (y + 1)) := by
        rw [← hval]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : 1 / (12 * y * (y + 1)) ≤ 1 / y ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg y])
      linarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one, pow_zero, ite_true]
        linarith
      · have h3 : (1 : ℝ) / (2 * k + 1) ≤ 1 / 3 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have h4 : s ^ (2 * k + 1) = s * (s ^ 2) ^ k := by ring
        simp only [hk.ne', ↓reduceIte, add_zero]
        rw [h4]
        have h5 : 0 ≤ s * (s ^ 2) ^ k := by positivity
        nlinarith

private theorem stirlingRem_nat_add_one (N : ℕ) :
    stirlingRem ((N : ℝ) + 1) =
      Real.log (Stirling.stirlingSeq (N + 1)) - Real.log (Real.sqrt π) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  rw [Stirling.log_stirlingSeq_formula, Nat.factorial_succ]
  unfold stirlingRem
  rw [Real.Gamma_nat_eq_factorial, Nat.cast_mul, Real.log_mul (by positivity) hfac.ne',
    Real.log_sqrt (by positivity), Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) Real.pi_pos.ne', Nat.cast_succ,
    Real.log_mul (by norm_num) hN.ne', Real.log_div hN.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private theorem tendsto_stirlingRem_nat :
    Tendsto (fun N : ℕ => stirlingRem ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 := ((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp h1).sub_const
    (Real.log (Real.sqrt π))
  simp only [sub_self] at h2
  exact h2.congr fun N => (stirlingRem_nat_add_one N).symm

private theorem hasDerivAt_stirlingRem {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingRem (digammaR y - Real.log y + 1 / (2 * y)) y := by
  have h1 := (((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hy.ne')).sub
    (hasDerivAt_id y) |>.add_const (Real.log (Real.sqrt (2 * π)))
  have h2 := (hasDerivAt_log_Gamma hy).sub h1
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  ring

private theorem tendsto_stirlingRem_add_nat {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => stirlingRem (x + N)) atTop (𝓝 0) := by
  have hB : ∀ N : ℕ, 1 ≤ N → ‖stirlingRem (x + N) - stirlingRem ((N : ℝ) + 1)‖ ≤
      3 / (2 * N) * |x - 1| := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := (convex_Ici (N : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := stirlingRem) (f' := fun y => digammaR y - Real.log y + 1 / (2 * y))
      (C := 3 / (2 * N)) (x := (N : ℝ) + 1) (y := x + N)
      (fun y hy =>
        (hasDerivAt_stirlingRem (by have := Set.mem_Ici.1 hy; linarith)).hasDerivWithinAt)
      (fun y hy => by
        have hy := Set.mem_Ici.1 hy
        have hy0 : 0 < y := by linarith
        have h1 := abs_digammaR_sub_log_le_of_pos hy0
        rw [Real.norm_eq_abs]
        have h2 : |1 / (2 * y)| = 1 / (2 * y) := abs_of_pos (by positivity)
        have h3 : 1 / y ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le (by linarith) hy
        calc |digammaR y - Real.log y + 1 / (2 * y)|
            ≤ |digammaR y - Real.log y| + |1 / (2 * y)| := abs_add_le _ _
          _ ≤ 3 / (2 * N) := by
            rw [h2]
            have : 1 / (2 * y) = (1 / y) / 2 := by field_simp
            rw [this]
            have h4 : 3 / (2 * (N : ℝ)) = (1 / (N : ℝ)) * (3 / 2) := by field_simp
            rw [h4]
            nlinarith)
      (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
    convert this using 2
    rw [Real.norm_eq_abs, show x + (N : ℝ) - ((N : ℝ) + 1) = x - 1 by ring]
  have hlim : Tendsto (fun N : ℕ => ‖stirlingRem ((N : ℝ) + 1)‖ + 3 / 2 * |x - 1| * (1 / (N : ℝ)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_stirlingRem_nat).norm
    have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 * |x - 1|)
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hb := hB N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have : 3 / (2 * (N : ℝ)) * |x - 1| = 3 / 2 * |x - 1| * (1 / (N : ℝ)) := by
    field_simp
  rw [this] at hb
  have h5 := norm_sub_norm_le (stirlingRem (x + N)) (stirlingRem ((N : ℝ) + 1))
  linarith

/-- Telescoping: `E(x) - E(x + N) = ∑_{k<N} a(x + k)`, hence it lies in `[0, 2/x]`. -/
private theorem stirlingRem_sub_add_nat_bounds {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    0 ≤ stirlingRem x - stirlingRem (x + N) ∧ stirlingRem x - stirlingRem (x + N) ≤ 2 / x := by
  have hx0 : 0 < x := by linarith
  have key : stirlingRem x - stirlingRem (x + N) =
      ∑ k ∈ Finset.range N, ((x + k + 1 / 2) * Real.log (1 + 1 / (x + k)) - 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← stirlingRem_sub (by positivity : 0 < x + N)]
      push_cast
      rw [add_assoc x (N : ℝ) 1]
      ring
  rw [key]
  refine ⟨Finset.sum_nonneg fun k _ => (stirling_step_bounds (by positivity)).1, ?_⟩
  have hsum := (summable_inv_add_pow hx0 le_rfl).sum_le_tsum (Finset.range N)
    (fun i _ => by positivity)
  have hT : ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ 2 ≤ 2 / x := by
    have h2 := trigammaR_add_one_le hx0
    have h3 := trigammaR_eq_add hx0
    have h4 : 1 / x ^ 2 ≤ 1 / x := one_div_le_one_div_of_le hx0 (by nlinarith)
    have : trigammaR x = ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ 2 := rfl
    have h5 : 2 / x = 1 / x + 1 / x := by ring
    linarith
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hsum.trans hT)
  rw [show 1 / ((k : ℝ) + x) ^ 2 = 1 / (x + k) ^ 2 by rw [add_comm]]
  exact (stirling_step_bounds (by positivity)).2

theorem abs_log_Gamma_sub_stirling_le : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |Real.log (Real.Gamma x) -
      (x * Real.log x - x - Real.log x / 2 + Real.log (Real.sqrt (2 * π)))| ≤ C / x := by
  refine ⟨2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hE : Real.log (Real.Gamma x) -
      (x * Real.log x - x - Real.log x / 2 + Real.log (Real.sqrt (2 * π))) = stirlingRem x := by
    unfold stirlingRem
    ring
  rw [hE]
  have hlim : Tendsto (fun N : ℕ => stirlingRem x - stirlingRem (x + N)) atTop
      (𝓝 (stirlingRem x - 0)) := tendsto_const_nhds.sub (tendsto_stirlingRem_add_nat hx0)
  rw [sub_zero] at hlim
  have h1 : 0 ≤ stirlingRem x :=
    ge_of_tendsto' hlim fun N => (stirlingRem_sub_add_nat_bounds hx N).1
  have h2 : stirlingRem x ≤ 2 / x :=
    le_of_tendsto' hlim fun N => (stirlingRem_sub_add_nat_bounds hx N).2
  rw [abs_of_nonneg h1]
  exact h2

end Singmaster
