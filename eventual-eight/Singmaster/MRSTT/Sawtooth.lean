-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The truncated Fourier series of the sawtooth

Iwaniec–Kowalski (4.18), used as equation (3.5) of Matomäki–Radziwiłł–Shao–Tao–Teräväinen,
*Singmaster's conjecture in the interior of Pascal's triangle*:
`|1/2 - {x} - ∑_{n ≤ N} sin (2 π n x) / (π n)| ≤ 6 / (1 + N ‖x‖)`
(`abs_sawtooth_sub_sawPartial_le`). The complex form of the partial sum is
`sum_exp_div_eq_sum_sin`.

The proof avoids the convergence of the full series. Put `S_N(t) = ∑_{n ≤ N} sin (2 π n t)/(π n)`
and `g(t) = 1/2 - t - S_N(t)`. The derivative of `g` is `-D_N(t)`, with the Dirichlet kernel
`D_N(t) = sin ((2N+1) π t) / sin (π t)`, and `g (1/2) = 0`. With `a = (2N+1) π`, the two
functions `g(t) - (cos (a t) ∓ 1) / (a sin (π t))` are monotone on `(0, 1/2]`, which gives
`|g(t)| ≤ 2 / (a sin (π t))`. Periodicity and oddness reduce the general case to `(0, 1/2]`.
-/

namespace Singmaster

open Real

/-- The partial sum `∑_{n ≤ N} sin (2 π n t) / (π n)` of the Fourier series of the sawtooth. -/
noncomputable def sawPartial (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Real.sin (2 * π * n * t) / (π * n)

/-- The Dirichlet kernel identity `1 + 2 ∑_{n ≤ N} cos (2 n θ) = sin ((2N+1) θ) / sin θ`. -/
theorem dirichlet_kernel (N : ℕ) {θ : ℝ} (h : Real.sin θ ≠ 0) :
    1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * n * θ) =
      Real.sin ((2 * N + 1) * θ) / Real.sin θ := by
  induction N with
  | zero => simp [div_self h]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ← add_assoc, ih]
    have h1 : (2 * ((N + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((N + 1 : ℕ) : ℝ) * θ + θ := by ring
    have h2 : (2 * (N : ℝ) + 1) * θ = 2 * ((N + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    field_simp
    ring

theorem hasDerivAt_sawPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (sawPartial N) (2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * π * n * t)) t := by
  have h : ∀ n ∈ Finset.Icc 1 N, HasDerivAt (fun t : ℝ => Real.sin (2 * π * n * t) / (π * n))
      (2 * Real.cos (2 * π * n * t)) t := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      positivity
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * n * t) (2 * π * n) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π * n)
    have h2 := (h1.sin).div_const (π * n)
    convert h2 using 1
    field_simp
  have := HasDerivAt.fun_sum h
  rw [← Finset.mul_sum] at this
  exact this

theorem hasDerivAt_saw_g (N : ℕ) {t : ℝ} (ht : Real.sin (π * t) ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / 2 - t - sawPartial N t)
      (-(Real.sin ((2 * N + 1) * π * t) / Real.sin (π * t))) t := by
  have h := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).sub (hasDerivAt_sawPartial N t)
  convert h using 1
  · rfl
  · have := dirichlet_kernel N ht
    have e : ∀ n : ℕ, 2 * π * n * t = 2 * n * (π * t) := fun n => by ring
    simp_rw [e]
    rw [show (2 * (N : ℝ) + 1) * π * t = (2 * N + 1) * (π * t) by ring, ← this]
    ring

/-- The comparison function `g(t) - (cos (a t) + c) / (a sin (π t))`, `a = (2N+1) π`. -/
noncomputable def sawF (N : ℕ) (c t : ℝ) : ℝ :=
  1 / 2 - t - sawPartial N t -
    (Real.cos ((2 * N + 1) * π * t) + c) / ((2 * N + 1) * π * Real.sin (π * t))

theorem hasDerivAt_sawF (N : ℕ) (c : ℝ) {t : ℝ} (ht : Real.sin (π * t) ≠ 0) :
    HasDerivAt (sawF N c) (π * Real.cos (π * t) * (Real.cos ((2 * N + 1) * π * t) + c) /
        ((2 * N + 1) * π * Real.sin (π * t) ^ 2)) t := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha : (2 * (N : ℝ) + 1) * π ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (2 * (N : ℝ) + 1) * π * t) ((2 * (N : ℝ) + 1) * π) t := by
    simpa using (hasDerivAt_id t).const_mul ((2 * (N : ℝ) + 1) * π)
  have hc := h1.cos.add_const c
  have h2 : HasDerivAt (fun t : ℝ => (2 * (N : ℝ) + 1) * π * Real.sin (π * t))
      ((2 * (N : ℝ) + 1) * π * (Real.cos (π * t) * π)) t := by
    have := ((hasDerivAt_id t).const_mul π).sin.const_mul ((2 * (N : ℝ) + 1) * π)
    simpa using this
  have hq := hc.div h2 (mul_ne_zero ha ht)
  have h := (hasDerivAt_saw_g N ht).sub hq
  refine h.congr_deriv ?_
  field_simp
  ring

theorem sawF_half (N : ℕ) (c : ℝ) : sawF N c (1 / 2) = -c / ((2 * N + 1) * π) := by
  have h0 : sawPartial N (1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [show 2 * π * (n : ℝ) * (1 / 2) = n * π by ring, Real.sin_nat_mul_pi, zero_div]
  have hc : Real.cos ((2 * N + 1) * π * (1 / 2)) = 0 := by
    rw [show (2 * (N : ℝ) + 1) * π * (1 / 2) = N * π + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_nat_mul_pi, neg_zero]
  have : Real.sin (π * (1 / 2)) = 1 := by
    rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
  rw [sawF, h0, hc, this]
  ring

theorem sawF_antitoneOn (N : ℕ) {c : ℝ} (hc : c ≤ -1) :
    AntitoneOn (sawF N c) (Set.Ioc 0 (1 / 2)) := by
  have hπ : 0 < π := Real.pi_pos
  have hs : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 2) → 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [ht.2])
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
  · exact fun t ht => (hasDerivAt_sawF N c (hs t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun t ht => (hasDerivAt_sawF N c
      (hs t ⟨ht.1, ht.2.le⟩).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    rw [(hasDerivAt_sawF N c (hs t ⟨ht.1, ht.2.le⟩).ne').deriv]
    have h1 : 0 ≤ Real.cos (π * t) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [ht.1]) (by nlinarith [ht.2])
    have h2 := Real.cos_le_one ((2 * N + 1) * π * t)
    have h3 := hs t ⟨ht.1, ht.2.le⟩
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    · positivity

theorem sawF_monotoneOn (N : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    MonotoneOn (sawF N c) (Set.Ioc 0 (1 / 2)) := by
  have hπ : 0 < π := Real.pi_pos
  have hs : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 2) → 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [ht.2])
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
  · exact fun t ht => (hasDerivAt_sawF N c (hs t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun t ht => (hasDerivAt_sawF N c
      (hs t ⟨ht.1, ht.2.le⟩).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    rw [(hasDerivAt_sawF N c (hs t ⟨ht.1, ht.2.le⟩).ne').deriv]
    have h1 : 0 ≤ Real.cos (π * t) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [ht.1]) (by nlinarith [ht.2])
    have h2 := Real.neg_one_le_cos ((2 * N + 1) * π * t)
    have h3 := hs t ⟨ht.1, ht.2.le⟩
    apply div_nonneg
    · exact mul_nonneg (by positivity) (by linarith)
    · positivity

/-- On `(0, 1/2]`, `|1/2 - u - S_N(u)| ≤ 2 / ((2N+1) π sin (π u))`. -/
theorem abs_saw_g_le (N : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |1 / 2 - u - sawPartial N u| ≤ 2 / ((2 * N + 1) * π * Real.sin (π * u)) := by
  have hπ : 0 < π := Real.pi_pos
  have ha : 0 < (2 * (N : ℝ) + 1) * π := by positivity
  have hs : 0 < Real.sin (π * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hmem : u ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hu0, hu1⟩
  have hmem' : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1 := sawF_antitoneOn N (c := -1) le_rfl hmem hmem' hu1
  have h2 := sawF_monotoneOn N (c := 1) le_rfl hmem hmem' hu1
  rw [sawF_half] at h1 h2
  unfold sawF at h1 h2
  have hpos : 0 < (2 * (N : ℝ) + 1) * π * Real.sin (π * u) := mul_pos ha hs
  have hcos1 := Real.cos_le_one ((2 * N + 1) * π * u)
  have hcos2 := Real.neg_one_le_cos ((2 * N + 1) * π * u)
  have e1 : (Real.cos ((2 * N + 1) * π * u) + 1) / ((2 * N + 1) * π * Real.sin (π * u)) ≤
      2 / ((2 * N + 1) * π * Real.sin (π * u)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have e2 : -(2 / ((2 * N + 1) * π * Real.sin (π * u))) ≤
      (Real.cos ((2 * N + 1) * π * u) + -1) / ((2 * N + 1) * π * Real.sin (π * u)) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have e3 : 0 < 1 / ((2 * (N : ℝ) + 1) * π) := by positivity
  rw [abs_le]
  constructor
  · have : -(-1 : ℝ) / ((2 * N + 1) * π) = 1 / ((2 * N + 1) * π) := by ring
    linarith
  · have : -(1 : ℝ) / ((2 * N + 1) * π) = -(1 / ((2 * N + 1) * π)) := by ring
    linarith

theorem abs_sawPartial_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) : |sawPartial N u| ≤ N * (2 * u) := by
  have hπ : 0 < π := Real.pi_pos
  calc |sawPartial N u| ≤ ∑ n ∈ Finset.Icc 1 N, |Real.sin (2 * π * n * u) / (π * n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, 2 * u := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
        have hpn : 0 < π * n := by positivity
        rw [abs_div, abs_of_pos hpn, div_le_iff₀ hpn]
        have := Real.abs_sin_le_abs (x := 2 * π * n * u)
        rw [abs_of_nonneg (show 0 ≤ 2 * π * n * u by positivity)] at this
        nlinarith
    _ = N * (2 * u) := by simp

/-- Bound of `g` on `(0, 1/2]` in the final shape `6 / (1 + N u)`. -/
theorem abs_saw_g_le_six (N : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |1 / 2 - u - sawPartial N u| ≤ 6 / (1 + N * u) := by
  have hπ : 0 < π := Real.pi_pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNu : 0 ≤ (N : ℝ) * u := by positivity
  by_cases h : (N : ℝ) * u < 1
  · have h1 := abs_sawPartial_le N hu0.le
    have h2 : |1 / 2 - u - sawPartial N u| ≤ |1 / 2 - u| + |sawPartial N u| := abs_sub _ _
    have h3 : |1 / 2 - u| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · replace h := not_lt.1 h
    refine (abs_saw_g_le N hu0 hu1).trans ?_
    have hs : 2 * u ≤ Real.sin (π * u) := by
      have := Real.mul_le_sin (x := π * u) (by positivity) (by nlinarith)
      have e : 2 / π * (π * u) = 2 * u := by field_simp
      linarith
    have ha : (0 : ℝ) < (2 * N + 1) * π := by positivity
    have h4 : (2 * (N : ℝ) + 1) * π * (2 * u) ≤ (2 * N + 1) * π * Real.sin (π * u) :=
      mul_le_mul_of_nonneg_left hs ha.le
    have h5 : 12 * ((N : ℝ) * u) ≤ (2 * (N : ℝ) + 1) * π * (2 * u) := by
      nlinarith [mul_nonneg hNu (sub_nonneg.2 Real.pi_gt_three.le)]
    have hpos : 0 < (2 * (N : ℝ) + 1) * π * Real.sin (π * u) :=
      mul_pos ha (lt_of_lt_of_le (by positivity) hs)
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith

theorem sawPartial_add_int (N : ℕ) (y : ℝ) (r : ℤ) : sawPartial N (y + r) = sawPartial N y := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show 2 * π * (n : ℝ) * (y + r) = 2 * π * n * y + ((n * r : ℤ) : ℝ) * (2 * π) by
    push_cast; ring, Real.sin_add_int_mul_two_pi]

theorem sawPartial_neg (N : ℕ) (y : ℝ) : sawPartial N (-y) = -sawPartial N y := by
  rw [sawPartial, sawPartial, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_neg, Real.sin_neg, neg_div]

theorem sawPartial_zero (N : ℕ) : sawPartial N 0 = 0 := by simp [sawPartial]

/-- **Truncated Fourier series of the sawtooth** (IK (4.18)):
`|1/2 - {x} - ∑_{n ≤ N} sin (2πnx) / (πn)| ≤ 6 / (1 + N ‖x‖)`, where `‖x‖ = |x - round x|`. -/
theorem abs_sawtooth_sub_sawPartial_le (N : ℕ) (x : ℝ) :
    |(1 / 2 - Int.fract x) - sawPartial N x| ≤ 6 / (1 + N * |x - round x|) := by
  have hyb : |x - round x| ≤ 1 / 2 := abs_sub_round x
  obtain ⟨hyl, hyu⟩ := abs_le.1 hyb
  have hS : sawPartial N x = sawPartial N (x - round x) := by
    have := sawPartial_add_int N (x - round x) (round x)
    rwa [sub_add_cancel] at this
  rw [hS]
  rcases le_or_gt 0 (x - round x) with h0 | h0
  · have hf : Int.fract x = x - round x :=
      Int.fract_eq_iff.2 ⟨h0, by linarith, round x, by ring⟩
    rw [hf, abs_of_nonneg h0]
    rcases h0.eq_or_lt with h | h
    · rw [← h, sawPartial_zero]
      norm_num
    · exact abs_saw_g_le_six N h hyu
  · have hf : Int.fract x = x - round x + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, round x - 1, by push_cast; ring⟩
    rw [hf, abs_of_neg h0]
    have : (1 / 2 - (x - round x + 1)) - sawPartial N (x - round x) =
        -(1 / 2 - -(x - round x) - sawPartial N (-(x - round x))) := by
      rw [sawPartial_neg]; ring
    rw [this, abs_neg]
    exact abs_saw_g_le_six N (neg_pos.2 h0) (by linarith)

/-- Complex form: `∑_{0<|n|≤N} e(nx)/(2πin) = ∑_{n ≤ N} sin(2πnx)/(πn)`. -/
theorem sum_exp_div_eq_sum_sin (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Complex.exp (2 * π * Complex.I * n * x) -
        Complex.exp (-(2 * π * Complex.I * n * x))) / (2 * π * Complex.I * n) =
      ((∑ n ∈ Finset.Icc 1 N, Real.sin (2 * π * n * x) / (π * n) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast (by omega : n ≠ 0)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  have h := Complex.two_sin (2 * π * n * x : ℂ)
  have e1 : (2 * π * Complex.I * n * x : ℂ) = (2 * π * n * x) * Complex.I := by ring
  rw [e1]
  rw [neg_mul] at h
  rw [div_eq_div_iff (by simp [hπ, hn0, Complex.I_ne_zero]) (mul_ne_zero hπ hn0)]
  linear_combination (-(π : ℂ) * Complex.I * n) * h +
    ((π : ℂ) * n * (Complex.exp (2 * π * n * x * Complex.I) -
      Complex.exp (-(2 * π * n * x * Complex.I)))) * Complex.I_sq

end Singmaster
