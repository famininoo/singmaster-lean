-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.LeftHalf
import Singmaster.MRSTT.Statements
import Singmaster.MRSTT.BinomReal
import Singmaster.MRSTT.FewIntegerValues

/-!
# The interior of Pascal's triangle: Proposition 1.10 and the deduction of Theorem 1.3

Section 1.2 and the end of Section 2 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's
conjecture in the interior of Pascal's triangle*.

* `no_three_close_solutions`: the Kane-type estimate (Corollary 2.3 and Proposition 1.10). If
  three left-half solutions of `C(n, m) = t` with columns `m₂ < m₁ < m` were close together, the
  convexity of `f_t` and the size of `f_t'` would force `n / m` to be small, hence `m` large, and
  then `f_t''` would be so small on `[m₂, m]` that Lemma 2.2 (`card_integer_values_le`) allows at
  most two integer points with integer values.
* `mrstt_of_distanceBound`: Theorem 1.3 follows from the distance estimate `DistanceBound`
  (Proposition 1.9) and `no_three_close_solutions`.
-/

namespace Singmaster

open Set

/-! ### Elementary facts about left-half solutions -/

/-- Entries of a row increase strictly up to the middle. -/
private theorem choose_lt_choose_of_le_half {n r s : ℕ} (hrs : r < s) (hs : 2 * s ≤ n) :
    n.choose r < n.choose s := by
  have h1 : n.choose r < n.choose (r + 1) := by
    by_contra hcon
    have h2 := Nat.choose_succ_right_eq n r
    have h3 : 0 < n.choose r := Nat.choose_pos (by omega)
    have h4 : n.choose r * (n - r) ≤ n.choose r * (r + 1) := by
      rw [← h2]
      exact Nat.mul_le_mul_right _ (not_lt.1 hcon)
    have := Nat.le_of_mul_le_mul_left h4 h3
    omega
  exact h1.trans_le (choose_le_choose_of_le_half hrs hs)

/-- Two left-half solutions with `m' < m`: the row of the one with the smaller column is larger. -/
private theorem row_lt_of_col_lt {n m n' m' : ℕ} (h : n.choose m = n'.choose m')
    (hm : 2 * m ≤ n) (hlt : m' < m) : n < n' := by
  by_contra hcon
  have h1 : n'.choose m' ≤ n.choose m' := Nat.choose_le_choose _ (not_lt.1 hcon)
  have h2 : n.choose m' < n.choose m := choose_lt_choose_of_le_half hlt hm
  omega

/-- `log t ≤ n log 2` and `m log 2 ≤ log t` for a left-half solution. -/
private theorem log_bounds {t n m : ℕ} (ht : 2 ≤ t) (h : n.choose m = t) (hm : 2 * m ≤ n) :
    Real.log t ≤ n * Real.log 2 ∧ m * Real.log 2 ≤ Real.log t := by
  have hlt : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  constructor
  · have h1 : (t : ℝ) ≤ 2 ^ n := by
      have := Nat.choose_le_two_pow n m
      rw [h] at this
      exact_mod_cast this
    calc Real.log t ≤ Real.log (2 ^ n) := Real.log_le_log hlt h1
      _ = n * Real.log 2 := by rw [Real.log_pow]
  · have h1 : (2 : ℝ) ^ m ≤ t := by
      have := two_pow_le_choose hm
      rw [h] at this
      exact_mod_cast this
    calc (m : ℝ) * Real.log 2 = Real.log (2 ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log t := Real.log_le_log (by positivity) h1

/-- A small column forces a small row: if `C(n, m) = C(n₂, k)` with `k < m ≤ n / 2` and
`n ≤ n₂ ≤ 2 n`, then `n ≤ (4 (k + 1)) ^ (k + 1)`. -/
private theorem row_le_of_small_col {n n₂ k m : ℕ} (hkm : k < m) (hm : 2 * m ≤ n)
    (h₂ : n₂ ≤ 2 * n) (h : n.choose m = n₂.choose k) : n ≤ (4 * (k + 1)) ^ (k + 1) := by
  have hn : 0 < n := by omega
  have h1 : n.choose (k + 1) ≤ n.choose m := choose_le_choose_of_le_half hkm hm
  have h2 : n₂.choose k ≤ n₂ ^ k := Nat.choose_le_pow n₂ k
  have h3 : (n + 1 - (k + 1)) ^ (k + 1) ≤ (k + 1).factorial * n.choose (k + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial n (k + 1)
  have h4 : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow (k + 1)
  have h5 : n ≤ 2 * (n + 1 - (k + 1)) := by omega
  have h6 : n ^ (k + 1) ≤ (2 * (n + 1 - (k + 1))) ^ (k + 1) := Nat.pow_le_pow_left h5 _
  have h7 : n.choose (k + 1) ≤ (2 * n) ^ k :=
    calc n.choose (k + 1) ≤ n₂.choose k := h1.trans h.le
      _ ≤ n₂ ^ k := h2
      _ ≤ (2 * n) ^ k := Nat.pow_le_pow_left h₂ _
  have h8 : n ^ (k + 1) ≤ 2 ^ (k + 1) * ((k + 1) ^ (k + 1) * (2 * n) ^ k) :=
    calc n ^ (k + 1) ≤ (2 * (n + 1 - (k + 1))) ^ (k + 1) := h6
      _ = 2 ^ (k + 1) * (n + 1 - (k + 1)) ^ (k + 1) := mul_pow _ _ _
      _ ≤ 2 ^ (k + 1) * ((k + 1).factorial * n.choose (k + 1)) := Nat.mul_le_mul_left _ h3
      _ ≤ 2 ^ (k + 1) * ((k + 1) ^ (k + 1) * (2 * n) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h7)
  have h9 : n * n ^ k ≤ (2 ^ (k + 1) * (k + 1) ^ (k + 1) * 2 ^ k) * n ^ k := by
    calc n * n ^ k = n ^ (k + 1) := (pow_succ' n k).symm
      _ ≤ _ := h8
      _ = _ := by rw [mul_pow]; ring
  have h10 := Nat.le_of_mul_le_mul_right h9 (Nat.pow_pos hn)
  calc n ≤ 2 ^ (k + 1) * (k + 1) ^ (k + 1) * 2 ^ k := h10
    _ ≤ 2 ^ (k + 1) * (k + 1) ^ (k + 1) * 2 ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = (4 * (k + 1)) ^ (k + 1) := by
        rw [mul_pow, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring

/-! ### `f_t(x) ≥ 2 x` on the interval between two solutions -/

private theorem digamma_strictMonoOn : StrictMonoOn digammaR (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx => ?_
  · exact fun x hx => (hasDerivAt_digammaR hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hasDerivAt_digammaR hx).deriv]
    exact trigammaR_pos hx

/-- The logarithm of `binomR y x`, as a function of `y`. -/
private noncomputable def logBin (x y : ℝ) : ℝ :=
  Real.log (Real.Gamma (y + 1)) - Real.log (Real.Gamma (x + 1)) -
    Real.log (Real.Gamma (y - x + 1))

private theorem log_binomR_eq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (binomR y x) = logBin x y := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < y + 1)
  have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1)
  have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < y - x + 1)
  rw [binomR, logBin, Real.log_div h1.ne' (mul_pos h2 h3).ne', Real.log_mul h2.ne' h3.ne']
  ring

private theorem hasDerivAt_logBin {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    HasDerivAt (logBin x) (digammaR (y + 1) - digammaR (y - x + 1)) y := by
  have h1 : HasDerivAt (fun z : ℝ => Real.log (Real.Gamma (z + 1))) (digammaR (y + 1)) y := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < y + 1)).comp y
      ((hasDerivAt_id y).add_const 1)
    exact this.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun z : ℝ => Real.log (Real.Gamma (z - x + 1)))
      (digammaR (y - x + 1)) y := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < y - x + 1)).comp y
      (((hasDerivAt_id y).sub_const x).add_const 1)
    exact this.congr_deriv (mul_one _)
  have := (h1.sub (hasDerivAt_const y (Real.log (Real.Gamma (x + 1))))).sub h2
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun z => rfl

private theorem logBin_strictMonoOn {x : ℝ} (hx : 0 < x) : StrictMonoOn (logBin x) (Ici x) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici x) ?_ fun y hy => ?_
  · exact fun y hy => (hasDerivAt_logBin hx hy).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hy
    have hy' : x < y := hy
    rw [(hasDerivAt_logBin hx hy'.le).deriv, sub_pos]
    exact digamma_strictMonoOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
      (by linarith)

/-- Convexity of `log Γ`: moving the two arguments `m, n - m` of a binomial coefficient apart
(keeping their sum) increases `log Γ(m+1) + log Γ(n-m+1)`. -/
private theorem logGamma_pair_le {x m n : ℝ} (hx : 0 < x) (hxm : x ≤ m) (hn : 2 * m ≤ n) :
    Real.log (Real.Gamma (m + 1)) + Real.log (Real.Gamma (n - m + 1)) ≤
      Real.log (Real.Gamma (x + 1)) + Real.log (Real.Gamma (n - x + 1)) := by
  rcases hxm.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd : 0 < n - 2 * x := by linarith
  set l := (n - x - m) / (n - 2 * x) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith
  have hlm : l * (n - 2 * x) = n - x - m := div_mul_cancel₀ _ hd.ne'
  have hconv := Real.convexOn_log_Gamma
  have hxa : x + 1 ∈ Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hxb : n - x + 1 ∈ Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have h1 := hconv.2 hxa hxb hl0 (sub_nonneg.2 hl1) (by ring)
  have h2 := hconv.2 hxa hxb (sub_nonneg.2 hl1) hl0 (by ring)
  simp only [smul_eq_mul, Function.comp_apply] at h1 h2
  have e1 : l * (x + 1) + (1 - l) * (n - x + 1) = m + 1 := by linarith
  have e2 : (1 - l) * (x + 1) + l * (n - x + 1) = n - m + 1 := by linarith
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- If `binomR n m = t` with `x ≤ m` and `2 m ≤ n`, then `n ≤ f_t(x)`. -/
private theorem le_fT_of_binomR {t x m n : ℝ} (ht : 1 < t) (hx : 0 < x) (hxm : x ≤ m)
    (hn : 2 * m ≤ n) (hb : binomR n m = t) : n ≤ fT t x := by
  by_contra hcon
  have hlt : fT t x < n := not_le.1 hcon
  have hxN := lt_fT ht hx
  have hm : 0 < m := lt_of_lt_of_le hx hxm
  have hxn : x ≤ n := by linarith
  have hmn : m ≤ n := by linarith
  have h1 : logBin x (fT t x) < logBin x n :=
    logBin_strictMonoOn hx (Set.mem_Ici.2 hxN.le) (Set.mem_Ici.2 hxn) hlt
  have h2 : logBin x (fT t x) = Real.log t := by
    rw [← log_binomR_eq hx hxN.le, binomR_fT ht hx]
  have h3 : logBin m n = Real.log t := by
    rw [← log_binomR_eq hm hmn, hb]
  have h4 := logGamma_pair_le hx hxm hn
  have h5 : logBin x n ≤ logBin m n := by
    unfold logBin
    linarith
  linarith

/-! ### Estimates for `f_t` on an interval `[m₂, m]` -/

/-- **Estimates on `[m₂, m]`** (MRSTT Proposition 2.1 and convexity). If `2 m ≤ f_t(m)` and `m₂`
is large, then on `[m₂, m]` one has `2 x ≤ f_t(x)` and `f_t''(x) ≍ f_t(x) (log t / x²)²`; moreover
`f_t` is convex there, `f_t(m₂) ≥ f_t(m) - f_t'(m) (m - m₂)`, and `-f_t'(m)` is bounded below. -/
private theorem interval_estimates : ∃ m₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ t m₂ m : ℝ, m₀ ≤ t → m₀ ≤ m₂ → m₂ < m → 2 * m ≤ fT t m →
    (∀ x ∈ Icc m₂ m, 2 * x ≤ fT t x ∧
      c * fT t x * (Real.log t / x ^ 2) ^ 2 ≤ iteratedDeriv 2 (fT t) x ∧
      iteratedDeriv 2 (fT t) x ≤ C * fT t x * (Real.log t / x ^ 2) ^ 2) ∧
    (∀ x ∈ Icc m₂ m, fT t x ≤ max (fT t m₂) (fT t m)) ∧
    fT t m + -deriv (fT t) m * (m - m₂) ≤ fT t m₂ ∧
    c * (fT t m - 2 * m) * Real.log t / m ^ 2 ≤ -deriv (fT t) m := by
  obtain ⟨m₀, hm₀, c, hc, C, hC, hest⟩ := fT_estimates
  refine ⟨max m₀ 2, lt_max_of_lt_left hm₀, c, hc, C, hC, fun t m₂ m ht hm₂ hlt hn => ?_⟩
  have ht0 : m₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 < t := by have := (le_max_right m₀ 2).trans ht; linarith
  have hm₂0 : m₀ ≤ m₂ := (le_max_left _ _).trans hm₂
  have hm₂p : 0 < m₂ := lt_of_lt_of_le hm₀ hm₂0
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hfx : ∀ x ∈ Icc m₂ m, 2 * x ≤ fT t x := fun x hx => by
    have hxp : 0 < x := lt_of_lt_of_le hm₂p hx.1
    have := le_fT_of_binomR ht1 hxp hx.2 hn (binomR_fT ht1 (by linarith [hx.2, hx.1]))
    linarith [hx.2]
  have hbd : ∀ x ∈ Icc m₂ m, 2 * x ≤ fT t x ∧
      c * fT t x * (Real.log t / x ^ 2) ^ 2 ≤ iteratedDeriv 2 (fT t) x ∧
      iteratedDeriv 2 (fT t) x ≤ C * fT t x * (Real.log t / x ^ 2) ^ 2 := fun x hx => by
    have h := hest t x (hm₂0.trans hx.1) ht0 (hfx x hx)
    exact ⟨hfx x hx, h.2.2.1, h.2.2.2⟩
  have hsub : Icc m₂ m ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hm₂p hx.1
  have hconv : ConvexOn ℝ (Icc m₂ m) (fT t) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      ((contDiffOn_fT ht1).continuousOn.mono hsub) ?_ ?_ ?_
    · rw [interior_Icc]
      exact ((contDiffOn_fT ht1).differentiableOn (by norm_num)).mono
        (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc]
      have h1 : ContDiffOn ℝ 1 (deriv (fT t)) (Ioi 0) :=
        (contDiffOn_fT_infty ht1).deriv_of_isOpen isOpen_Ioi (by norm_num)
      exact (h1.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans hsub)
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      rw [← iteratedDeriv_eq_iterate]
      have h1 := (hbd x hx').2.1
      have hxp : 0 < x := hsub hx'
      have h2 : 0 < fT t x := by linarith [(hbd x hx').1]
      have : 0 ≤ c * fT t x * (Real.log t / x ^ 2) ^ 2 := by positivity
      linarith
  have hmI : m ∈ Icc m₂ m := ⟨hlt.le, le_rfl⟩
  have hm₂I : m₂ ∈ Icc m₂ m := ⟨le_rfl, hlt.le⟩
  have hdiff : DifferentiableAt ℝ (fT t) m :=
    ((contDiffOn_fT ht1).differentiableOn (by norm_num) m (hsub hmI)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hmI))
  have hsl := hconv.slope_le_deriv hm₂I hmI hlt hdiff
  rw [slope_def_field] at hsl
  have hmm : 0 < m - m₂ := sub_pos.2 hlt
  rw [div_le_iff₀ hmm] at hsl
  refine ⟨hbd, fun x hx => hconv.le_max_of_mem_Icc hm₂I hmI hx, by nlinarith, ?_⟩
  exact (hest t m (hm₂0.trans hlt.le) ht0 hn).2.1.1

/-! ### `exp ((log log t)^(1-ε'))` is a small power of `log t` -/

private theorem exp_loglog_le {ε' : ℝ} (h0 : 0 < ε') :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
      Real.exp (Real.log L ^ (1 - ε')) ≤ L ^ ((1 : ℝ) / 8) := by
  refine ⟨Real.exp ((8 : ℝ) ^ (1 / ε')), Real.one_le_exp (by positivity), fun L hL => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hℓ : (8 : ℝ) ^ (1 / ε') ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have h8 : (1 : ℝ) ≤ 8 ^ (1 / ε') := Real.one_le_rpow (by norm_num) (by positivity)
  have hℓ0 : 0 < Real.log L := by linarith
  have h1 : (8 : ℝ) ≤ Real.log L ^ ε' := by
    calc (8 : ℝ) = ((8 : ℝ) ^ (1 / ε')) ^ ε' := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ h0.ne', Real.rpow_one]
      _ ≤ Real.log L ^ ε' := Real.rpow_le_rpow (by positivity) hℓ h0.le
  have h2 : Real.log L ^ (1 - ε') ≤ Real.log L / 8 := by
    rw [Real.rpow_sub hℓ0, Real.rpow_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.rpow_def_of_pos hL0]
  exact Real.exp_le_exp.2 (by linarith)

/-! ### The Kane-type estimate -/

/-- Size of `n` from the lower bound for `-f_t'(m)` (the first step of Proposition 1.10). -/
private theorem kane_size {c D m n L l2 d : ℝ} (hc : 0 < c) (hl2 : 0 < l2) (hD1 : 1 ≤ D)
    (hm : 0 < m) (h2mn : 2 * m ≤ n) (hmL : m * l2 ≤ L)
    (hDm : c * (n - 2 * m) * L / m ^ 2 ≤ d) (hdD : d ≤ D) :
    n ≤ (1 / (c * l2) + 2) * D * m := by
  have hkey : c * (n - 2 * m) * L ≤ D * m ^ 2 :=
    (div_le_iff₀ (by positivity)).1 (hDm.trans hdD)
  have hkey2 : c * l2 * (n - 2 * m) ≤ D * m := by
    have h1 : c * (n - 2 * m) * (m * l2) ≤ c * (n - 2 * m) * L :=
      mul_le_mul_of_nonneg_left hmL (mul_nonneg hc.le (by linarith only [h2mn]))
    have h2 : c * l2 * (n - 2 * m) * m ≤ D * m * m := by
      nlinarith only [h1, hkey]
    exact le_of_mul_le_mul_right h2 hm
  have hq : 0 < c * l2 := by positivity
  have h1 : (n - 2 * m : ℝ) ≤ D * m / (c * l2) := by
    rw [le_div_iff₀ hq]; linarith only [hkey2]
  have h2 : (1 / (c * l2) + 2) * D * m = D * m / (c * l2) + 2 * (D * m) := by
    field_simp
  have h3 : 2 * m ≤ 2 * (D * m) := by nlinarith only [hD1, hm]
  linarith only [h1, h2, h3]

/-- Once `L ≤ K D m`, the column `m` is large: `2 u < m` and `16 C K³ D⁶ < m`, where
`u⁸ = L`, `D ≤ u` and `u` exceeds `A = 16 C K⁴ + 2 K + 1`. -/
private theorem kane_large {C K A D u L m : ℝ} (hK2 : 2 < K) (hA1 : 2 * K + 1 ≤ A)
    (hAu : A < u) (hu8 : u ^ 8 = L) (hDu : D ≤ u) (hD1 : 1 ≤ D) (hLK : L ≤ K * D * m)
    (hCA : 16 * C * K ^ 4 ≤ A) (hC : 0 < C) (hm : 0 < m) :
    2 * u < m ∧ 16 * C * K ^ 3 * D ^ 6 < m := by
  have hu1 : 1 ≤ u := by linarith only [hK2, hA1, hAu]
  have hu0 : 0 ≤ u := by linarith only [hu1]
  have hu7 : u ^ 7 ≤ K * m := by
    have h1 : u * u ^ 7 ≤ u * (K * m) := by
      have : u ^ 8 = u * u ^ 7 := by ring
      rw [← this, hu8]
      calc L ≤ K * D * m := hLK
        _ ≤ K * u * m := by
          have : 0 ≤ K * m := by have : 0 < K := by linarith only [hK2]
                                 positivity
          nlinarith only [this, hDu]
        _ = u * (K * m) := by ring
    exact le_of_mul_le_mul_left h1 (by linarith only [hu1])
  refine ⟨?_, ?_⟩
  · have hu6 : u ≤ u ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h1 : u * u ≤ u ^ 7 := by
      calc u * u ≤ u * u ^ 6 := mul_le_mul_of_nonneg_left hu6 hu0
        _ = u ^ 7 := by ring
    have h2 : u * (2 * K + 1) ≤ u * A := mul_le_mul_of_nonneg_left hA1 hu0
    have h3 : u * A < u * u := mul_lt_mul_of_pos_left hAu (by linarith only [hu1])
    have h4 : K * (2 * u) < K * m := by nlinarith only [h1, h2, h3, hu7, hu0, hK2]
    exact lt_of_mul_lt_mul_left h4 (by linarith only [hK2])
  · have h1 : D ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by linarith only [hD1]) hDu 6
    have hCK : 16 * C * K ^ 4 < u := by linarith only [hCA, hAu]
    have h2 : K * (16 * C * K ^ 3 * D ^ 6) ≤ 16 * C * K ^ 4 * u ^ 6 := by
      have : K * (16 * C * K ^ 3 * D ^ 6) = 16 * C * K ^ 4 * D ^ 6 := by ring
      rw [this]
      have : 0 < K := by linarith only [hK2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 16 * C * K ^ 4 * u ^ 6 < u * u ^ 6 :=
      mul_lt_mul_of_pos_right hCK (by positivity)
    have h4 : K * (16 * C * K ^ 3 * D ^ 6) < K * m := by
      calc _ ≤ _ := h2
        _ < _ := h3
        _ = u ^ 7 := by ring
        _ ≤ _ := hu7
    exact lt_of_mul_lt_mul_left h4 (by linarith only [hK2])

open scoped Classical in
/-- Three integers `x < y < z` in `[a, b]` with integer values of `f` give more than two
elements of the set counted in `card_integer_values_le`. -/
private theorem two_lt_card_of_three {f : ℝ → ℝ} {a b : ℝ} {x y z : ℕ} (hxy : x < y)
    (hyz : y < z) (ha : a ≤ x) (hb : (z : ℝ) ≤ b) (hx : ∃ w : ℤ, f x = w)
    (hy : ∃ w : ℤ, f y = w) (hz : ∃ w : ℤ, f z = w) :
    2 < ((Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ w : ℤ, f m = w).card := by
  have hmem : ∀ k : ℕ, x ≤ k → k ≤ z → (∃ w : ℤ, f k = w) →
      (k : ℤ) ∈ (Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ w : ℤ, f m = w := by
    intro k hk1 hk2 hw
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
    · push_cast
      exact ha.trans (by exact_mod_cast hk1)
    · push_cast
      exact (by exact_mod_cast hk2 : (k : ℝ) ≤ z).trans hb
    · simpa using hw
  rw [Finset.two_lt_card_iff]
  exact ⟨x, y, z, hmem x le_rfl (by omega) hx, hmem y (by omega) (by omega) hy,
    hmem z (by omega) le_rfl hz, by omega, by omega, by omega⟩

set_option maxHeartbeats 600000 in
/-- **Kane-type estimate** (MRSTT Corollary 2.3 and Proposition 1.10): for large `t` there are no
three left-half solutions of `C(n, m) = t` with columns `m₂ < m₁ < m` such that
`m - m₂` and `n₂ - n` are at most `exp((log log t)^{1-ε'})`. -/
theorem no_three_close_solutions : ∀ ε' : ℝ, 0 < ε' → ε' < 1 → ∃ t₀ : ℝ,
    ∀ t n m n₁ m₁ n₂ m₂ : ℕ, t₀ ≤ t →
    n.choose m = t → n₁.choose m₁ = t → n₂.choose m₂ = t →
    2 * m ≤ n → 2 * m₁ ≤ n₁ → 2 * m₂ ≤ n₂ → m₂ < m₁ → m₁ < m →
    (m : ℝ) - m₂ ≤ Real.exp (Real.log (Real.log t) ^ (1 - ε')) →
    (n₂ : ℝ) - n ≤ Real.exp (Real.log (Real.log t) ^ (1 - ε')) → False := by
  intro ε' h0 _
  obtain ⟨m₀, hm₀, c, hc, C, hC, hint⟩ := interval_estimates
  obtain ⟨L₁, hL₁, hLE⟩ := exp_loglog_le h0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set K : ℝ := 1 / (c * Real.log 2) + 2 with hK
  have hK2 : 2 < K := by have : 0 < 1 / (c * Real.log 2) := by positivity
                         linarith
  set A : ℝ := 16 * C * K ^ 4 + 2 * K + 1 with hA
  have hA1 : 2 * K + 1 ≤ A := by have : 0 ≤ 16 * C * K ^ 4 := by positivity
                                 linarith
  set M₀ : ℕ := ⌈m₀⌉₊ with hM₀
  set Lmax : ℝ := max (max L₁ 2) (max (((4 * M₀) ^ M₀ : ℕ) + 1) (A ^ 8 + 1)) with hLmax
  refine ⟨max (Real.exp Lmax) m₀, ?_⟩
  intro t n m n₁ m₁ n₂ m₂ ht h h₁ h₂ hmn hmn₁ hmn₂ h21 h1m hmD hnD
  have htp : (0 : ℝ) < t :=
    lt_of_lt_of_le (Real.exp_pos _) ((le_max_left _ _).trans ht)
  have hLm : Lmax ≤ Real.log t := (Real.le_log_iff_exp_le htp).2 ((le_max_left _ _).trans ht)
  have hm₀t : m₀ ≤ (t : ℝ) := (le_max_right _ _).trans ht
  set L : ℝ := Real.log t with hL
  have hL2 : 2 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLm)
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  have hLM : (((4 * M₀) ^ M₀ : ℕ) : ℝ) + 1 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  have hLA : A ^ 8 + 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLm)
  have ht2' : (2 : ℝ) ≤ t := by
    have h2L : (2 : ℝ) ≤ Lmax := (le_max_right _ _).trans (le_max_left _ _)
    have : Real.exp 2 ≤ t := (Real.exp_le_exp.2 h2L).trans ((le_max_left _ _).trans ht)
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have ht2 : 2 ≤ t := by exact_mod_cast ht2'
  have hL0 : 0 < L := by linarith
  -- the small power `u = L ^ (1/8)`
  set u : ℝ := L ^ ((1 : ℝ) / 8) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hu8 : u ^ 8 = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hAu : A < u := by
    by_contra hcon
    have := pow_le_pow_left₀ hu0 (not_lt.1 hcon) 8
    linarith
  set D : ℝ := Real.exp (Real.log L ^ (1 - ε')) with hD
  have hD1 : 1 ≤ D :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hDu : D ≤ u := hLE L hLL₁
  have hu1 : 1 ≤ u := by linarith
  have huL : u ≤ L := by
    rw [hu]
    calc L ^ ((1 : ℝ) / 8) ≤ L ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = L := Real.rpow_one L
  -- positivity of the columns and the shape of the solutions
  obtain ⟨hm₂0, -⟩ := pos_lt_of_choose_eq ht2 h₂
  obtain ⟨hm₁0, -⟩ := pos_lt_of_choose_eq ht2 h₁
  have hm0 : 0 < m := by omega
  obtain ⟨hnL, hmL⟩ := log_bounds ht2 h hmn
  obtain ⟨hn₂L, -⟩ := log_bounds ht2 h₂ hmn₂
  have hnn₂ : n < n₂ := row_lt_of_col_lt (h.trans h₂.symm) hmn (by omega)
  have hLn : L ≤ n :=
    calc L ≤ n * Real.log 2 := hnL
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left hlog2'.le (Nat.cast_nonneg _)
      _ = n := mul_one _
  have hDn : D ≤ n := by linarith only [hDu, huL, hLn]
  have hn₂n : (n₂ : ℝ) ≤ 2 * n := by linarith only [hnD, hDn]
  have hn₂n' : n₂ ≤ 2 * n := by exact_mod_cast hn₂n
  -- the second column is large
  have hm₂M : M₀ ≤ m₂ := by
    by_contra hcon
    have h1 := row_le_of_small_col (by omega : m₂ < m) hmn hn₂n' (h.trans h₂.symm)
    have h2 : (4 * (m₂ + 1)) ^ (m₂ + 1) ≤ (4 * M₀) ^ M₀ :=
      calc (4 * (m₂ + 1)) ^ (m₂ + 1) ≤ (4 * M₀) ^ (m₂ + 1) :=
            Nat.pow_le_pow_left (by omega) _
        _ ≤ (4 * M₀) ^ M₀ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (n : ℝ) ≤ (((4 * M₀) ^ M₀ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    linarith
  have hm₂m₀ : m₀ ≤ (m₂ : ℝ) := (Nat.le_ceil m₀).trans (by exact_mod_cast hm₂M)
  -- the solutions lie on the curve `f_t`
  have hnf : (n : ℝ) = fT t m := natCast_eq_fT ht2 hm0 h
  have hn₂f : (n₂ : ℝ) = fT t m₂ := natCast_eq_fT ht2 hm₂0 h₂
  have hn₁f : (n₁ : ℝ) = fT t m₁ := natCast_eq_fT ht2 hm₁0 h₁
  have hm₂m : (m₂ : ℝ) < m := by exact_mod_cast (by omega : m₂ < m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2mn : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2mf : 2 * (m : ℝ) ≤ fT t m := by rw [← hnf]; exact h2mn
  obtain ⟨hA', hmax, hB, hDm⟩ := hint t m₂ m hm₀t hm₂m₀ hm₂m h2mf
  rw [← hnf, ← hn₂f] at hB
  rw [← hnf] at hDm
  have hm1r : (1 : ℝ) ≤ m - m₂ := by
    have : m₂ + 1 ≤ m := by omega
    have : ((m₂ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    push_cast at this
    linarith only [this]
  have hd0 : 0 ≤ -deriv (fT (t : ℝ)) (m : ℝ) :=
    le_trans (div_nonneg (mul_nonneg (mul_nonneg hc.le (by linarith only [h2mn])) hL0.le)
      (sq_nonneg _)) hDm
  have hdD : -deriv (fT (t : ℝ)) (m : ℝ) ≤ D := by
    have h1 : -deriv (fT (t : ℝ)) (m : ℝ) ≤ -deriv (fT (t : ℝ)) (m : ℝ) * (m - m₂) :=
      le_mul_of_one_le_right hd0 hm1r
    linarith only [h1, hB, hnD]
  have hkey : c * (n - 2 * m) * L ≤ D * m ^ 2 :=
    (div_le_iff₀ (by positivity)).1 (hDm.trans hdD)
  have hnK : (n : ℝ) ≤ K * D * m :=
    kane_size hc hlog2 hD1 hmpos h2mn hmL hDm hdD
  have hLK : L ≤ K * D * m := hLn.trans hnK
  obtain ⟨hm2u, hbig⟩ := kane_large hK2 hA1 hAu hu8 hDu hD1 hLK
    (by rw [hA]; linarith only [hK2]) hC hmpos
  -- `f_t''` is tiny on `[m₂, m]`
  have hsubU : Icc (m₂ : ℝ) m ⊆ Ioi 0 := fun x hx =>
    lt_of_lt_of_le (Nat.cast_pos.2 hm₂0) hx.1
  have hn₂n' : (n : ℝ) ≤ n₂ := by exact_mod_cast hnn₂.le
  have hsmall : ∀ x ∈ Icc (m₂ : ℝ) m,
      |iteratedDeriv 2 (fT (t : ℝ)) x| / ((2 : ℕ).factorial : ℝ) *
        ((m : ℝ) - m₂) ^ (2 * (2 + 1) / 2) < 1 := by
    intro x hx
    obtain ⟨hx2, hlow, hup⟩ := hA' x hx
    have hxpos : (0 : ℝ) < x := hsubU hx
    have hfpos : 0 < fT (t : ℝ) x := by linarith only [hx2, hxpos]
    have hd2 : 0 ≤ iteratedDeriv 2 (fT (t : ℝ)) x := le_trans (by positivity) hlow
    rw [abs_of_nonneg hd2]
    have hfle : fT (t : ℝ) x ≤ 2 * K * D * m := by
      have := hmax x hx
      rw [← hn₂f, ← hnf, max_eq_left hn₂n'] at this
      have h1 : (n : ℝ) ≤ K * D * m := hnK
      linarith only [this, hn₂n, h1]
    have hxm : (m : ℝ) / 2 ≤ x := by linarith only [hx.1, hmD, hDu, hm2u]
    have hr : L / x ^ 2 ≤ 4 * K * D / m := by
      rw [div_le_div_iff₀ (by positivity) hmpos]
      have h1 : (m : ℝ) ^ 2 / 4 ≤ x ^ 2 := by nlinarith only [hxm, hmpos]
      have h2 : L * m ≤ K * D * m * m := mul_le_mul_of_nonneg_right hLK hmpos.le
      have h3 : 0 < K * D := by positivity
      nlinarith only [h1, h2, h3]
    have hr0 : 0 ≤ L / x ^ 2 := by positivity
    have h1 : iteratedDeriv 2 (fT (t : ℝ)) x ≤ C * (2 * K * D * m) * (4 * K * D / m) ^ 2 :=
      hup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfle hC.le)
        (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg _) (by positivity))
    have h2 : C * (2 * K * D * m) * (4 * K * D / m) ^ 2 = 32 * C * K ^ 3 * D ^ 3 / m := by
      field_simp
      ring
    have hp : ((m : ℝ) - m₂) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by linarith only [hm₂m]) hmD 3
    have e1 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have e2 : 2 * (2 + 1) / 2 = 3 := by norm_num
    rw [e1, e2]
    calc iteratedDeriv 2 (fT (t : ℝ)) x / 2 * ((m : ℝ) - m₂) ^ 3
        ≤ (32 * C * K ^ 3 * D ^ 3 / m) / 2 * D ^ 3 := by
          gcongr
          exact h1.trans h2.le
      _ = 16 * C * K ^ 3 * D ^ 6 / m := by ring
      _ < 1 := (div_lt_one hmpos).2 hbig
  have hpos : ∀ y ∈ Icc (m₂ : ℝ) m, 0 < |iteratedDeriv 2 (fT (t : ℝ)) y| := by
    intro y hy
    obtain ⟨hy2, hlow, -⟩ := hA' y hy
    have hypos : (0 : ℝ) < y := hsubU hy
    have hfpos : 0 < fT (t : ℝ) y := by linarith only [hy2, hypos]
    exact abs_pos.2 (lt_of_lt_of_le (by positivity) hlow).ne'
  have hcard := card_integer_values_le (k := 2) isOpen_Ioi hsubU
    (contDiffOn_fT (by linarith only [ht2'] : (1 : ℝ) < t)) hpos hsmall
  refine absurd hcard (not_le.2 (two_lt_card_of_three h21 h1m ?_ le_rfl ?_ ?_ ?_))
  · exact le_rfl
  · exact ⟨n₂, by rw [Int.cast_natCast, ← hn₂f]⟩
  · exact ⟨n₁, by rw [Int.cast_natCast, ← hn₁f]⟩
  · exact ⟨n, by rw [Int.cast_natCast, ← hnf]⟩

/-! ### Theorem 1.3 from the distance estimate -/

/-- `(2 ℓ) ^ r ≤ ℓ ^ s` for `0 < r < s`, `r ≤ 1` and `ℓ ≥ 2 ^ (1 / (s - r))`. -/
private theorem two_mul_rpow_le {r s ℓ : ℝ} (hr1 : r ≤ 1) (hrs : r < s)
    (hℓ : (2 : ℝ) ^ (1 / (s - r)) ≤ ℓ) : (2 * ℓ) ^ r ≤ ℓ ^ s := by
  have h2 : (1 : ℝ) ≤ 2 ^ (1 / (s - r)) := Real.one_le_rpow (by norm_num) (by
    have : 0 < s - r := by linarith
    positivity)
  have hℓ0 : 0 < ℓ := by linarith
  have h3 : (2 : ℝ) ≤ ℓ ^ (s - r) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (s - r))) ^ (s - r) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ (by linarith),
            Real.rpow_one]
      _ ≤ ℓ ^ (s - r) := Real.rpow_le_rpow (by positivity) hℓ (by linarith)
  have h4 : (2 : ℝ) ^ r ≤ 2 := by
    calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
      _ = 2 := Real.rpow_one 2
  have h5 : ℓ ^ s = ℓ ^ r * ℓ ^ (s - r) := by
    rw [← Real.rpow_add hℓ0]; congr 1; ring
  rw [Real.mul_rpow (by norm_num) hℓ0.le, h5]
  have hpos : 0 ≤ ℓ ^ r := by positivity
  nlinarith [mul_le_mul h4 h3 (by norm_num) (by norm_num), hpos]

/-- **MRSTT Theorem 1.3** from the distance estimate. -/
theorem mrstt_of_distanceBound (hD : DistanceBound) : MRSTT := by
  intro ε h0 h1
  obtain ⟨N₀, hN₀⟩ := hD (ε / 2) (by positivity) (by linarith)
  have hab : (2 : ℝ) / 3 + ε / 2 < 2 / 3 + ε := by linarith
  have ha0 : (0 : ℝ) < 2 / 3 + ε := by linarith
  set r : ℝ := (2 / 3 + ε / 2) / (2 / 3 + ε) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one ha0]; exact hab
  have hrab : (2 : ℝ) / 3 + ε / 2 = (2 / 3 + ε) * r := by rw [hr]; field_simp
  set ε' : ℝ := (1 - r) / 2 with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have hε'1 : ε' < 1 := by rw [hε']; linarith
  obtain ⟨t₀, ht₀⟩ := no_three_close_solutions ε' hε'0 hε'1
  set ℓ₀ : ℝ := (2 : ℝ) ^ (1 / (1 - ε' - r)) with hℓ₀
  have hℓ₀1 : 1 ≤ ℓ₀ := Real.one_le_rpow (by norm_num) (by
    have : 0 < 1 - ε' - r := by rw [hε']; linarith
    positivity)
  set Lmin : ℝ := max (max N₀ 3) (Real.exp ℓ₀) with hLmin
  set T : ℝ := max t₀ (Real.exp Lmin) with hT
  refine ⟨⌈T⌉₊, fun t ht => ?_⟩
  have htT : T ≤ t := (Nat.le_ceil T).trans (by exact_mod_cast ht)
  have htp : (0 : ℝ) < t := lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans htT)
  have hLm : Lmin ≤ Real.log t := (Real.le_log_iff_exp_le htp).2 ((le_max_right _ _).trans htT)
  have ht₀t : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans htT
  set L : ℝ := Real.log t with hL
  have hLN : N₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  have hL3 : 3 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLm)
  have hLℓ : Real.exp ℓ₀ ≤ L := (le_max_right _ _).trans hLm
  have hℓL : ℓ₀ ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).2 hLℓ
  have ht2 : 2 ≤ t := by
    have h3 : Real.exp 3 ≤ t := (Real.le_log_iff_exp_le htp).1 hL3
    have h4 : (2 : ℝ) ≤ t := by linarith [Real.add_one_le_exp (3 : ℝ)]
    exact_mod_cast h4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2'' : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrε : r < 1 - ε' := by rw [hε']; linarith
  have key : ∀ p₂ ∈ {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1},
      ∀ p₁ ∈ {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1},
      ∀ p ∈ {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1},
      p₂.2 < p₁.2 → p₁.2 < p.2 → False := by
    rintro ⟨n₂, m₂⟩ ⟨h2c, h2e, h2h⟩ ⟨n₁, m₁⟩ ⟨h1c, -, h1h⟩ ⟨n, m⟩ ⟨hc, -, hh⟩ h21 h1m
    dsimp only at h2c h2e h2h h1c h1h hc hh h21 h1m
    obtain ⟨hm₂0, -⟩ := pos_lt_of_choose_eq ht2 h2c
    obtain ⟨hn₂L, hmL⟩ := log_bounds ht2 h2c h2h
    have hn₂L' : L ≤ n₂ :=
      calc L ≤ n₂ * Real.log 2 := hn₂L
        _ ≤ n₂ * 1 := mul_le_mul_of_nonneg_left hlog2'.le (Nat.cast_nonneg _)
        _ = n₂ := mul_one _
    have hn₂pos : (0 : ℝ) < n₂ := by linarith only [hL3, hn₂L']
    have hd := hN₀ n m n₂ m₂ hm₂0 (by omega) hh h2h (hc.trans h2c.symm)
      (by linarith only [hLN, hn₂L'])
    have hx1 : 1 ≤ Real.log n₂ := by
      refine (Real.le_log_iff_exp_le hn₂pos).2 ?_
      have := Real.exp_one_lt_d9
      linarith only [this, hL3, hn₂L']
    have hx0 : 0 ≤ Real.log n₂ := by linarith only [hx1]
    have hm₂pos : (0 : ℝ) < m₂ := Nat.cast_pos.2 hm₂0
    have hEm : Real.exp (Real.log n₂ ^ ((2 : ℝ) / 3 + ε / 2)) ≤ m₂ :=
      (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hx1 hab.le)).trans h2e
    have hxa : Real.log n₂ ^ ((2 : ℝ) / 3 + ε) ≤ 2 * Real.log L := by
      have h3 : Real.log n₂ ^ ((2 : ℝ) / 3 + ε) ≤ Real.log m₂ :=
        (Real.le_log_iff_exp_le hm₂pos).2 h2e
      have h4 : (m₂ : ℝ) ≤ 2 * L := by nlinarith only [hmL, hlog2'', hm₂pos]
      have h5 : Real.log m₂ ≤ Real.log (2 * L) := Real.log_le_log hm₂pos h4
      rw [Real.log_mul (by norm_num) (by linarith only [hL3])] at h5
      have h6 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith only [hL3])
      linarith only [h3, h5, h6]
    have hED : Real.exp (Real.log n₂ ^ ((2 : ℝ) / 3 + ε / 2)) ≤
        Real.exp (Real.log L ^ (1 - ε')) := by
      refine Real.exp_le_exp.2 ?_
      calc Real.log n₂ ^ ((2 : ℝ) / 3 + ε / 2)
          = (Real.log n₂ ^ ((2 : ℝ) / 3 + ε)) ^ r := by
            rw [hrab, Real.rpow_mul hx0]
        _ ≤ (2 * Real.log L) ^ r := Real.rpow_le_rpow (by positivity) hxa hr0.le
        _ ≤ Real.log L ^ (1 - ε') := two_mul_rpow_le hr1.le hrε hℓL
    exact ht₀ t n m n₁ m₁ n₂ m₂ ht₀t hc h1c h2c hh h1h h2h h21 h1m
      (hd.1.le.trans hED) ((hd.2 hEm).le.trans hED)
  have hfin : {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}.Finite :=
    (Finset.finite_toSet (reps t)).subset fun p hp =>
      Finset.mem_coe.2 ((mem_reps ht2).2 hp.1)
  by_contra hcon
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 (not_le.1 hcon)
  have hne : ∀ p q : ℕ × ℕ, p.1.choose p.2 = t → 2 * p.2 ≤ p.1 → q.1.choose q.2 = t →
      2 * q.2 ≤ q.1 → p ≠ q → p.2 ≠ q.2 := fun p q hp hp' hq hq' hpq h2 =>
    hpq (halfReps_injOn_snd ht2 (Finset.mem_coe.2 ((mem_halfReps ht2).2 ⟨hp, hp'⟩))
      (Finset.mem_coe.2 ((mem_halfReps ht2).2 ⟨hq, hq'⟩)) h2)
  have h12 := hne x y hx.1 hx.2.2 hy.1 hy.2.2 hxy
  have h13 := hne x z hx.1 hx.2.2 hz.1 hz.2.2 hxz
  have h23 := hne y z hy.1 hy.2.2 hz.1 hz.2.2 hyz
  rcases Nat.lt_or_gt_of_ne h12 with a1 | a1 <;> rcases Nat.lt_or_gt_of_ne h13 with a2 | a2 <;>
    rcases Nat.lt_or_gt_of_ne h23 with a3 | a3 <;>
  first
    | omega
    | exact key x hx y hy z hz (by omega) (by omega)
    | exact key x hx z hz y hy (by omega) (by omega)
    | exact key y hy x hx z hz (by omega) (by omega)
    | exact key y hy z hz x hx (by omega) (by omega)
    | exact key z hz x hx y hy (by omega) (by omega)
    | exact key z hz y hy x hx (by omega) (by omega)

end Singmaster
