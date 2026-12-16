-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import Singmaster.MRSTT.Digamma

/-!
# The real binomial coefficient and the function `f_t`

Section 2 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture in the interior of
Pascal's triangle*. The binomial coefficient is extended to real arguments by
`binomR x y = Γ(x+1) / (Γ(y+1) Γ(x-y+1))`. For `t > 1` and `m > 0` the map `n ↦ binomR n m` is
strictly increasing on `[m, ∞)` from `1` to `∞`, so `fT t m` is the unique `n > m` with
`binomR n m = t` (`lt_fT`, `binomR_fT`, `eq_fT`); integer solutions of `C(n, m) = t` lie on this
curve (`natCast_eq_fT`). The implicit function theorem shows that `fT t` is smooth on `(0, ∞)`
(`contDiffOn_fT`), and differentiating `log binomR (f_t m) m = log t` gives the formula (2.11) for
`f_t'` (`deriv_fT`) and the second derivative formula (`iteratedDeriv_two_fT`). Proposition 2.1
(`fT_estimates`) gives the sizes of `f_t`, `f_t'`, `f_t''` for large `m` and `t` with
`2 m ≤ f_t(m)`; the analytic cores (`core_size`, `core_deriv`, `core_second`) rest on the
asymptotics of `ψ`, `ψ'`, `ψ''` and Stirling's formula from `Singmaster.MRSTT.Digamma`.
-/

namespace Singmaster

open Real Filter Topology

private theorem coreI_slope_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    digammaR a * (b - a) ≤ Real.log (Real.Gamma b) - Real.log (Real.Gamma a) ∧
      Real.log (Real.Gamma b) - Real.log (Real.Gamma a) ≤ digammaR b * (b - a) := by
  have hb : 0 < b := ha.trans hab
  have hc := Real.convexOn_log_Gamma
  have hba : 0 < b - a := by linarith
  have h1 := hc.deriv_le_slope (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb)
    hab (hasDerivAt_log_Gamma ha).differentiableAt
  have h2 := hc.slope_le_deriv (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb)
    hab (hasDerivAt_log_Gamma hb).differentiableAt
  have hd1 : deriv (Real.log ∘ Real.Gamma) a = digammaR a := rfl
  have hd2 : deriv (Real.log ∘ Real.Gamma) b = digammaR b := rfl
  rw [hd1, slope_def_field] at h1
  rw [hd2, slope_def_field] at h2
  simp only [Function.comp] at h1 h2
  constructor
  · exact (le_div_iff₀ hba).1 h1
  · exact (div_le_iff₀ hba).1 h2

private theorem coreI_digamma_le_log {x : ℝ} (hx : 0 < x) : digammaR x ≤ Real.log x := by
  have hc := Real.convexOn_log_Gamma
  have h := hc.deriv_le_slope (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith : 0 < x + 1))
    (by linarith) (hasDerivAt_log_Gamma hx).differentiableAt
  have hd : deriv (Real.log ∘ Real.Gamma) x = digammaR x := rfl
  rw [hd, slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  have hG : Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]
  rwa [hG, add_sub_cancel_left] at h

private theorem coreI_stirling : ∃ M : ℝ, ∀ m : ℝ, M ≤ m →
    1 ≤ m ∧ |Real.log (Real.Gamma (m + 1)) - (m * Real.log m - m)| ≤ m / 16 := by
  obtain ⟨C₂, hC₂⟩ := abs_log_Gamma_sub_stirling_le
  set K : ℝ := |C₂| + |Real.log (Real.sqrt (2 * π))| with hK
  have hlo := (Real.isLittleO_log_id_atTop).def (c := 1 / 32) (by norm_num)
  have hev : ∀ᶠ m : ℝ in atTop, 1 ≤ m ∧ ‖Real.log m‖ ≤ 1 / 32 * ‖id m‖ ∧ 32 * K ≤ m := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, eventually_ge_atTop (32 * K)] with m h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM m hm
  refine ⟨h1, ?_⟩
  have hm0 : 0 < m := by linarith
  simp only [id, Real.norm_eq_abs] at h2
  rw [abs_of_pos hm0] at h2
  have hlogm := (abs_le.1 h2)
  have hS := hC₂ m h1
  have hGm : Real.log (Real.Gamma (m + 1)) = Real.log (Real.Gamma m) + Real.log m := by
    rw [Real.Gamma_add_one hm0.ne', Real.log_mul hm0.ne' (Real.Gamma_pos_of_pos hm0).ne',
      add_comm]
  have hCm : C₂ / m ≤ |C₂| := by
    calc C₂ / m ≤ |C₂ / m| := le_abs_self _
      _ = |C₂| / m := by rw [abs_div, abs_of_pos hm0]
      _ ≤ |C₂| := div_le_self (abs_nonneg _) h1
  have hCm' : -|C₂| ≤ -(C₂ / m) := by
    have : -(C₂ / m) ≥ -|C₂| := by
      have := neg_abs_le (C₂ / m)
      have h5 : |C₂ / m| ≤ |C₂| := by
        rw [abs_div, abs_of_pos hm0]; exact div_le_self (abs_nonneg _) h1
      linarith
    exact this
  have hs := abs_le.1 hS
  have hc0 := le_abs_self (Real.log (Real.sqrt (2 * π)))
  have hc1 := neg_abs_le (Real.log (Real.sqrt (2 * π)))
  have hCa := le_abs_self C₂
  have hCb := neg_abs_le C₂
  have hCm2 : C₂ / m ≤ |C₂| := hCm
  rw [abs_le]
  have hmK : K ≤ m / 32 := by linarith
  rw [hGm]
  constructor <;> linarith [abs_nonneg C₂, abs_nonneg (Real.log (Real.sqrt (2 * π)))]

private theorem coreI_digamma_lower : ∃ N : ℝ, 1 ≤ N ∧ ∀ y : ℝ, N ≤ y →
    Real.log y - 1 / 16 ≤ digammaR y := by
  obtain ⟨C₁, hC₁⟩ := abs_digammaR_sub_log_le
  refine ⟨max 1 (16 * |C₁|), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hy2 : 16 * |C₁| ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have h := hC₁ y hy1
  have h2 : C₁ / y ≤ 1 / 16 := by
    calc C₁ / y ≤ |C₁| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
      _ ≤ 1 / 16 := by rw [div_le_iff₀ hy0]; linarith
  have := (abs_le.1 h).1
  have h3 : -(C₁ / y) ≥ -(1 / 16) := by linarith
  linarith

theorem core_size : ∃ m₀ : ℝ, 0 < m₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t m n : ℝ,
    1 < t → m₀ ≤ m → 2 * m ≤ n →
    Real.log (Real.Gamma (n + 1)) - Real.log (Real.Gamma (n - m + 1)) -
      Real.log (Real.Gamma (m + 1)) = Real.log t →
    (c * m * t ^ (1 / m) ≤ n ∧ n ≤ C * m * t ^ (1 / m)) ∧ 1 / 2 ≤ Real.log t / m ∧
    Real.log t / m / 8 ≤ Real.log (n / m) ∧ Real.log (n / m) ≤ Real.log t / m := by
  obtain ⟨M, hM⟩ := coreI_stirling
  obtain ⟨N, hN1, hN⟩ := coreI_digamma_lower
  refine ⟨max (max M N) 10, by positivity, Real.exp (-2), 1, Real.exp_pos _, one_pos,
    fun t m n ht hm hn hD => ?_⟩
  have hmM : M ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hmN : N ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hm10 : 10 ≤ m := (le_max_right _ _).trans hm
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨hm1, hSt⟩ := hM m hmM
  have hSt' := abs_le.1 hSt
  set A : ℝ := n - m + 1 with hA
  have hAm : m + 1 ≤ A := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  have hAn : n / 2 ≤ A := by rw [hA]; linarith
  have hAlt : A < n + 1 := by rw [hA]; linarith
  obtain ⟨hsl1, hsl2⟩ := coreI_slope_bounds hA0 hAlt
  have hdiff : n + 1 - A = m := by rw [hA]; ring
  rw [hdiff] at hsl1 hsl2
  have hψA : Real.log A - 1 / 16 ≤ digammaR A := hN A (by linarith)
  have hψn : digammaR (n + 1) ≤ Real.log (n + 1) :=
    coreI_digamma_le_log (by linarith)
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hlogA : Real.log n - Real.log 2 ≤ Real.log A := by
    rw [← Real.log_div hn0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hAn
  have hlogAm : Real.log m ≤ Real.log A := Real.log_le_log hm0 (by linarith)
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul hn0.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hL : Real.log t = m * (Real.log t / m) := by field_simp
  set L : ℝ := Real.log t / m with hLdef
  have hlogdiv : Real.log (n / m) = Real.log n - Real.log m := Real.log_div hn0.ne' hm0.ne'
  -- lower bound on L
  have h1 : m * (Real.log A - 1 / 16) ≤ m * digammaR A :=
    mul_le_mul_of_nonneg_left hψA hm0.le
  have h2 : m * digammaR (n + 1) ≤ m * Real.log (n + 1) :=
    mul_le_mul_of_nonneg_left hψn hm0.le
  have hLlow : m * (Real.log A - Real.log m + 7 / 8) ≤ m * L := by
    linarith
  have hLlow' : Real.log A - Real.log m + 7 / 8 ≤ L := le_of_mul_le_mul_left hLlow hm0
  have h4 : m * Real.log (n + 1) ≤ m * (Real.log n + Real.log 2) :=
    mul_le_mul_of_nonneg_left hlogn1 hm0.le
  have h5 : m * Real.log 2 ≤ m * (7 / 10) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have hLup : m * L ≤ m * (Real.log n - Real.log m + 2) := by
    linarith
  have hLup' : L ≤ Real.log n - Real.log m + 2 := le_of_mul_le_mul_left hLup hm0
  have hL1 : Real.log (n / m) ≤ L := by rw [hlogdiv]; linarith
  have hL2 : L - 2 ≤ Real.log (n / m) := by rw [hlogdiv]; linarith
  have hL3 : 1 / 2 ≤ L := by linarith
  have hnm : 2 ≤ n / m := by rw [le_div_iff₀ hm0]; linarith
  have hlogR : Real.log 2 ≤ Real.log (n / m) := Real.log_le_log (by norm_num) hnm
  have hnm0 : 0 < n / m := by positivity
  have hrpow : t ^ (1 / m) = Real.exp L := by
    rw [Real.rpow_def_of_pos (by linarith), hLdef]; congr 1; ring
  refine ⟨⟨?_, ?_⟩, hL3, ?_, hL1⟩
  · rw [hrpow]
    have : Real.exp (L - 2) ≤ n / m := by
      rw [← Real.exp_log hnm0]; exact Real.exp_le_exp.2 hL2
    rw [Real.exp_sub] at this
    have h3 : Real.exp (-2) = Real.exp 0 / Real.exp 2 := by rw [← Real.exp_sub]; norm_num
    rw [le_div_iff₀ hm0] at this
    rw [h3, Real.exp_zero]
    calc 1 / Real.exp 2 * m * Real.exp L = Real.exp L / Real.exp 2 * m := by ring
      _ ≤ n := this
  · rw [hrpow]
    have : n / m ≤ Real.exp L := by
      rw [← Real.exp_log hnm0]; exact Real.exp_le_exp.2 hL1
    rw [div_le_iff₀ hm0] at this
    linarith
  · by_cases h : L ≤ 5
    · linarith
    · linarith

private theorem coreII_basic : ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
    (1 / (2 * y) ≤ trigammaR y ∧ trigammaR y ≤ 2 / y) ∧
    (1 / (2 * y ^ 2) ≤ -tetragammaR y ∧ -tetragammaR y ≤ 2 / y ^ 2) := by
  obtain ⟨C₁, h₁⟩ := abs_trigammaR_sub_inv_le
  obtain ⟨C₂, h₂⟩ := abs_tetragammaR_add_inv_sq_le
  refine ⟨max 1 (max (2 * |C₁|) (2 * |C₂|)), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : 2 * |C₁| ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy3 : 2 * |C₂| ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy0 : 0 < y := by linarith
  have e1 := h₁ y hy1
  have e2 := h₂ y hy1
  have k1 : C₁ / y ^ 2 ≤ 1 / (2 * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [le_abs_self C₁]
  have k2 : C₂ / y ^ 3 ≤ 1 / (2 * y ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [le_abs_self C₂, sq_nonneg y]
  have a1 := abs_le.1 (e1.trans k1)
  have a2 := abs_le.1 (e2.trans k2)
  have f1 : 1 / y = 2 * (1 / (2 * y)) := by field_simp
  have f2 : 1 / y ^ 2 = 2 * (1 / (2 * y ^ 2)) := by field_simp
  have f3 : 2 / y = 4 * (1 / (2 * y)) := by field_simp; ring
  have f4 : 2 / y ^ 2 = 4 * (1 / (2 * y ^ 2)) := by field_simp; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

private theorem coreII_mvt {f f' : ℝ → ℝ} {y₀ a b : ℝ}
    (hd : ∀ x, y₀ ≤ x → HasDerivAt f (f' x) x) (ha : y₀ ≤ a) (hab : a ≤ b) :
    ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧ f b - f a = f' ξ * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · exact ⟨a, le_rfl, h.le, by rw [← h]; ring⟩
  · have hc : ContinuousOn f (Set.Icc a b) := fun x hx =>
      (hd x (ha.trans hx.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope f f' h hc
      (fun x hx => hd x (ha.trans hx.1.le))
    refine ⟨ξ, hξ.1.le, hξ.2.le, ?_⟩
    rw [hξ']
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')).symm

private theorem coreII_M1 : ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ a b : ℝ, y₀ ≤ a → a ≤ b →
    (b - a) / (2 * b) ≤ digammaR b - digammaR a ∧
      digammaR b - digammaR a ≤ 2 * (b - a) / a := by
  obtain ⟨y₀, hy₀, hb⟩ := coreII_basic
  refine ⟨y₀, hy₀, fun a b ha hab => ?_⟩
  have hapos : 0 < a := by linarith
  obtain ⟨ξ, hξa, hξb, he⟩ := coreII_mvt (f := digammaR) (f' := trigammaR) (y₀ := y₀)
    (fun x hx => hasDerivAt_digammaR (by linarith)) ha hab
  have hξ : 0 < ξ := by linarith
  have ⟨⟨l, u⟩, _⟩ := hb ξ (ha.trans hξa)
  have hba : 0 ≤ b - a := by linarith
  rw [he]
  constructor
  · calc (b - a) / (2 * b) = 1 / (2 * b) * (b - a) := by ring
      _ ≤ trigammaR ξ * (b - a) := by
        apply mul_le_mul_of_nonneg_right _ hba
        exact le_trans (by gcongr) l
  · calc trigammaR ξ * (b - a)
        _ ≤ 2 / a * (b - a) := by
          apply mul_le_mul_of_nonneg_right _ hba
          exact le_trans u (by gcongr)
        _ = 2 * (b - a) / a := by ring

private theorem coreII_M2 : ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ a b : ℝ, y₀ ≤ a → a ≤ b →
    (b - a) / (2 * b ^ 2) ≤ trigammaR a - trigammaR b ∧
      trigammaR a - trigammaR b ≤ 2 * (b - a) / a ^ 2 := by
  obtain ⟨y₀, hy₀, hb⟩ := coreII_basic
  refine ⟨y₀, hy₀, fun a b ha hab => ?_⟩
  have hapos : 0 < a := by linarith
  obtain ⟨ξ, hξa, hξb, he⟩ := coreII_mvt (f := trigammaR) (f' := tetragammaR) (y₀ := y₀)
    (fun x hx => hasDerivAt_trigammaR (by linarith)) ha hab
  have hξ : 0 < ξ := by linarith
  have ⟨_, ⟨l, u⟩⟩ := hb ξ (ha.trans hξa)
  have hba : 0 ≤ b - a := by linarith
  have he' : trigammaR a - trigammaR b = -tetragammaR ξ * (b - a) := by linarith
  rw [he']
  constructor
  · calc (b - a) / (2 * b ^ 2) = 1 / (2 * b ^ 2) * (b - a) := by ring
      _ ≤ -tetragammaR ξ * (b - a) := by
        apply mul_le_mul_of_nonneg_right _ hba
        exact le_trans (by gcongr) l
  · calc -tetragammaR ξ * (b - a)
        _ ≤ 2 / a ^ 2 * (b - a) := by
          apply mul_le_mul_of_nonneg_right _ hba
          exact le_trans u (by gcongr)
        _ = 2 * (b - a) / a ^ 2 := by ring

private theorem coreII_Log : ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ a b : ℝ, y₀ ≤ a → a ≤ b →
    (Real.log b - Real.log a) / 2 ≤ digammaR b - digammaR a ∧
      digammaR b - digammaR a ≤ 2 * (Real.log b - Real.log a) := by
  obtain ⟨y₀, hy₀, hb⟩ := coreII_basic
  refine ⟨y₀, hy₀, fun a b ha hab => ?_⟩
  have hapos : 0 < a := by linarith
  have hba : 0 ≤ b - a := by linarith
  obtain ⟨ξ, hξa, hξb, he⟩ := coreII_mvt
    (f := fun x => digammaR x - 1 / 2 * Real.log x)
    (f' := fun x => trigammaR x - 1 / 2 * x⁻¹) (y₀ := y₀)
    (fun x hx => (hasDerivAt_digammaR (by linarith)).sub
      ((Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul (1 / 2))) ha hab
  obtain ⟨ζ, hζa, hζb, he2⟩ := coreII_mvt
    (f := fun x => 2 * Real.log x - digammaR x)
    (f' := fun x => 2 * x⁻¹ - trigammaR x) (y₀ := y₀)
    (fun x hx => ((Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul 2).sub
      (hasDerivAt_digammaR (by linarith))) ha hab
  have hξ : 0 < ξ := by linarith
  have hζ : 0 < ζ := by linarith
  have ⟨⟨l, _⟩, _⟩ := hb ξ (ha.trans hξa)
  have ⟨⟨_, u⟩, _⟩ := hb ζ (ha.trans hζa)
  have e1 : 1 / 2 * ξ⁻¹ = 1 / (2 * ξ) := by field_simp
  have e2 : 2 * ζ⁻¹ = 2 / ζ := by field_simp
  have p1 : 0 ≤ (trigammaR ξ - 1 / 2 * ξ⁻¹) * (b - a) :=
    mul_nonneg (by rw [e1]; linarith) hba
  have p2 : 0 ≤ (2 * ζ⁻¹ - trigammaR ζ) * (b - a) :=
    mul_nonneg (by rw [e2]; linarith) hba
  constructor <;> nlinarith

private theorem coreII_half_log {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 2)
  have h2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx.ne' (by norm_num)
  have h3 := Real.log_two_lt_d9
  linarith

private theorem coreII_G1 {m n : ℝ} (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    1 / 4 * ((n - 2 * m) / n) * Real.log (n / m) ≤ Real.log ((n - m + 1) / (m + 1)) ∧
    Real.log ((n - m + 1) / (m + 1)) ≤ 8 * ((n - 2 * m) / n) * Real.log (n / m) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨x, rfl⟩ : ∃ x, n = x * m := ⟨n / m, by field_simp⟩
  have hx2 : 2 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hxm : x * m / m = x := mul_div_cancel_right₀ x hm0.ne'
  have hf : (x * m - 2 * m) / (x * m) = (x - 2) / x := by field_simp
  rw [hxm, hf]
  have hA : 0 < x * m - m + 1 := by nlinarith
  have hB : 0 < m + 1 := by linarith
  have hA' : x * m - m + 1 ≠ 0 := hA.ne'
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlx2 : 1 / 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2
    have := Real.log_two_gt_d9
    linarith
  have hf0 : 0 ≤ (x - 2) / x := div_nonneg (by linarith) hx0.le
  have hratio : (x * m - m + 1) / (m + 1) ≤ x := by
    rw [div_le_iff₀ hB]; nlinarith
  have hl_le : Real.log ((x * m - m + 1) / (m + 1)) ≤ Real.log x :=
    Real.log_le_log (by positivity) hratio
  have hhalf := coreII_half_log hx0
  constructor
  · by_cases hx : 8 ≤ x
    · have h1 : 7 * x / 16 ≤ (x * m - m + 1) / (m + 1) := by
        rw [le_div_iff₀ hB]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 8) (by linarith : (0 : ℝ) ≤ m - 1)]
      have h2 : x ≤ (7 * x / 16) ^ 3 := by nlinarith [sq_nonneg x, mul_pos hx0 hx0]
      have h3 : x ≤ ((x * m - m + 1) / (m + 1)) ^ 3 :=
        h2.trans (pow_le_pow_left₀ (by positivity) h1 3)
      have h4 := Real.log_le_log hx0 h3
      rw [Real.log_pow] at h4
      have hf1 : (x - 2) / x ≤ 1 := by rw [div_le_one hx0]; linarith
      push_cast at h4
      nlinarith [mul_nonneg hlx0 (sub_nonneg.2 hf1)]
    · rw [not_le] at hx
      have h1 := Real.one_sub_inv_le_log_of_pos
        (by positivity : 0 < (x * m - m + 1) / (m + 1))
      rw [inv_div] at h1
      have h2 : (x - 2) / x ≤ 1 - (m + 1) / (x * m - m + 1) := by
        have : 1 - (m + 1) / (x * m - m + 1) = (x - 2) * m / (x * m - m + 1) := by
          rw [eq_div_iff hA', sub_mul, one_mul, div_mul_cancel₀ _ hA']; ring
        rw [this, div_le_div_iff₀ hx0 hA]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by linarith : (0 : ℝ) ≤ m - 1)]
      have h3 : 0 ≤ 1 - Real.log x / 4 := by linarith
      nlinarith [mul_nonneg hf0 h3]
  · by_cases hx : 4 ≤ x
    · have hf1 : 1 / 2 ≤ (x - 2) / x := by
        rw [div_le_div_iff₀ (by norm_num) hx0]; linarith
      nlinarith [mul_nonneg hlx0 (by linarith : (0 : ℝ) ≤ 8 * ((x - 2) / x) - 1)]
    · rw [not_le] at hx
      have h1 := Real.log_le_sub_one_of_pos
        (by positivity : 0 < (x * m - m + 1) / (m + 1))
      have h2 : (x * m - m + 1) / (m + 1) - 1 ≤ 4 * ((x - 2) / x) := by
        have : (x * m - m + 1) / (m + 1) - 1 = (x - 2) * m / (m + 1) := by
          field_simp; ring
        rw [this, show 4 * ((x - 2) / x) = 4 * (x - 2) / x by ring,
          div_le_div_iff₀ hB hx0]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by nlinarith : (0 : ℝ) ≤
          4 * m + 4 - x * m)]
      nlinarith [mul_nonneg hf0 (by linarith : (0 : ℝ) ≤ Real.log x - 1 / 2)]

private theorem coreII_G2 {m n : ℝ} (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    Real.log (n / m) / 6 ≤ Real.log ((n + 1) / (m + 1)) ∧
    Real.log ((n + 1) / (m + 1)) ≤ Real.log (n / m) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨x, rfl⟩ : ∃ x, n = x * m := ⟨n / m, by field_simp⟩
  have hx2 : 2 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hxm : x * m / m = x := mul_div_cancel_right₀ x hm0.ne'
  rw [hxm]
  have hA : 0 < x * m + 1 := by nlinarith
  have hB : 0 < m + 1 := by linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hratio : (x * m + 1) / (m + 1) ≤ x := by
    rw [div_le_iff₀ hB]; nlinarith
  have hhalf := coreII_half_log hx0
  refine ⟨?_, Real.log_le_log (by positivity) hratio⟩
  by_cases hx : 4 ≤ x
  · have h1 : x / 2 ≤ (x * m + 1) / (m + 1) := by
      rw [le_div_iff₀ hB]; nlinarith
    have h2 : x ≤ (x / 2) ^ 3 := by nlinarith [sq_nonneg x, mul_pos hx0 hx0]
    have h3 : x ≤ ((x * m + 1) / (m + 1)) ^ 3 :=
      h2.trans (pow_le_pow_left₀ (by positivity) h1 3)
    have h4 := Real.log_le_log hx0 h3
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  · rw [not_le] at hx
    have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (x * m + 1) / (m + 1))
    rw [inv_div] at h1
    have h2 : 1 / 3 ≤ 1 - (m + 1) / (x * m + 1) := by
      have : 1 - (m + 1) / (x * m + 1) = (x - 1) * m / (x * m + 1) := by
        field_simp; ring
      rw [this, div_le_div_iff₀ (by norm_num) hA]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by linarith : (0 : ℝ) ≤ m - 1)]
    linarith

theorem core_deriv : ∃ m₀ : ℝ, 0 < m₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m n L : ℝ,
    m₀ ≤ m → 2 * m ≤ n → 1 / 2 ≤ L → L / 8 ≤ Real.log (n / m) → Real.log (n / m) ≤ L →
    c * (n - 2 * m) * L / m ≤
      (digammaR (n - m + 1) - digammaR (m + 1)) / (digammaR (n + 1) - digammaR (n - m + 1)) ∧
    (digammaR (n - m + 1) - digammaR (m + 1)) / (digammaR (n + 1) - digammaR (n - m + 1)) ≤
      C * (n - 2 * m) * L / m := by
  obtain ⟨y₁, hy₁, hM1⟩ := coreII_M1
  obtain ⟨y₂, hy₂, hLog⟩ := coreII_Log
  refine ⟨max y₁ y₂, lt_of_lt_of_le one_pos (hy₁.trans (le_max_left _ _)),
    1 / 256, 64, by norm_num, by norm_num, ?_⟩
  intro m n L hm hn hL1 hL2 hL3
  have hm1 : y₁ ≤ m := (le_max_left _ _).trans hm
  have hm2 : y₂ ≤ m := (le_max_right _ _).trans hm
  have hm' : 1 ≤ m := hy₁.trans hm1
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hA : 0 < n - m + 1 := by linarith
  have hB : 0 < m + 1 := by linarith
  have hAB : m + 1 ≤ n - m + 1 := by linarith
  have hAn : n + 1 - (n - m + 1) = m := by ring
  obtain ⟨hQ1, hQ2⟩ := hM1 (n - m + 1) (n + 1) (by linarith) (by linarith)
  rw [hAn] at hQ1 hQ2
  obtain ⟨hP1, hP2⟩ := hLog (m + 1) (n - m + 1) (by linarith) hAB
  rw [← Real.log_div hA.ne' hB.ne'] at hP1 hP2
  obtain ⟨hG1, hG2⟩ := coreII_G1 hm' hn
  have hQlo : m / (4 * n) ≤ digammaR (n + 1) - digammaR (n - m + 1) := by
    refine le_trans ?_ hQ1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hQhi : digammaR (n + 1) - digammaR (n - m + 1) ≤ 4 * m / n := by
    refine hQ2.trans ?_
    rw [div_le_div_iff₀ hA hn0]
    nlinarith
  have hQpos : 0 < digammaR (n + 1) - digammaR (n - m + 1) := lt_of_lt_of_le (by positivity) hQlo
  have hf0 : 0 ≤ (n - 2 * m) / n := div_nonneg (by linarith) hn0.le
  have hL0 : 0 < L := by linarith
  have hlx : 0 ≤ Real.log (n / m) := by linarith
  have hfL : (n - 2 * m) / n * L = (n - 2 * m) * L / n := by ring
  have hfl := mul_le_mul_of_nonneg_left hL2 hf0
  have hfl2 := mul_le_mul_of_nonneg_left hL3 hf0
  have hnm : 0 ≤ (n - 2 * m) * L / m := div_nonneg (mul_nonneg (by linarith) hL0.le) hm0.le
  constructor
  · rw [le_div_iff₀ hQpos]
    have k1 := mul_le_mul_of_nonneg_left hQhi hnm
    have k2 : (n - 2 * m) * L / m * (4 * m / n) = 4 * ((n - 2 * m) / n * L) := by
      field_simp
    have k3 : 1 / 256 * (n - 2 * m) * L / m = 1 / 256 * ((n - 2 * m) * L / m) := by ring
    rw [k3, mul_assoc]
    nlinarith
  · rw [div_le_iff₀ hQpos]
    have k1 := mul_le_mul_of_nonneg_left hQlo hnm
    have k2 : (n - 2 * m) * L / m * (m / (4 * n)) = 1 / 4 * ((n - 2 * m) / n * L) := by
      field_simp
    have k3 : 64 * (n - 2 * m) * L / m = 64 * ((n - 2 * m) * L / m) := by ring
    rw [k3, mul_assoc]
    nlinarith

private theorem coreII_alg {a b c p q r m n h : ℝ} (hm : 0 < m) (hn : 2 * m ≤ n)
    (hh : 1 / 2 ≤ h) (hab : a ≤ b)
    (hD1 : (c - b) * n ≤ 4 * m) (hD2 : m ≤ 4 * n * (c - b))
    (hca1 : h / 12 ≤ c - a) (hca2 : c - a ≤ 2 * h)
    (hp0 : 0 < p) (hp : p * m ≤ 2) (hr0 : 0 < r) (hr : r * n ≤ 2)
    (hq1 : m ≤ 8 * n ^ 2 * (q - r)) (hq2 : n ^ 2 * (q - r) ≤ 8 * m) :
    h ^ 2 * m ≤ 1152 * (n ^ 2 * ((c - b) ^ 2 * p + (c - a) ^ 2 * q - (b - a) ^ 2 * r)) ∧
    n ^ 2 * ((c - b) ^ 2 * p + (c - a) ^ 2 * q - (b - a) ^ 2 * r) ≤ 224 * (h ^ 2 * m) := by
  have hn0 : 0 < n := by linarith
  have hD0 : 0 ≤ c - b := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have hba : 0 ≤ b - a := by linarith
  have hT : (c - b) ^ 2 * p + (c - a) ^ 2 * q - (b - a) ^ 2 * r
      = (c - b) ^ 2 * p + (c - a) ^ 2 * (q - r) + r * ((c - b) * ((c - a) + (b - a))) := by
    ring
  have hca0 : 0 ≤ c - a := by linarith
  have hh0 : 0 < h := by linarith
  rw [hT]
  have t1 : 0 ≤ (c - b) ^ 2 * p := mul_nonneg (sq_nonneg _) hp0.le
  have t3 : 0 ≤ r * ((c - b) * ((c - a) + (b - a))) :=
    mul_nonneg hr0.le (mul_nonneg hD0 (by linarith))
  constructor
  · have e1 : (h / 12) ^ 2 ≤ (c - a) ^ 2 := pow_le_pow_left₀ (by positivity) hca1 2
    have e2 : (h / 12) ^ 2 * (m / 8) ≤ (c - a) ^ 2 * (n ^ 2 * (q - r)) :=
      mul_le_mul e1 (by linarith) (by positivity) (sq_nonneg _)
    have e3 : n ^ 2 * ((c - a) ^ 2 * (q - r)) = (c - a) ^ 2 * (n ^ 2 * (q - r)) := by ring
    have e4 : 0 ≤ n ^ 2 * ((c - b) ^ 2 * p) := by positivity
    have e5 : 0 ≤ n ^ 2 * (r * ((c - b) * ((c - a) + (b - a)))) := by positivity
    nlinarith
  · -- upper bounds on the three terms
    have u1 : n ^ 2 * ((c - b) ^ 2 * p) ≤ 32 * m := by
      have : ((c - b) * n) ^ 2 ≤ (4 * m) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hD0 hn0.le) hD1 2
      have h2 : n ^ 2 * ((c - b) ^ 2 * p) = ((c - b) * n) ^ 2 * p := by ring
      rw [h2]
      calc ((c - b) * n) ^ 2 * p ≤ (4 * m) ^ 2 * p := mul_le_mul_of_nonneg_right this hp0.le
        _ = 16 * m * (p * m) := by ring
        _ ≤ 16 * m * 2 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 32 * m := by ring
    have u2 : n ^ 2 * ((c - a) ^ 2 * (q - r)) ≤ 32 * (h ^ 2 * m) := by
      have e1 : (c - a) ^ 2 ≤ (2 * h) ^ 2 := pow_le_pow_left₀ hca0 hca2 2
      have e3 : n ^ 2 * ((c - a) ^ 2 * (q - r)) = (c - a) ^ 2 * (n ^ 2 * (q - r)) := by ring
      rw [e3]
      calc (c - a) ^ 2 * (n ^ 2 * (q - r)) ≤ (2 * h) ^ 2 * (8 * m) :=
            mul_le_mul e1 hq2 (by nlinarith) (sq_nonneg _)
        _ = 32 * (h ^ 2 * m) := by ring
    have u3 : n ^ 2 * (r * ((c - b) * ((c - a) + (b - a)))) ≤ 32 * (h * m) := by
      have h2 : n ^ 2 * (r * ((c - b) * ((c - a) + (b - a))))
          = (r * n) * ((c - b) * n) * ((c - a) + (b - a)) := by ring
      rw [h2]
      have hrD : (r * n) * ((c - b) * n) ≤ 2 * (4 * m) :=
        mul_le_mul hr hD1 (mul_nonneg hD0 hn0.le) (by norm_num)
      calc (r * n) * ((c - b) * n) * ((c - a) + (b - a))
          ≤ 2 * (4 * m) * ((c - a) + (b - a)) :=
            mul_le_mul_of_nonneg_right hrD (by linarith)
        _ ≤ 2 * (4 * m) * (4 * h) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 32 * (h * m) := by ring
    have hhh : h ≤ 2 * h ^ 2 := by nlinarith
    have hm1 : 1 ≤ 4 * h ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hhh hm.le, mul_le_mul_of_nonneg_right hm1 hm.le]

private theorem coreII_second_abs {a b c p q r m n L lx lam : ℝ} (hm' : 1 ≤ m)
    (hn : 2 * m ≤ n) (hL2 : L / 8 ≤ lx) (hL3 : lx ≤ L) (hlx : 1 / 2 ≤ lx)
    (hQ1 : m / (2 * (n + 1)) ≤ c - b) (hQ2 : c - b ≤ 2 * m / (n - m + 1))
    (hR1 : m / (2 * (n + 1) ^ 2) ≤ q - r) (hR2 : q - r ≤ 2 * m / (n - m + 1) ^ 2)
    (hab : a ≤ b) (hS1 : lam / 2 ≤ c - a) (hS2 : c - a ≤ 2 * lam)
    (hG1 : lx / 6 ≤ lam) (hG2 : lam ≤ lx)
    (hp0 : 0 < p) (hp : p * m ≤ 2) (hr0 : 0 < r) (hr : r * n ≤ 2) :
    1 / 4718592 * n * (L / m) ^ 2 ≤ ((c - b) ^ 2 * p + (c - a) ^ 2 * q - (b - a) ^ 2 * r) /
        (c - b) ^ 3 ∧
    ((c - b) ^ 2 * p + (c - a) ^ 2 * q - (b - a) ^ 2 * r) / (c - b) ^ 3 ≤
      14336 * n * (L / m) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hA : 0 < n - m + 1 := by linarith
  have hQlo : m / (4 * n) ≤ c - b := by
    refine le_trans ?_ hQ1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hQhi : c - b ≤ 4 * m / n := by
    refine hQ2.trans ?_
    rw [div_le_div_iff₀ hA hn0]
    nlinarith
  have hQpos : 0 < c - b := lt_of_lt_of_le (by positivity) hQlo
  rw [le_div_iff₀ hn0] at hQhi
  rw [div_le_iff₀ (by positivity)] at hQlo
  have hqr0 : 0 ≤ q - r := le_trans (by positivity) hR1
  have hq1 : m ≤ 8 * n ^ 2 * (q - r) := by
    rw [div_le_iff₀ (by positivity)] at hR1
    have h1 : 2 * (n + 1) ^ 2 ≤ 8 * n ^ 2 := by nlinarith
    calc m ≤ (q - r) * (2 * (n + 1) ^ 2) := hR1
      _ ≤ (q - r) * (8 * n ^ 2) := mul_le_mul_of_nonneg_left h1 hqr0
      _ = 8 * n ^ 2 * (q - r) := by ring
  have hq2 : n ^ 2 * (q - r) ≤ 8 * m := by
    rw [le_div_iff₀ (by positivity)] at hR2
    have h1 : n ^ 2 ≤ 4 * (n - m + 1) ^ 2 := by nlinarith
    calc n ^ 2 * (q - r) ≤ 4 * (n - m + 1) ^ 2 * (q - r) :=
          mul_le_mul_of_nonneg_right h1 hqr0
      _ = 4 * ((q - r) * (n - m + 1) ^ 2) := by ring
      _ ≤ 4 * (2 * m) := by linarith
      _ = 8 * m := by ring
  obtain ⟨hk1, hk2⟩ := coreII_alg (h := lx) hm0 hn hlx hab hQhi (by linarith only [hQlo])
    (by linarith only [hS1, hG1]) (by linarith only [hS2, hG2]) hp0 hp hr0 hr hq1 hq2
  have hD3a : n ^ 3 * (c - b) ^ 3 ≤ 64 * m ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hQhi 3
    nlinarith
  have hD3b : m ^ 3 ≤ 64 * (n ^ 3 * (c - b) ^ 3) := by
    have := pow_le_pow_left₀ (by positivity) hQlo 3
    nlinarith
  have hD3 : 0 < (c - b) ^ 3 := pow_pos hQpos 3
  have hL0 : 0 < L := by linarith
  have hlx0 : 0 ≤ lx := by linarith
  constructor
  · rw [le_div_iff₀ hD3]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < n ^ 2)
    have e1 : n ^ 2 * (1 / 4718592 * n * (L / m) ^ 2 * (c - b) ^ 3) =
        1 / 4718592 * (L ^ 2 / m ^ 2) * (n ^ 3 * (c - b) ^ 3) := by
      field_simp
    have e2 : 1 / 4718592 * (L ^ 2 / m ^ 2) * (n ^ 3 * (c - b) ^ 3) ≤
        1 / 4718592 * (L ^ 2 / m ^ 2) * (64 * m ^ 3) :=
      mul_le_mul_of_nonneg_left hD3a (by positivity)
    have e3 : 1 / 4718592 * (L ^ 2 / m ^ 2) * (64 * m ^ 3) = L ^ 2 * m / 73728 := by
      field_simp; ring
    have e4 : (L / 8) ^ 2 ≤ lx ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
    have e5 := mul_le_mul_of_nonneg_right e4 hm0.le
    rw [e1]
    linarith only [e2, e3, e5, hk1]
  · rw [div_le_iff₀ hD3]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < n ^ 2)
    have e1 : n ^ 2 * (14336 * n * (L / m) ^ 2 * (c - b) ^ 3) =
        14336 * (L ^ 2 / m ^ 2) * (n ^ 3 * (c - b) ^ 3) := by
      field_simp
    have e2 : 14336 * (L ^ 2 / m ^ 2) * (m ^ 3 / 64) ≤
        14336 * (L ^ 2 / m ^ 2) * (n ^ 3 * (c - b) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [hD3b]) (by positivity)
    have e3 : 14336 * (L ^ 2 / m ^ 2) * (m ^ 3 / 64) = 224 * (L ^ 2 * m) := by
      field_simp; ring
    have e4 : lx ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlx0 hL3 2
    have e5 := mul_le_mul_of_nonneg_right e4 hm0.le
    rw [e1]
    linarith only [e2, e3, e5, hk2]

theorem core_second : ∃ m₀ : ℝ, 0 < m₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m n L : ℝ,
    m₀ ≤ m → 2 * m ≤ n → 1 / 2 ≤ L → L / 8 ≤ Real.log (n / m) → Real.log (n / m) ≤ L →
    c * n * (L / m) ^ 2 ≤
      ((digammaR (n + 1) - digammaR (n - m + 1)) ^ 2 * trigammaR (m + 1) +
        (digammaR (n + 1) - digammaR (m + 1)) ^ 2 * trigammaR (n - m + 1) -
        (digammaR (n - m + 1) - digammaR (m + 1)) ^ 2 * trigammaR (n + 1)) /
        (digammaR (n + 1) - digammaR (n - m + 1)) ^ 3 ∧
    ((digammaR (n + 1) - digammaR (n - m + 1)) ^ 2 * trigammaR (m + 1) +
        (digammaR (n + 1) - digammaR (m + 1)) ^ 2 * trigammaR (n - m + 1) -
        (digammaR (n - m + 1) - digammaR (m + 1)) ^ 2 * trigammaR (n + 1)) /
        (digammaR (n + 1) - digammaR (n - m + 1)) ^ 3 ≤ C * n * (L / m) ^ 2 := by
  obtain ⟨y₁, hy₁, hM1⟩ := coreII_M1
  obtain ⟨y₂, hy₂, hM2⟩ := coreII_M2
  obtain ⟨y₃, hy₃, hLog⟩ := coreII_Log
  obtain ⟨y₄, hy₄, hbas⟩ := coreII_basic
  refine ⟨max (max y₁ y₂) (max y₃ y₄),
    lt_of_lt_of_le one_pos (hy₁.trans ((le_max_left _ _).trans (le_max_left _ _))),
    1 / 4718592, 14336, by norm_num, by norm_num, ?_⟩
  intro m n L hm hn hL1 hL2 hL3
  have hm1 : y₁ ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hm2 : y₂ ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hm3 : y₃ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm4 : y₄ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm' : 1 ≤ m := hy₁.trans hm1
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hA : 0 < n - m + 1 := by linarith
  have hB : 0 < m + 1 := by linarith
  have hAB : m + 1 ≤ n - m + 1 := by linarith
  have hAn : n + 1 - (n - m + 1) = m := by ring
  have hx2 : 2 ≤ n / m := by rw [le_div_iff₀ hm0]; linarith
  have hlx : 1 / 2 ≤ Real.log (n / m) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2
    have := Real.log_two_gt_d9
    linarith
  obtain ⟨hQ1, hQ2⟩ := hM1 (n - m + 1) (n + 1) (by linarith) (by linarith)
  rw [hAn] at hQ1 hQ2
  obtain ⟨hR1, hR2⟩ := hM2 (n - m + 1) (n + 1) (by linarith) (by linarith)
  rw [hAn] at hR1 hR2
  obtain ⟨hP1, -⟩ := hLog (m + 1) (n - m + 1) (by linarith) hAB
  rw [← Real.log_div hA.ne' hB.ne'] at hP1
  have hPnn : 0 ≤ Real.log ((n - m + 1) / (m + 1)) :=
    Real.log_nonneg ((one_le_div hB).2 hAB)
  obtain ⟨hS1, hS2⟩ := hLog (m + 1) (n + 1) (by linarith) (by linarith)
  rw [← Real.log_div (by linarith) hB.ne'] at hS1 hS2
  obtain ⟨hG1, hG2⟩ := coreII_G2 hm' hn
  have hp : trigammaR (m + 1) * m ≤ 2 := by
    have := (hbas (m + 1) (by linarith)).1.2
    rw [le_div_iff₀ hB] at this
    nlinarith
  have hr : trigammaR (n + 1) * n ≤ 2 := by
    have := (hbas (n + 1) (by linarith)).1.2
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < n + 1)] at this
    nlinarith
  exact coreII_second_abs hm' hn hL2 hL3 hlx hQ1 hQ2 hR1 hR2
    (by linarith only [hP1, hPnn]) hS1 hS2 hG1 hG2 (trigammaR_pos hB)
    hp (trigammaR_pos (by linarith : (0 : ℝ) < n + 1)) hr

open Set
open scoped ContDiff

/-- The binomial coefficient of real arguments, `Γ(x+1)/(Γ(y+1)Γ(x-y+1))`. -/
noncomputable def binomR (x y : ℝ) : ℝ :=
  Real.Gamma (x + 1) / (Real.Gamma (y + 1) * Real.Gamma (x - y + 1))

theorem binomR_natCast {n m : ℕ} (h : m ≤ n) : binomR n m = n.choose m := by
  rw [Nat.cast_choose ℝ h, binomR, ← Real.Gamma_nat_eq_factorial, ← Real.Gamma_nat_eq_factorial,
    ← Real.Gamma_nat_eq_factorial, Nat.cast_sub h]

/-- `log Γ` is smooth on `(0, ∞)`. -/
private theorem contDiffAt_logGamma {n : WithTop ℕ∞} {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ n (fun y => Real.log (Real.Gamma y)) x := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s fun m h => by
      have := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at this
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hs' : 0 < s.re := hs
      linarith).differentiableWithinAt
  have h1 : ContDiffAt ℂ n Complex.Gamma (x : ℂ) :=
    (hdiff.contDiffOn hopen).contDiffAt (hopen.mem_nhds (by simpa using hx))
  have h2 : ContDiffAt ℝ n Complex.Gamma (x : ℂ) := h1.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ n (fun y : ℝ => Complex.Gamma (y : ℂ)) x :=
    h2.comp x Complex.ofRealCLM.contDiff.contDiffAt
  have hG : ContDiffAt ℝ n Real.Gamma x :=
    (Complex.reCLM.contDiff.contDiffAt.comp x h3 :)
  exact (Real.contDiffAt_log.2 (Real.Gamma_pos_of_pos hx).ne').comp x hG

private theorem digammaR_strictMonoOn : StrictMonoOn digammaR (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx => ?_
  · exact fun x hx => (hasDerivAt_digammaR hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hasDerivAt_digammaR hx).deriv]
    exact trigammaR_pos hx

/-- The logarithm of the real binomial coefficient, as a function of `(m, n)`. -/
private noncomputable def lb (m n : ℝ) : ℝ :=
  Real.log (Real.Gamma (n + 1)) - Real.log (Real.Gamma (m + 1)) -
    Real.log (Real.Gamma (n - m + 1))

private theorem binomR_pos {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) : 0 < binomR n m := by
  have h1 : 0 < n + 1 := by linarith
  have h2 : 0 < m + 1 := by linarith
  have h3 : 0 < n - m + 1 := by linarith
  unfold binomR
  have := Real.Gamma_pos_of_pos h1
  have := Real.Gamma_pos_of_pos h2
  have := Real.Gamma_pos_of_pos h3
  positivity

private theorem log_binomR {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) :
    Real.log (binomR n m) = lb m n := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < n + 1)
  have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < m + 1)
  have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < n - m + 1)
  rw [binomR, lb, Real.log_div h1.ne' (mul_pos h2 h3).ne', Real.log_mul h2.ne' h3.ne']
  ring

private theorem lb_self {m : ℝ} : lb m m = 0 := by
  simp [lb]

private theorem hasDerivAt_lb {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) :
    HasDerivAt (lb m) (digammaR (n + 1) - digammaR (n - m + 1)) n := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (y + 1))) (digammaR (n + 1)) n := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < n + 1)).comp n
      ((hasDerivAt_id n).add_const 1)
    exact this.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (y - m + 1)))
      (digammaR (n - m + 1)) n := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < n - m + 1)).comp n
      (((hasDerivAt_id n).sub_const m).add_const 1)
    exact this.congr_deriv (mul_one _)
  have := (h1.sub (hasDerivAt_const n (Real.log (Real.Gamma (m + 1))))).sub h2
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => rfl

private theorem lb_strictMonoOn {m : ℝ} (hm : 0 < m) : StrictMonoOn (lb m) (Ici m) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici m) ?_ fun n hn => ?_
  · exact fun n hn => (hasDerivAt_lb hm hn).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hn
    have hn' : m < n := hn
    rw [(hasDerivAt_lb hm hn'.le).deriv, sub_pos]
    exact digammaR_strictMonoOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
      (by linarith)

/-- `ψ` is unbounded above. -/
private theorem exists_digammaR_ge (B : ℝ) : ∃ y : ℝ, 1 ≤ y ∧ B ≤ digammaR y := by
  obtain ⟨C, hC⟩ := abs_digammaR_sub_log_le
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 1 le_rfl)
    simpa using this
  refine ⟨max 1 (Real.exp (B + C)), le_max_left _ _, ?_⟩
  set y := max 1 (Real.exp (B + C)) with hy
  have hy1 : 1 ≤ y := le_max_left _ _
  have h1 := (abs_le.1 (hC y hy1)).1
  have h2 : C / y ≤ C := div_le_self hC0 hy1
  have h3 : B + C ≤ Real.log y := by
    calc B + C = Real.log (Real.exp (B + C)) := (Real.log_exp _).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  linarith

/-- Slope bound from convexity: `m ψ(n - m + 1) ≤ log Γ(n+1) - log Γ(n-m+1)`. -/
private theorem mul_digammaR_le {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) :
    m * digammaR (n - m + 1) ≤
      Real.log (Real.Gamma (n + 1)) - Real.log (Real.Gamma (n - m + 1)) := by
  have hc := Real.convexOn_log_Gamma
  have h := hc.deriv_le_slope (Set.mem_Ioi.2 (by linarith : 0 < n - m + 1))
    (Set.mem_Ioi.2 (by linarith : 0 < n + 1)) (by linarith)
    (hasDerivAt_log_Gamma (by linarith : 0 < n - m + 1)).differentiableAt
  have hd : deriv (Real.log ∘ Real.Gamma) (n - m + 1) = digammaR (n - m + 1) := rfl
  rw [hd, slope_def_field] at h
  simp only [Function.comp, show n + 1 - (n - m + 1) = m by ring] at h
  rw [le_div_iff₀ hm] at h
  linarith

private theorem exists_lb_eq {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    ∃ n : ℝ, m < n ∧ lb m n = Real.log t := by
  have hlt : 0 < Real.log t := Real.log_pos ht
  obtain ⟨y, hy1, hy⟩ := exists_digammaR_ge ((Real.log t + Real.log (Real.Gamma (m + 1))) / m)
  set N := y + m - 1 with hN
  have hmN : m ≤ N := by rw [hN]; linarith
  have hNm : N - m + 1 = y := by rw [hN]; ring
  have hlbN : Real.log t ≤ lb m N := by
    have h1 := mul_digammaR_le hm hmN
    rw [hNm] at h1
    have h2 : Real.log t + Real.log (Real.Gamma (m + 1)) ≤ m * digammaR y := by
      rwa [div_le_iff₀ hm, mul_comm] at hy
    unfold lb
    rw [hNm]
    linarith
  have hcont : ContinuousOn (lb m) (Icc m N) := fun n hn =>
    (hasDerivAt_lb hm hn.1).continuousAt.continuousWithinAt
  obtain ⟨n, hn, hne⟩ := intermediate_value_Icc hmN hcont
    ⟨by rw [lb_self]; exact hlt.le, hlbN⟩
  refine ⟨n, lt_of_le_of_ne hn.1 ?_, hne⟩
  rintro rfl
  rw [lb_self] at hne
  linarith

theorem exists_binomR_eq {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    ∃ n : ℝ, m < n ∧ binomR n m = t := by
  obtain ⟨n, hn, h⟩ := exists_lb_eq ht hm
  refine ⟨n, hn, ?_⟩
  have h1 := binomR_pos hm hn.le
  have := log_binomR hm hn.le
  rw [h] at this
  exact Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (by linarith)) this

/-- `f_t(m)`: for `t > 1` and `m > 0`, the unique `n > m` with `binomR n m = t`
(any junk value otherwise). -/
noncomputable def fT (t m : ℝ) : ℝ := Classical.epsilon fun n => m < n ∧ binomR n m = t

private theorem fT_spec {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    m < fT t m ∧ binomR (fT t m) m = t :=
  Classical.epsilon_spec (p := fun n => m < n ∧ binomR n m = t) (exists_binomR_eq ht hm)

theorem lt_fT {t m : ℝ} (ht : 1 < t) (hm : 0 < m) : m < fT t m := (fT_spec ht hm).1

theorem binomR_fT {t m : ℝ} (ht : 1 < t) (hm : 0 < m) : binomR (fT t m) m = t :=
  (fT_spec ht hm).2

theorem eq_fT {t m n : ℝ} (ht : 1 < t) (hm : 0 < m) (hmn : m < n) (h : binomR n m = t) :
    n = fT t m := by
  have h1 := lt_fT ht hm
  have h2 := binomR_fT ht hm
  have h3 : lb m n = lb m (fT t m) := by
    rw [← log_binomR hm hmn.le, ← log_binomR hm h1.le, h, h2]
  exact (lb_strictMonoOn hm).injOn (Set.mem_Ici.2 hmn.le) (Set.mem_Ici.2 h1.le) h3

/-- Integer solutions of `C(n, m) = t` lie on `f_t`. -/
theorem natCast_eq_fT {t n m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) (h : n.choose m = t) :
    (n : ℝ) = fT t m := by
  have hmn : m < n := by
    by_contra hcon
    rcases Nat.lt_or_ge n m with h1 | h1
    · rw [Nat.choose_eq_zero_of_lt h1] at h
      omega
    · have : n = m := le_antisymm (not_lt.1 hcon) h1
      subst this
      rw [Nat.choose_self] at h
      omega
  refine eq_fT (by exact_mod_cast ht) (by exact_mod_cast hm) (by exact_mod_cast hmn) ?_
  rw [binomR_natCast hmn.le, h]

private theorem isInvertible_of_apply_one_ne {f : ℝ →L[ℝ] ℝ} (h : f 1 ≠ 0) : f.IsInvertible := by
  have hf : ∀ x : ℝ, f x = x * f 1 := fun x => by
    simpa using f.map_smul x (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · refine ContinuousLinearMap.ext fun x => ?_
    change f ((f 1)⁻¹ * x) = x
    rw [hf ((f 1)⁻¹ * x)]
    field_simp
  · refine ContinuousLinearMap.ext fun x => ?_
    change (f 1)⁻¹ * f x = x
    rw [hf x]
    field_simp

/-- The equation `lb m n = log t` as a function on `ℝ × ℝ`. -/
private noncomputable def lbp (p : ℝ × ℝ) : ℝ := lb p.1 p.2

private theorem contDiffAt_lbp {k : WithTop ℕ∞} {m n : ℝ} (hm : 0 < m) (hmn : m < n) :
    ContDiffAt ℝ k lbp (m, n) := by
  have hL : ∀ x : ℝ, 0 < x → ∀ f : ℝ × ℝ → ℝ, ContDiffAt ℝ k f (m, n) → f (m, n) = x →
      ContDiffAt ℝ k (fun p => Real.log (Real.Gamma (f p))) (m, n) := fun x hx f hf hfx =>
    (contDiffAt_logGamma (by rw [hfx]; exact hx)).comp (m, n) hf
  have h1 := hL (n + 1) (by linarith) (fun p => p.2 + 1)
    (contDiffAt_snd.add contDiffAt_const) rfl
  have h2 := hL (m + 1) (by linarith) (fun p => p.1 + 1)
    (contDiffAt_fst.add contDiffAt_const) rfl
  have h3 := hL (n - m + 1) (by linarith) (fun p => p.2 - p.1 + 1)
    ((contDiffAt_snd.sub contDiffAt_fst).add contDiffAt_const) rfl
  exact (h1.sub h2).sub h3

private theorem isInvertible_fderiv_lbp {m n : ℝ} (hm : 0 < m) (hmn : m < n) :
    (fderiv ℝ lbp (m, n) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  have hG := contDiffAt_lbp (k := 1) hm hmn
  apply isInvertible_of_apply_one_ne
  have h1 : HasDerivAt (fun y : ℝ => lbp (m, y)) (fderiv ℝ lbp (m, n) (0, 1)) n := by
    have h0 : HasDerivAt (fun y : ℝ => (m, y)) ((0 : ℝ), (1 : ℝ)) n :=
      (hasDerivAt_const n m).prodMk (hasDerivAt_id n)
    exact (hG.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt n h0
  have h2 := hasDerivAt_lb hm hmn.le
  have h3 : fderiv ℝ lbp (m, n) (0, 1) = digammaR (n + 1) - digammaR (n - m + 1) :=
    h1.unique h2
  have h4 : digammaR (n - m + 1) < digammaR (n + 1) :=
    digammaR_strictMonoOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
      (by linarith)
  simp only [ContinuousLinearMap.comp_apply]
  rw [show (ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = (0, 1) from rfl, h3]
  linarith

private theorem contDiffAt_fT {k : WithTop ℕ∞} (hk : k ≠ 0) {t m : ℝ} (ht : 1 < t)
    (hm : 0 < m) : ContDiffAt ℝ k (fT t) m := by
  have hmn : m < fT t m := lt_fT ht hm
  have hG := contDiffAt_lbp (k := k) hm hmn
  have hinv := isInvertible_fderiv_lbp hm hmn
  have hψ : ContDiffAt ℝ k (hG.implicitFunction hk hinv) m := hG.contDiffAt_implicitFunction hk hinv
  have h0 : hG.implicitFunction hk hinv m = fT t m := hG.implicitFunction_apply_self hk hinv
  have hev := hG.eventually_apply_implicitFunction hk hinv
  have hlogt : lbp (m, fT t m) = Real.log t := by
    unfold lbp
    rw [← log_binomR hm hmn.le, binomR_fT ht hm]
  have h1 : ∀ᶠ x in 𝓝 m, x < hG.implicitFunction hk hinv x := by
    have hc : ContinuousAt (fun x => hG.implicitFunction hk hinv x - x) m :=
      hψ.continuousAt.sub continuousAt_id
    have : 0 < hG.implicitFunction hk hinv m - m := by rw [h0]; linarith
    filter_upwards [hc.eventually (lt_mem_nhds this)] with x hx
    linarith
  have h2 : ∀ᶠ x in 𝓝 m, 0 < x := lt_mem_nhds hm
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [hev, h1, h2] with x hx hx1 hx2
  refine (eq_fT ht hx2 hx1 ?_).symm
  have hpos := binomR_pos hx2 hx1.le
  have hlog := log_binomR hx2 hx1.le
  have : lb x (hG.implicitFunction hk hinv x) = Real.log t := by
    have := hx
    simp only [hlogt] at this
    exact this
  rw [this] at hlog
  exact Real.log_injOn_pos (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 (by linarith)) hlog

theorem contDiffOn_fT {t : ℝ} (ht : 1 < t) : ContDiffOn ℝ 2 (fT t) (Set.Ioi 0) :=
  fun m hm => (contDiffAt_fT (by norm_num) ht (Set.mem_Ioi.1 hm)).contDiffWithinAt

theorem contDiffOn_fT_infty {t : ℝ} (ht : 1 < t) : ContDiffOn ℝ ∞ (fT t) (Set.Ioi 0) :=
  fun m hm => (contDiffAt_fT (by simp) ht (Set.mem_Ioi.1 hm)).contDiffWithinAt

private theorem hasDerivAt_fT {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    HasDerivAt (fT t) (deriv (fT t) m) m :=
  ((contDiffAt_fT (k := 1) one_ne_zero ht hm).differentiableAt one_ne_zero).hasDerivAt

private theorem lb_fT {t x : ℝ} (ht : 1 < t) (hx : 0 < x) : lb x (fT t x) = Real.log t := by
  rw [← log_binomR hx (lt_fT ht hx).le, binomR_fT ht hx]

/-- Differentiating `log Γ(n+1) - log Γ(m+1) - log Γ(n-m+1) = log t` (equation (2.9)). -/
private theorem deriv_fT_eq {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    deriv (fT t) m * digammaR (fT t m + 1) - digammaR (m + 1) -
      (deriv (fT t) m - 1) * digammaR (fT t m - m + 1) = 0 := by
  have hn := lt_fT ht hm
  have hf := hasDerivAt_fT ht hm
  have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (fT t y + 1)))
      (digammaR (fT t m + 1) * deriv (fT t) m) m := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < fT t m + 1)).comp m (hf.add_const 1)
    exact this
  have h2 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (y + 1))) (digammaR (m + 1)) m := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < m + 1)).comp m
      ((hasDerivAt_id m).add_const 1)
    exact this.congr_deriv (mul_one _)
  have h3 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (fT t y - y + 1)))
      (digammaR (fT t m - m + 1) * (deriv (fT t) m - 1)) m := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < fT t m - m + 1)).comp m
      ((hf.sub (hasDerivAt_id m)).add_const 1)
    exact this
  have h4 := (h1.sub h2).sub h3
  have h5 : HasDerivAt (fun y : ℝ => lb y (fT t y)) 0 m := by
    refine (hasDerivAt_const m (Real.log t)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hm] with x hx
    exact lb_fT ht hx
  have h6 := h4.unique h5
  linarith

/-- (2.11): `f_t'(m) = (ψ(m+1) - ψ(n-m+1)) / (ψ(n+1) - ψ(n-m+1))` with `n = f_t(m)`. -/
theorem deriv_fT {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    deriv (fT t) m = (digammaR (m + 1) - digammaR (fT t m - m + 1)) /
      (digammaR (fT t m + 1) - digammaR (fT t m - m + 1)) := by
  have hn := lt_fT ht hm
  have hpos : digammaR (fT t m - m + 1) < digammaR (fT t m + 1) :=
    digammaR_strictMonoOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
      (by linarith)
  rw [eq_div_iff (sub_pos.2 hpos).ne']
  have := deriv_fT_eq ht hm
  linarith

/-- The second derivative of `f_t`: the identity obtained by differentiating (2.10) again. -/
theorem iteratedDeriv_two_fT {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    iteratedDeriv 2 (fT t) m =
      ((digammaR (fT t m + 1) - digammaR (fT t m - m + 1)) ^ 2 * trigammaR (m + 1) +
        (digammaR (fT t m + 1) - digammaR (m + 1)) ^ 2 * trigammaR (fT t m - m + 1) -
        (digammaR (fT t m - m + 1) - digammaR (m + 1)) ^ 2 * trigammaR (fT t m + 1)) /
        (digammaR (fT t m + 1) - digammaR (fT t m - m + 1)) ^ 3 := by
  have hn := lt_fT ht hm
  have hf := hasDerivAt_fT ht hm
  set f' := deriv (fT t) m with hf'
  have hpos : digammaR (fT t m - m + 1) < digammaR (fT t m + 1) :=
    digammaR_strictMonoOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
      (by linarith)
  have hD : 0 < digammaR (fT t m + 1) - digammaR (fT t m - m + 1) := sub_pos.2 hpos
  -- derivatives of the pieces
  have hA : HasDerivAt (fun y : ℝ => digammaR (fT t y - y + 1))
      (trigammaR (fT t m - m + 1) * (f' - 1)) m :=
    (hasDerivAt_digammaR (by linarith : 0 < fT t m - m + 1)).comp m
      ((hf.sub (hasDerivAt_id m)).add_const 1)
  have hB : HasDerivAt (fun y : ℝ => digammaR (y + 1)) (trigammaR (m + 1)) m := by
    have := (hasDerivAt_digammaR (by linarith : 0 < m + 1)).comp m
      ((hasDerivAt_id m).add_const 1)
    exact this.congr_deriv (mul_one _)
  have hC : HasDerivAt (fun y : ℝ => digammaR (fT t y + 1))
      (trigammaR (fT t m + 1) * f') m :=
    (hasDerivAt_digammaR (by linarith : 0 < fT t m + 1)).comp m (hf.add_const 1)
  have hNum := hB.fun_sub hA
  have hDen := hC.fun_sub hA
  have hq := hNum.fun_div hDen hD.ne'
  have heq : deriv (deriv (fT t)) m = deriv (fun y : ℝ =>
      (digammaR (y + 1) - digammaR (fT t y - y + 1)) /
        (digammaR (fT t y + 1) - digammaR (fT t y - y + 1))) m := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds hm] with x hx
    exact deriv_fT ht hx
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hq.deriv]
  have hf'eq := deriv_fT ht hm
  rw [← hf'] at hf'eq
  set a := digammaR (m + 1)
  set b := digammaR (fT t m - m + 1)
  set c := digammaR (fT t m + 1)
  set p := trigammaR (m + 1)
  set q := trigammaR (fT t m - m + 1)
  set r := trigammaR (fT t m + 1)
  have hcb : c - b ≠ 0 := hD.ne'
  have hf'' : f' * (c - b) = a - b := by rw [hf'eq]; field_simp
  field_simp
  have h2 : f' = (a - b) / (c - b) := hf'eq
  rw [h2]
  field_simp
  ring

/-- **Proposition 2.1** (MRSTT): for `t, m` large with `2m ≤ f_t(m)`,
`f_t(m) ≍ m t^{1/m}`, `-f_t'(m) ≍ (f_t(m) - 2m) log t / m²`,
`f_t''(m) ≍ f_t(m) (log t / m²)²`. -/
theorem fT_estimates : ∃ m₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t m : ℝ,
    m₀ ≤ m → m₀ ≤ t → 2 * m ≤ fT t m →
    (c * m * t ^ (1 / m) ≤ fT t m ∧ fT t m ≤ C * m * t ^ (1 / m)) ∧
    (c * (fT t m - 2 * m) * Real.log t / m ^ 2 ≤ -deriv (fT t) m ∧
      -deriv (fT t) m ≤ C * (fT t m - 2 * m) * Real.log t / m ^ 2) ∧
    (c * fT t m * (Real.log t / m ^ 2) ^ 2 ≤ iteratedDeriv 2 (fT t) m ∧
      iteratedDeriv 2 (fT t) m ≤ C * fT t m * (Real.log t / m ^ 2) ^ 2) := by
  obtain ⟨m₁, hm₁, c₁, C₁, hc₁, hC₁, h₁⟩ := core_size
  obtain ⟨m₂, hm₂, c₂, C₂, hc₂, hC₂, h₂⟩ := core_deriv
  obtain ⟨m₃, hm₃, c₃, C₃, hc₃, hC₃, h₃⟩ := core_second
  refine ⟨max (max m₁ m₂) (max m₃ 2), lt_max_of_lt_right (lt_max_of_lt_right (by norm_num)),
    min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), max C₁ (max C₂ C₃),
    lt_max_of_lt_left hC₁, fun t m hm ht hn => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : m₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have ht2 : 2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have ht1 : 1 < t := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le hm₁ hm1
  have hlb : Real.log (Real.Gamma (fT t m + 1)) - Real.log (Real.Gamma (m + 1)) -
      Real.log (Real.Gamma (fT t m - m + 1)) = Real.log t := lb_fT ht1 hm0
  have hlb' : Real.log (Real.Gamma (fT t m + 1)) - Real.log (Real.Gamma (fT t m - m + 1)) -
      Real.log (Real.Gamma (m + 1)) = Real.log t := by linarith
  obtain ⟨⟨hs1, hs2⟩, hL1, hL2, hL3⟩ := h₁ t m (fT t m) ht1 hm1 hn hlb'
  set n := fT t m with hn_def
  set L := Real.log t / m with hL
  have hLm : Real.log t / m ^ 2 = L / m := by rw [hL, div_div, sq]
  have hnn : 0 ≤ n := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hd1, hd2⟩ := h₂ m n L hm2 hn hL1 hL2 hL3
  obtain ⟨hs3, hs4⟩ := h₃ m n L hm3 hn hL1 hL2 hL3
  have hderiv : -deriv (fT t) m = (digammaR (n - m + 1) - digammaR (m + 1)) /
      (digammaR (n + 1) - digammaR (n - m + 1)) := by
    rw [deriv_fT ht1 hm0, ← hn_def, ← neg_div, neg_sub]
  have hX : 0 ≤ (n - 2 * m) * L / m := by
    have : 0 ≤ n - 2 * m := by linarith
    positivity
  have hXe : (n - 2 * m) * L / m = (n - 2 * m) * Real.log t / m ^ 2 := by
    rw [hL]; field_simp
  have hXe' : ∀ c : ℝ, c * (n - 2 * m) * Real.log t / m ^ 2 = c * ((n - 2 * m) * L / m) := by
    intro c
    rw [hXe]
    ring
  have hcmin1 : min c₁ (min c₂ c₃) ≤ c₁ := min_le_left _ _
  have hcmin2 : min c₁ (min c₂ c₃) ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcmin3 : min c₁ (min c₂ c₃) ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hCmax1 : C₁ ≤ max C₁ (max C₂ C₃) := le_max_left _ _
  have hCmax2 : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hCmax3 : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  have hP : 0 ≤ m * t ^ (1 / m) := by positivity
  have hY : 0 ≤ n * (L / m) ^ 2 := by positivity
  rw [iteratedDeriv_two_fT ht1 hm0, hLm]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc min c₁ (min c₂ c₃) * m * t ^ (1 / m) = min c₁ (min c₂ c₃) * (m * t ^ (1 / m)) := by ring
      _ ≤ c₁ * (m * t ^ (1 / m)) := mul_le_mul_of_nonneg_right hcmin1 hP
      _ = c₁ * m * t ^ (1 / m) := by ring
      _ ≤ n := hs1
  · calc n ≤ C₁ * m * t ^ (1 / m) := hs2
      _ = C₁ * (m * t ^ (1 / m)) := by ring
      _ ≤ max C₁ (max C₂ C₃) * (m * t ^ (1 / m)) := mul_le_mul_of_nonneg_right hCmax1 hP
      _ = _ := by ring
  · rw [hderiv, hXe']
    calc min c₁ (min c₂ c₃) * ((n - 2 * m) * L / m)
        ≤ c₂ * ((n - 2 * m) * L / m) := mul_le_mul_of_nonneg_right hcmin2 hX
      _ = c₂ * (n - 2 * m) * L / m := by ring
      _ ≤ _ := hd1
  · rw [hderiv, hXe']
    calc _ ≤ C₂ * (n - 2 * m) * L / m := hd2
      _ = C₂ * ((n - 2 * m) * L / m) := by ring
      _ ≤ max C₁ (max C₂ C₃) * ((n - 2 * m) * L / m) :=
          mul_le_mul_of_nonneg_right hCmax2 hX
  · calc min c₁ (min c₂ c₃) * n * (L / m) ^ 2
        = min c₁ (min c₂ c₃) * (n * (L / m) ^ 2) := by ring
      _ ≤ c₃ * (n * (L / m) ^ 2) := mul_le_mul_of_nonneg_right hcmin3 hY
      _ = c₃ * n * (L / m) ^ 2 := by ring
      _ ≤ _ := hs3
  · calc _ ≤ C₃ * n * (L / m) ^ 2 := hs4
      _ = C₃ * (n * (L / m) ^ 2) := by ring
      _ ≤ max C₁ (max C₂ C₃) * (n * (L / m) ^ 2) := mul_le_mul_of_nonneg_right hCmax3 hY
      _ = _ := by ring

end Singmaster
