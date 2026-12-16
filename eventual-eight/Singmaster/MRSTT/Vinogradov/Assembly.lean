-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Vinogradov.Pointwise
import Singmaster.MRSTT.Vinogradov.Reduction

/-!
# Vinogradov's estimate: assembly (IK Step VII)

From the pointwise bound `vino_pointwise`, the derivative hypotheses of Lemma 4.1 and the
bookkeeping of the exponents, derive `VinogradovPoly` from `VinoMVT`, `VinoHolder` and
`VinoDBound`.
-/

namespace Singmaster

open Finset
open scoped Real

theorem sum_Ioc_gap (A : ℝ) (n : ℕ) (J : ℕ) :
    ∑ h ∈ Ioc n (n + J), ((h : ℝ) - A) = J * (n + 1 - A) + J * (J - 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih]
    push_cast
    ring

/-- The integers `h` in `(A, 4A/3]` give `∑ (h - A) ≥ A² / 288`, for `A ≥ 4`. -/
theorem sum_gap_ge {A : ℝ} (hA : 4 ≤ A) :
    ⌊A⌋₊ + 1 ≤ ⌊4 * A / 3⌋₊ ∧
      A ^ 2 / 288 ≤ ∑ h ∈ Ioc ⌊A⌋₊ ⌊4 * A / 3⌋₊, ((h : ℝ) - A) := by
  have hA0 : 0 ≤ A := by linarith
  have hn1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0
  have hn2 : A < ⌊A⌋₊ + 1 := Nat.lt_floor_add_one A
  have hN1 : (⌊4 * A / 3⌋₊ : ℝ) ≤ 4 * A / 3 := Nat.floor_le (by linarith)
  have hN2 : 4 * A / 3 < ⌊4 * A / 3⌋₊ + 1 := Nat.lt_floor_add_one _
  have hn4 : (4 : ℝ) ≤ ⌊A⌋₊ := by
    have : (4 : ℕ) ≤ ⌊A⌋₊ := Nat.le_floor (by exact_mod_cast hA)
    exact_mod_cast this
  set n := ⌊A⌋₊ with hn
  set N := ⌊4 * A / 3⌋₊ with hN
  have hnN : n + 1 ≤ N := by
    have : (n : ℝ) + 1 ≤ N := by
      by_contra hcon
      have h5 : (N : ℝ) < n + 1 := not_le.1 hcon
      -- N + 1 > 4A/3 ≥ 4n/3 and N < n + 1 so N ≤ n, 4n/3 < n + 1, n < 3, contradiction
      have : (N : ℝ) + 1 ≤ n + 1 := by
        have : N ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h5)
        exact_mod_cast Nat.add_le_add_right this 1
      linarith
    exact_mod_cast this
  refine ⟨hnN, ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, N = n + J := ⟨N - n, by omega⟩
  rw [hJ, sum_Ioc_gap]
  have hJ1 : 1 ≤ J := by omega
  have hJR : (N : ℝ) = n + J := by rw [hJ]; push_cast; ring
  have hJlow : A / 3 - 1 < J := by
    have := hN2; rw [hJR] at this; linarith
  have hδ : 0 < (n : ℝ) + 1 - A := by linarith
  rcases Nat.lt_or_ge J 2 with hJ2 | hJ2
  · have hJe : J = 1 := by omega
    subst hJe
    have hup : A < 3 * (n + 2) / 4 := by
      have := hN2; rw [hJR] at this; push_cast at this; linarith
    have hAlt : A < 6 := by push_cast at hJlow; linarith
    have hhalf : 1 / 2 ≤ (n : ℝ) + 1 - A := by linarith
    push_cast
    nlinarith
  · have hJR2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
    have hAJ : A < 3 * (J + 1) := by linarith
    have h1 : (J : ℝ) * ((J : ℝ) - 1) / 2 ≤ J * (n + 1 - A) + J * (J - 1) / 2 := by
      have : 0 ≤ (J : ℝ) * (n + 1 - A) := by positivity
      linarith
    have h2 : A ^ 2 / 288 ≤ (J : ℝ) * ((J : ℝ) - 1) / 2 := by
      have : A ^ 2 ≤ 9 * ((J : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    exact h2.trans h1

theorem log_500_le : Real.log 500 ≤ 7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h77 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h77]
  have h2 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := by gcongr; linarith
  have h3 : (500 : ℝ) ≤ 2.7 ^ 7 := by norm_num
  linarith

theorem piece_loglog {A L Λ : ℝ} {k : ℕ} (hA : 4 ≤ A) (hk2 : (k : ℝ) ≤ 25 / 2 * A)
    (hL16 : 16 * 10 ^ 15 ≤ L) (hAL : A ≤ L) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 40 * k * L) :
    (k : ℝ) * Real.log Λ ≤ (1 / 10 ^ 4) * (A ^ 2 * L) := by
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.sqrt_eq_rpow]
    linarith [this, show L ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * L ^ ((1 : ℝ) / 2) by ring]
  have hΛ' : Λ ≤ 500 * L ^ 2 := by
    calc Λ ≤ 40 * k * L := hΛ
      _ ≤ 40 * (25 / 2 * A) * L := by gcongr
      _ = 500 * A * L := by ring
      _ ≤ 500 * L * L := by gcongr
      _ = 500 * L ^ 2 := by ring
  have hlogΛ : Real.log Λ ≤ 7 + 4 * Real.sqrt L := by
    have hΛpos : 0 < Λ := by linarith
    calc Real.log Λ ≤ Real.log (500 * L ^ 2) := Real.log_le_log hΛpos hΛ'
      _ = Real.log 500 + 2 * Real.log L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ 7 + 4 * Real.sqrt L := by linarith [log_500_le]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt L := ⟨_, rfl⟩
  rw [← hr] at hlogΛ
  have hr2 : r ^ 2 = L := by rw [hr]; exact Real.sq_sqrt hL0.le
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrbig : 10 ^ 8 ≤ r := by
    rw [hr]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num at hL16 ⊢
    linarith
  have h10 : 10 ^ 8 * r ≤ r * r := mul_le_mul_of_nonneg_right hrbig hr0
  have h11 : L = r * r := by rw [← hr2]; ring
  have h9 : 12.5 * (7 + 4 * r) ≤ 4 * L / 10 ^ 4 := by
    rw [h11]
    norm_num at h10 ⊢
    linarith
  have hkey : 12.5 * (7 + 4 * r) ≤ A * L / 10 ^ 4 :=
    h9.trans (by gcongr)
  calc (k : ℝ) * Real.log Λ ≤ (25 / 2 * A) * (7 + 4 * r) := by
        have : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
        gcongr
    _ = A * (12.5 * (7 + 4 * r)) := by ring
    _ ≤ A * (A * L / 10 ^ 4) := by gcongr
    _ = (1 / 10 ^ 4) * (A ^ 2 * L) := by ring

/-- The numerical core: all lower-order terms of the exponent are negligible against the
saving `L E ≥ A² L / 288`. -/
theorem num_core {A L lα C1 Cd ϑ Λ E : ℝ} {k : ℕ} (hA : 4 ≤ A) (hk1 : 10 * A ≤ k)
    (hk2 : (k : ℝ) ≤ 25 / 2 * A) (hC1 : 1 ≤ C1) (hCd : 0 < Cd)
    (hL : 10 ^ 15 * (1 + Real.log C1 + Real.log (3 + 2 * Cd)) * A ^ 2 ≤ L) (hlα0 : 0 ≤ lα)
    (hlα : lα * A ^ 2 ≤ L / 10 ^ 8) (hE : A ^ 2 / 288 ≤ E) (hϑ0 : 0 ≤ ϑ)
    (hϑ : ϑ ≤ 1 / 10 ^ 5) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 40 * k * L) :
    312 * (k : ℝ) ^ 3 * Real.log C1 + 2 * k * Real.log (13 * (k : ℝ) ^ 2) +
      L * (k * (k + 1)) * ϑ / 4 +
      k * (Real.log (3 + 2 * Cd) + k * Real.log 8 + k ^ 3 * lα + Real.log Λ) - L * E ≤
      -(A ^ 2 * L) / 500 := by
  set M : ℝ := 1 + Real.log C1 + Real.log (3 + 2 * Cd) with hMdef
  have hlC1 : 0 ≤ Real.log C1 := Real.log_nonneg hC1
  have hlCd : 0 ≤ Real.log (3 + 2 * Cd) := Real.log_nonneg (by linarith)
  have hM1 : 1 ≤ M := by rw [hMdef]; linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hA0 : 0 < A := by linarith
  have hL16 : 16 * 10 ^ 15 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hAL : 4 * 10 ^ 15 * A ≤ L := by nlinarith
  have hAL' : A ≤ L / (4 * 10 ^ 15) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hAM : A * M ≤ L / (4 * 10 ^ 15) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hu : 0 ≤ A ^ 2 * L := by positivity
  have hk3 : (k : ℝ) ^ 3 ≤ (25 / 2 * A) ^ 3 := pow_le_pow_left₀ hk0 hk2 3
  have hk4 : (k : ℝ) ^ 4 ≤ (25 / 2 * A) ^ 4 := pow_le_pow_left₀ hk0 hk2 4
  -- piece 1
  have h1 : 312 * (k : ℝ) ^ 3 * Real.log C1 ≤ 609375 * (A ^ 2 * (L / (4 * 10 ^ 15))) := by
    have h2 : Real.log C1 ≤ M := by rw [hMdef]; linarith
    calc 312 * (k : ℝ) ^ 3 * Real.log C1 ≤ 312 * (25 / 2 * A) ^ 3 * M := by gcongr
      _ = 609375 * (A ^ 2 * (A * M)) := by ring
      _ ≤ _ := by gcongr
  -- piece 2
  have h2 : 2 * (k : ℝ) * Real.log (13 * (k : ℝ) ^ 2) ≤
      50782 * (A ^ 2 * (L / (4 * 10 ^ 15))) := by
    have hl : Real.log (13 * (k : ℝ) ^ 2) ≤ 13 * (k : ℝ) ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 13 * (k : ℝ) ^ 2 by
        have : (0 : ℝ) < k := by linarith
        positivity)
      linarith
    calc 2 * (k : ℝ) * Real.log (13 * (k : ℝ) ^ 2) ≤ 2 * (k : ℝ) * (13 * (k : ℝ) ^ 2) := by
          gcongr
      _ = 26 * (k : ℝ) ^ 3 := by ring
      _ ≤ 26 * (25 / 2 * A) ^ 3 := by gcongr
      _ = 50781.25 * (A ^ 2 * A) := by ring
      _ ≤ 50782 * (A ^ 2 * A) := by gcongr; norm_num
      _ ≤ _ := by gcongr
  -- piece 3
  have h3 : L * (k * (k + 1)) * ϑ / 4 ≤ 313 / 4 * (A ^ 2 * L) / 10 ^ 5 := by
    have hk3' : (k : ℝ) * (k + 1) ≤ 313 * A ^ 2 := by nlinarith
    calc L * (k * (k + 1)) * ϑ / 4 ≤ L * (313 * A ^ 2) * (1 / 10 ^ 5) / 4 := by gcongr
      _ = 313 / 4 * (A ^ 2 * L) / 10 ^ 5 := by ring
  -- piece 4
  have h4 : (k : ℝ) * Real.log (3 + 2 * Cd) ≤ 13 * (L / (4 * 10 ^ 15)) := by
    have : Real.log (3 + 2 * Cd) ≤ M := by rw [hMdef]; linarith
    calc (k : ℝ) * Real.log (3 + 2 * Cd) ≤ (25 / 2 * A) * M := by gcongr
      _ ≤ 13 * (A * M) := by nlinarith
      _ ≤ _ := by gcongr
  have h4' : 13 * (L / (4 * 10 ^ 15)) ≤ (A ^ 2 * L) / 10 ^ 5 := by
    have hA2 : (16 : ℝ) ≤ A ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hA2 hL0.le
    linarith
  -- piece 5
  have h5 : (k : ℝ) * ((k : ℝ) * Real.log 8) ≤ (A ^ 2 * L) / 10 ^ 5 := by
    have hl8 : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [this]
      have := Real.log_two_lt_d9
      linarith
    have hk2' : (k : ℝ) * k ≤ (25 / 2 * A) * (25 / 2 * A) := by gcongr
    have h6 : 469 * A ^ 2 * 10 ^ 5 ≤ A ^ 2 * L := by
      have h469 : 469 * 10 ^ 5 ≤ L := by linarith
      have := mul_le_mul_of_nonneg_left h469 (sq_nonneg A)
      linarith
    calc (k : ℝ) * ((k : ℝ) * Real.log 8) ≤ (k : ℝ) * ((k : ℝ) * 3) := by gcongr
      _ = 3 * ((k : ℝ) * k) := by ring
      _ ≤ 3 * ((25 / 2 * A) * (25 / 2 * A)) := by gcongr
      _ = 468.75 * A ^ 2 := by ring
      _ ≤ (A ^ 2 * L) / 10 ^ 5 := by linarith
  -- piece 6
  have h6 : (k : ℝ) * ((k : ℝ) ^ 3 * lα) ≤ 24415 * (A ^ 2 * (L / 10 ^ 8)) := by
    calc (k : ℝ) * ((k : ℝ) ^ 3 * lα) = (k : ℝ) ^ 4 * lα := by ring
      _ ≤ (25 / 2 * A) ^ 4 * lα := by gcongr
      _ = 24414.0625 * (A ^ 2 * (lα * A ^ 2)) := by ring
      _ ≤ 24415 * (A ^ 2 * (lα * A ^ 2)) := by
          have : 0 ≤ A ^ 2 * (lα * A ^ 2) := by positivity
          linarith
      _ ≤ _ := by gcongr
  have h7 := piece_loglog hA hk2 hL16 (by linarith) hΛ1 hΛ
  have hLE : L * (A ^ 2 / 288) ≤ L * E := by gcongr
  linarith [h1, h2, h3, h4, h4', h5, h6, h7, hLE]

/-- The size of a good coefficient: for `A < h ≤ 4A/3`, `|α_h| ≍ F X^(-h)` is both small and
not too small against `P^(-2h)` (IK (8.88), (8.89)). Here `X = exp L`, `F = exp (A L)`,
`α = exp lα`, and `q = |α_h|`, `n ∈ [X, 2X]`, `V ≥ X^(1/4) / 2`. -/
theorem hg_bound {L A lα n q V : ℝ} {h : ℕ} (hL : 0 < L) (hh2 : (h : ℝ) ≤ 4 / 3 * A)
    (hn1 : Real.exp L ≤ n) (hn2 : n ≤ 2 * Real.exp L) (hV : Real.exp (L / 4) / 2 ≤ V)
    (hlow : Real.exp (-(h : ℝ) ^ 3 * lα) * Real.exp (A * L) ≤ n ^ h * q)
    (hupp : n ^ h * q ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L)) :
    0 < q ∧ q + q⁻¹ * (V ^ (2 * h))⁻¹ ≤
      2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
  have hn0 : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hn1
  have hnh : 0 < n ^ h := pow_pos hn0 h
  have hEL : (Real.exp L) ^ h = Real.exp (h * L) := by rw [← Real.exp_nat_mul]
  have hq : 0 < q := by
    have : 0 < n ^ h * q := lt_of_lt_of_le (by positivity) hlow
    exact pos_of_mul_pos_right this hnh.le
  have hnhge : Real.exp (h * L) ≤ n ^ h := by
    rw [← hEL]; exact pow_le_pow_left₀ (Real.exp_pos _).le hn1 h
  have hnhle : n ^ h ≤ 2 ^ h * Real.exp (h * L) := by
    rw [← hEL, ← mul_pow]; exact pow_le_pow_left₀ hn0.le hn2 h
  have hqup : q ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
    have h1 : q * Real.exp (h * L) ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L) := by
      calc q * Real.exp (h * L) ≤ q * n ^ h := by gcongr
        _ = n ^ h * q := by ring
        _ ≤ _ := hupp
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hqinv : q⁻¹ ≤ n ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹ := by
    have h1 : Real.exp (-(h : ℝ) ^ 3 * lα) = (Real.exp ((h : ℝ) ^ 3 * lα))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h1] at hlow
    have hE1 := Real.exp_pos ((h : ℝ) ^ 3 * lα)
    have hE2 := Real.exp_pos (A * L)
    rw [inv_le_iff_one_le_mul₀' hq]
    have h2 := mul_le_mul_of_nonneg_right hlow
      (by positivity : 0 ≤ Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹)
    calc (1 : ℝ) = (Real.exp ((h : ℝ) ^ 3 * lα))⁻¹ * Real.exp (A * L) *
          (Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) := by field_simp
      _ ≤ n ^ h * q * (Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) := h2
      _ = q * (n ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) := by ring
  have hVh : Real.exp (h * L / 2) / 4 ^ h ≤ V ^ (2 * h) := by
    have h1 : (Real.exp (L / 4) / 2) ^ (2 * h) ≤ V ^ (2 * h) :=
      pow_le_pow_left₀ (by positivity) hV _
    have h2 : (Real.exp (L / 4) / 2) ^ (2 * h) = Real.exp (h * L / 2) / 4 ^ h := by
      rw [div_pow, ← Real.exp_nat_mul, pow_mul]
      congr 1
      · congr 1; push_cast; ring
      · norm_num
    rwa [h2] at h1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hVinv : (V ^ (2 * h))⁻¹ ≤ 4 ^ h * Real.exp (-(h * L / 2)) := by
    have hpos : 0 < Real.exp (h * L / 2) / 4 ^ h := by positivity
    calc (V ^ (2 * h))⁻¹ ≤ (Real.exp (h * L / 2) / 4 ^ h)⁻¹ := inv_anti₀ hpos hVh
      _ = 4 ^ h * Real.exp (-(h * L / 2)) := by rw [inv_div, Real.exp_neg]; field_simp
  have hsecond : q⁻¹ * (V ^ (2 * h))⁻¹ ≤
      8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
    have hE := Real.exp_pos ((h : ℝ) ^ 3 * lα)
    have h1 : q⁻¹ * (V ^ (2 * h))⁻¹ ≤
        (2 ^ h * Real.exp (h * L) * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) *
          (4 ^ h * Real.exp (-(h * L / 2))) := by
      have hq1 : q⁻¹ ≤ 2 ^ h * Real.exp (h * L) * Real.exp ((h : ℝ) ^ 3 * lα) *
          (Real.exp (A * L))⁻¹ := by
        refine hqinv.trans ?_
        gcongr
      gcongr
    have h2 : (2 ^ h * Real.exp (h * L) * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) *
          (4 ^ h * Real.exp (-(h * L / 2))) =
        8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (h * L / 2 - A * L) := by
      have : (8 : ℝ) ^ h = 2 ^ h * 4 ^ h := by rw [← mul_pow]; norm_num
      rw [this, show h * L / 2 - A * L = h * L + -(A * L) + -(h * L / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg (A * L)]
      ring
    have h3 : Real.exp (h * L / 2 - A * L) ≤ Real.exp (A * L - h * L) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc q⁻¹ * (V ^ (2 * h))⁻¹ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := by gcongr
  refine ⟨hq, ?_⟩
  have h8 : (1 : ℝ) ≤ 8 ^ h := one_le_pow₀ (by norm_num)
  have hE := Real.exp_pos ((h : ℝ) ^ 3 * lα)
  have hE2 := Real.exp_pos (A * L - h * L)
  calc q + q⁻¹ * (V ^ (2 * h))⁻¹ ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) +
        8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := add_le_add hqup hsecond
    _ ≤ 2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
        have : 0 ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by positivity
        nlinarith

theorem exp_24_le : Real.exp 24 ≤ 3 * 10 ^ 10 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 24 = Real.exp 1 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : Real.exp 1 ^ 24 ≤ (2.7182818286 : ℝ) ^ 24 := by
    gcongr
  have h4 : (2.7182818286 : ℝ) ^ 24 ≤ 3 * 10 ^ 10 := by norm_num
  linarith

theorem exp_neg_12_le : Real.exp (-12) ≤ 1 / 10 ^ 5 := by
  rw [Real.exp_neg]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := by gcongr; linarith
  have h4 : (10 : ℝ) ^ 5 ≤ 2.7 ^ 12 := by norm_num
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [h2]
  linarith

/-- `ϑ = (1 - 1/k)^(12 k) ≤ 10^-5`. -/
theorem theta_le {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ 1 / 10 ^ 5 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  calc (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ Real.exp (-(1 / (k : ℝ))) ^ (12 * k) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-12) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
    _ ≤ 1 / 10 ^ 5 := exp_neg_12_le

/-- `(1 - 1/k)^(-12k) ≤ e^24`. -/
theorem theta_inv_le {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ)) ≤ Real.exp 24 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h0 : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hinv : (1 - 1 / (k : ℝ))⁻¹ ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    have h1 : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
      field_simp; ring
    rw [h1]
    have := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
    linarith
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  calc ((1 - 1 / (k : ℝ))⁻¹) ^ (12 * k) ≤ Real.exp (1 / ((k : ℝ) - 1)) ^ (12 * k) :=
        pow_le_pow_left₀ (by positivity) hinv _
    _ = Real.exp (12 * k / ((k : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp 24 := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hk1]
        nlinarith

/-- The size condition of the mean value theorem holds for `k = 10 ⌈A⌉`, `m = 12 k`. -/
theorem threshold_le {k : ℕ} {C₂ A L V : ℝ} (hk : 2 ≤ k) (hk2 : (k : ℝ) ≤ 25 / 2 * A)
    (hC₂ : 1 ≤ C₂) (hLA : 10 ^ 15 * C₂ * A ^ 2 ≤ L) (hV : Real.exp (L / 8) ≤ V) :
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ))) ≤ V := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hθ := theta_inv_le hk
  have hy : C₂ * k * (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ)) ≤ C₂ * k * (3 * 10 ^ 10) := by
    have := hθ.trans exp_24_le
    gcongr
  have hA0 : 0 ≤ A := by
    by_contra h
    have : (k : ℝ) ≤ 25 / 2 * A := hk2
    nlinarith
  calc (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ))) ≤
        (k : ℝ) ^ (C₂ * k * (3 * 10 ^ 10)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hy
    _ = Real.exp (C₂ * k * (3 * 10 ^ 10) * Real.log k) := by
        rw [Real.rpow_def_of_pos hk0]; ring_nf
    _ ≤ Real.exp (L / 8) := by
        refine Real.exp_le_exp.2 ?_
        have hlog : Real.log k ≤ k := by
          have := Real.log_le_sub_one_of_pos hk0
          linarith
        have h1 : C₂ * k * (3 * 10 ^ 10) * Real.log k ≤ C₂ * k * (3 * 10 ^ 10) * k := by
          gcongr
        have h2 : (k : ℝ) * k ≤ (25 / 2 * A) * (25 / 2 * A) := by gcongr
        have h3 : C₂ * (k * k) * (3 * 10 ^ 10) ≤ C₂ * ((25 / 2 * A) * (25 / 2 * A)) *
            (3 * 10 ^ 10) := by gcongr
        have h4 : C₂ * ((25 / 2 * A) * (25 / 2 * A)) * (3 * 10 ^ 10) ≤ L / 8 := by
          have : 8 * (C₂ * ((25 / 2 * A) * (25 / 2 * A)) * (3 * 10 ^ 10)) ≤
              10 ^ 15 * C₂ * A ^ 2 := by
            have hp : 0 ≤ C₂ * A ^ 2 := by positivity
            nlinarith
          linarith
        nlinarith
    _ ≤ V := hV

theorem prod_G_le {k : ℕ} (I : Finset ℕ) (hI : I ⊆ Icc 1 k) (G : ℕ → ℝ) {Γ L A : ℝ}
    (hG0 : ∀ h ∈ Icc 1 k, 0 ≤ G h)
    (hG : ∀ h ∈ Icc 1 k, G h ≤ Γ * Real.exp (-(L * (if h ∈ I then (h : ℝ) - A else 0)))) :
    ∏ h ∈ Icc 1 k, G h ≤ Γ ^ k * Real.exp (-(L * ∑ h ∈ I, ((h : ℝ) - A))) := by
  calc ∏ h ∈ Icc 1 k, G h ≤ ∏ h ∈ Icc 1 k,
        (Γ * Real.exp (-(L * (if h ∈ I then (h : ℝ) - A else 0)))) :=
        Finset.prod_le_prod₀ hG0 hG
    _ = Γ ^ k * Real.exp (-(L * ∑ h ∈ I, ((h : ℝ) - A))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
          ← Real.exp_sum]
        congr 2
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
          Finset.inter_eq_right.2 hI]

theorem cast_ell (k V h : ℕ) :
    ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ) = 13 * (k : ℝ) ^ 2 * (V : ℝ) ^ h := by
  push_cast; ring

theorem lambda_bounds {L : ℝ} {k V : ℕ} (hL16 : 16 * 10 ^ 15 ≤ L) (hkR : 2 ≤ (k : ℝ))
    (hV1 : (1 : ℝ) ≤ V) (hV2 : (V : ℝ) ≤ Real.exp (L / 4)) :
    1 ≤ Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) ∧
      Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) ≤ 40 * k * L := by
  have hVR : (0 : ℝ) < V := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogV : Real.log V ≤ L / 4 := by
    rw [Real.log_le_iff_le_exp hVR]; exact hV2
  have hlogV0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hΛ' : Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) =
      Real.log 39 + 2 * Real.log k + k * Real.log V := by
    rw [cast_ell, show 3 * (13 * (k : ℝ) ^ 2 * (V : ℝ) ^ k) = 39 * (k : ℝ) ^ 2 * (V : ℝ) ^ k by
      ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hΛ']
  constructor
  · have h39 : 1 ≤ Real.log 39 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    have : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    have : 0 ≤ (k : ℝ) * Real.log V := by positivity
    linarith
  · have h1 : Real.log 39 ≤ 38 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 39 by norm_num); linarith
    have h2 : Real.log k ≤ k := by
      have := Real.log_le_sub_one_of_pos hkpos; linarith
    have h3 : (k : ℝ) * Real.log V ≤ k * (L / 4) := by gcongr
    have h4 : (38 : ℝ) ≤ k * L := by nlinarith
    have h5 : (k : ℝ) ≤ k * L := by nlinarith
    nlinarith

theorem log_cast_nonneg {k V : ℕ} (h : ℕ) (hV : 1 ≤ V) (hk : 1 ≤ k) :
    0 ≤ Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) := by
  refine Real.log_nonneg ?_
  rw [cast_ell]
  have h0 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have h1 : (1 : ℝ) ≤ (V : ℝ) ^ h := one_le_pow₀ h0
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- The bound for the factor of an index `h` of the good set. -/
theorem G_term_bound {C_D lα L A Λ Γ : ℝ} {k V h : ℕ} (hCD : 0 < C_D) (hlα0 : 0 ≤ lα)
    (hV : 1 ≤ V) (hk : 1 ≤ k) (hh : h ≤ k)
    (hΛdef : Λ = Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)))
    (hΓ : 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ ≤ Γ) :
    C_D * (2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L)) *
        Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) ≤
      Γ * Real.exp (-(L * ((h : ℝ) - A))) := by
  have hhk : (h : ℝ) ≤ k := by exact_mod_cast hh
  have h8 : (8 : ℝ) ^ h ≤ 8 ^ k := pow_le_pow_right₀ (by norm_num) hh
  have hexph : Real.exp ((h : ℝ) ^ 3 * lα) ≤ Real.exp ((k : ℝ) ^ 3 * lα) := by
    refine Real.exp_le_exp.2 ?_
    have : (h : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hhk 3
    exact mul_le_mul_of_nonneg_right this hlα0
  have hlogle : Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) ≤ Λ := by
    rw [hΛdef]
    have hpos : (0 : ℝ) < 3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ) := by
      rw [cast_ell]
      have : (0 : ℝ) < V := by exact_mod_cast hV
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    refine Real.log_le_log hpos ?_
    have h1 : V ^ h ≤ V ^ k := Nat.pow_le_pow_right hV hh
    have h2 : k * (k + 12 * k) * V ^ h ≤ k * (k + 12 * k) * V ^ k := Nat.mul_le_mul_left _ h1
    have h3 : ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ) ≤ ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hE : Real.exp (A * L - h * L) = Real.exp (-(L * ((h : ℝ) - A))) := by
    congr 1; ring
  have h0 : 0 ≤ Real.exp (-(L * ((h : ℝ) - A))) := (Real.exp_pos _).le
  have hgle : 2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) ≤
      2 * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Real.exp (-(L * ((h : ℝ) - A))) := by
    rw [hE]
    gcongr
  have hlog0 := log_cast_nonneg (k := k) h hV hk
  calc C_D * (2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L)) *
        Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ))
      ≤ C_D * (2 * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Real.exp (-(L * ((h : ℝ) - A)))) * Λ := by
        gcongr
    _ = (2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ) *
        Real.exp (-(L * ((h : ℝ) - A))) := by ring
    _ ≤ Γ * Real.exp (-(L * ((h : ℝ) - A))) := by gcongr

/-- Assembling the right-hand side of `vino_pointwise` into an exponential. -/
theorem rhs_bound {C₁ Γ ϑ L E G : ℝ} {k V : ℕ} (hC₁ : 1 ≤ C₁) (hΓ : 0 < Γ) (hk : 1 ≤ k)
    (hV1 : 1 ≤ V) (hVle : (V : ℝ) ≤ Real.exp (L / 4)) (hϑ0 : 0 ≤ ϑ) (hG0 : 0 ≤ G)
    (hG : G ≤ Γ ^ k * Real.exp (-(L * E))) :
    C₁ ^ (2 * (k * (k + 12 * k)) * (12 * k)) * ((k * (k + 12 * k) : ℕ) : ℝ) ^ (2 * k) *
        (V : ℝ) ^ ((4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) + k * (k + 1) * ϑ) * G ≤
      ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) *
        Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁ + 2 * k * Real.log (13 * (k : ℝ) ^ 2) +
          L * (k * (k + 1)) * ϑ / 4 + k * Real.log Γ - L * E) := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hC0 : 0 < C₁ := by linarith
  have hℓ : ((k * (k + 12 * k) : ℕ) : ℝ) = 13 * (k : ℝ) ^ 2 := by push_cast; ring
  -- the four factors
  have e1 : C₁ ^ (2 * (k * (k + 12 * k)) * (12 * k)) =
      Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) := by
    conv_lhs => rw [← Real.exp_log hC0]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : ((k * (k + 12 * k) : ℕ) : ℝ) ^ (2 * k) =
      Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) := by
    rw [hℓ]
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 13 * (k : ℝ) ^ 2 by positivity)]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e3 : (V : ℝ) ^ ((4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) + k * (k + 1) * ϑ) ≤
      ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) * Real.exp (L * (k * (k + 1)) * ϑ / 4) := by
    rw [Real.rpow_add hV0]
    have h1 : (V : ℝ) ^ (4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) =
        ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) := by
      have hexp : (4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) =
          ((2 * (2 * (k * (k + 12 * k)) ^ 2) : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul]
    have h2 : (V : ℝ) ^ ((k : ℝ) * (k + 1) * ϑ) ≤ Real.exp (L * (k * (k + 1)) * ϑ / 4) := by
      calc (V : ℝ) ^ ((k : ℝ) * (k + 1) * ϑ) ≤ (Real.exp (L / 4)) ^ ((k : ℝ) * (k + 1) * ϑ) :=
            Real.rpow_le_rpow hV0.le hVle (by positivity)
        _ = Real.exp (L * (k * (k + 1)) * ϑ / 4) := by
            rw [← Real.exp_mul]; congr 1; ring
    rw [h1]
    gcongr
  have e4 : Γ ^ k = Real.exp (k * Real.log Γ) := by
    conv_lhs => rw [← Real.exp_log hΓ]
    rw [← Real.exp_nat_mul]
  have hE4 : G ≤ Real.exp (k * Real.log Γ - L * E) := by
    refine hG.trans (le_of_eq ?_)
    rw [e4, ← Real.exp_add]; congr 1
  have hpos1 : 0 < Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) := Real.exp_pos _
  have hpos3 : 0 < ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) := by positivity
  calc C₁ ^ (2 * (k * (k + 12 * k)) * (12 * k)) * ((k * (k + 12 * k) : ℕ) : ℝ) ^ (2 * k) *
        (V : ℝ) ^ ((4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) + k * (k + 1) * ϑ) * G
      ≤ Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) *
        Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) *
        (((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) * Real.exp (L * (k * (k + 1)) * ϑ / 4)) *
        Real.exp (k * Real.log Γ - L * E) := by
        rw [e1, e2]
        gcongr
    _ = ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) *
        (Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) *
          Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) *
          Real.exp (L * (k * (k + 1)) * ϑ / 4) * Real.exp (k * Real.log Γ - L * E)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

theorem logGamma_le {C_D lα Λ Γ : ℝ} {k : ℕ} (hCD : 0 < C_D) (hlα0 : 0 ≤ lα) (hΛ1 : 1 ≤ Λ)
    (hΓ : Γ = 3 + 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ) :
    Real.log Γ ≤ Real.log (3 + 2 * C_D) + k * Real.log 8 + (k : ℝ) ^ 3 * lα + Real.log Λ := by
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  have hexp1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) ^ 3 * lα) := Real.one_le_exp (by positivity)
  have hΓpos : 0 < Γ := by rw [hΓ]; positivity
  have hle : Γ ≤ (3 + 2 * C_D) * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ := by
    rw [hΓ]
    have h1 : 1 ≤ 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ := by
      have := one_le_mul_of_one_le_of_one_le h8 hexp1
      exact one_le_mul_of_one_le_of_one_le this hΛ1
    nlinarith
  calc Real.log Γ ≤ Real.log ((3 + 2 * C_D) * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ) :=
        Real.log_le_log hΓpos hle
    _ = Real.log (3 + 2 * C_D) + k * Real.log 8 + (k : ℝ) ^ 3 * lα + Real.log Λ := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]

theorem root_const {A L : ℝ} {k : ℕ} (hA : 4 ≤ A) (hkA2 : (k : ℝ) ≤ 25 / 2 * A) (hL0 : 0 < L) :
    ((2 * (k * (k + 12 * k)) ^ 2 : ℕ) : ℝ) * (1 / 10 ^ 10 * (L / A ^ 2)) ≤ A ^ 2 * L / 500 := by
  have hA0 : 0 < A := by linarith
  have hkpos : (0 : ℝ) ≤ k := by positivity
  have h1 : ((2 * (k * (k + 12 * k)) ^ 2 : ℕ) : ℝ) = 338 * (k : ℝ) ^ 4 := by push_cast; ring
  have hk4 : (k : ℝ) ^ 4 ≤ (25 / 2 * A) ^ 4 := pow_le_pow_left₀ hkpos hkA2 4
  rw [h1]
  have hA2 : 0 < A ^ 2 := by positivity
  have hu : 0 ≤ A ^ 2 * L := by positivity
  calc 338 * (k : ℝ) ^ 4 * (1 / 10 ^ 10 * (L / A ^ 2)) ≤
        338 * (25 / 2 * A) ^ 4 * (1 / 10 ^ 10 * (L / A ^ 2)) := by gcongr
    _ = 338 * 24414.0625 / 10 ^ 10 * (A ^ 2 * L) := by field_simp; ring
    _ ≤ A ^ 2 * L / 500 := by linarith

theorem finish_root {s V T A L : ℝ} {N : ℕ} (hs : 0 ≤ s) (hV : 0 ≤ V) (hNpos : N ≠ 0)
    (hN : s ^ N ≤ V ^ N * Real.exp T) (hT : T ≤ -(A ^ 2 * L) / 500)
    (hNc : (N : ℝ) * (1 / 10 ^ 10 * (L / A ^ 2)) ≤ A ^ 2 * L / 500) :
    s ≤ V * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
  have hfin : s ^ N ≤ (V * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) ^ N := by
    rw [mul_pow, ← Real.exp_nat_mul]
    refine hN.trans ?_
    gcongr
    have : -(A ^ 2 * L) / 500 ≤ -((N : ℝ) * (1 / 10 ^ 10 * (L / A ^ 2))) := by linarith
    calc T ≤ -(A ^ 2 * L) / 500 := hT
      _ ≤ _ := this
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hs (by positivity) hNpos).1 hfin

/-- **The nontrivial regime** (IK Step VII, with `k = 10 ⌈A⌉`, `m = 12 k`, `ℓ = k (k + m)`):
`X = exp L`, `F = exp (A L)`, `α = exp lα`, the coefficients `αf h` of the polynomial satisfy
`α^(-h³) F ≤ n^h |αf h| ≤ α^(h³) F` for `h ≤ k`, `P = V ≈ X^(1/4)`, and `L ≥ K₀ A²`. -/
theorem nontrivial_core {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hM : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hD : DBoundWith C_D) {L A lα n : ℝ} (V : ℕ)
    (αf : ℕ → ℝ) (hA : 4 ≤ A) (hlα0 : 0 ≤ lα) (hlα : lα * A ^ 2 ≤ L / 10 ^ 8)
    (hL : 10 ^ 15 * (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂) * A ^ 2 ≤ L)
    (hn1 : Real.exp L ≤ n) (hn2 : n ≤ 2 * Real.exp L) (hV1 : Real.exp (L / 4) / 2 ≤ V)
    (hV2 : (V : ℝ) ≤ Real.exp (L / 4))
    (hcoef : ∀ h : ℕ, 1 ≤ h → h ≤ 10 * ⌈A⌉₊ →
      Real.exp (-(h : ℝ) ^ 3 * lα) * Real.exp (A * L) ≤ n ^ h * |αf h| ∧
        n ^ h * |αf h| ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L)) :
    ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (∑ j ∈ range (10 * ⌈A⌉₊ + 1), αf j * ((x * y : ℕ) : ℝ) ^ j)‖ ≤
      (V : ℝ) ^ 2 * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
  have hA0 : 0 < A := by linarith
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogD : 0 ≤ Real.log (3 + 2 * C_D) := Real.log_nonneg (by linarith)
  have hL16 : 16 * 10 ^ 15 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 10 * ⌈A⌉₊ := ⟨_, rfl⟩
  rw [← hk] at hcoef ⊢
  have hkA1 : 10 * A ≤ k := by
    rw [hk]; push_cast; have := Nat.le_ceil A; linarith
  have hkA2 : (k : ℝ) ≤ 25 / 2 * A := by
    rw [hk]; push_cast; have := Nat.ceil_lt_add_one hA0.le; linarith
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hV8 : Real.exp (L / 8) ≤ V := by
    refine le_trans ?_ hV1
    have h1 : Real.exp (L / 4) = Real.exp (L / 8) * Real.exp (L / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (2 : ℝ) ≤ Real.exp (L / 8) := by
      have := Real.add_one_le_exp (L / 8); linarith
    rw [h1]; nlinarith [Real.exp_pos (L / 8)]
  have hV1' : (1 : ℝ) ≤ V := by
    have h1 : (1 : ℝ) ≤ Real.exp (L / 8) := Real.one_le_exp (by linarith)
    linarith
  have hVpos : 1 ≤ V := by exact_mod_cast hV1'
  have hP := threshold_le (C₂ := C₂) (A := A) (L := L) (V := V) hk2 hkA2 hC₂
    (by
      have : 10 ^ 15 * C₂ * A ^ 2 ≤ 10 ^ 15 * (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂) *
          A ^ 2 := by gcongr; linarith
      linarith) hV8
  -- the set of good indices
  set I : Finset ℕ := Ioc ⌊A⌋₊ ⌊4 * A / 3⌋₊ with hI
  have hIk : ∀ h ∈ I, 1 ≤ h ∧ h ≤ k ∧ (h : ℝ) ≤ 4 / 3 * A := by
    intro h hh
    rw [hI, Finset.mem_Ioc] at hh
    have h1 : (h : ℝ) ≤ 4 * A / 3 := le_trans (by exact_mod_cast hh.2) (Nat.floor_le (by linarith))
    refine ⟨by omega, ?_, by linarith⟩
    have : (h : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hIsub : I ⊆ Icc 1 k := fun h hh => by
    obtain ⟨h1, h2, -⟩ := hIk h hh
    exact Finset.mem_Icc.2 ⟨h1, h2⟩
  have hexpL : ∀ h : ℕ, (Real.exp L) ^ h = Real.exp (h * L) := fun h => by
    rw [← Real.exp_nat_mul]
  let g : ℕ → ℝ := fun h => 2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L)
  have hg : ∀ h ∈ I, αf h ≠ 0 ∧ |αf h| + |αf h|⁻¹ * ((V : ℝ) ^ (2 * h))⁻¹ ≤ g h := by
    intro h hh
    obtain ⟨h1, h2, h3⟩ := hIk h hh
    obtain ⟨hlow, hupp⟩ := hcoef h h1 (hk ▸ h2)
    obtain ⟨hq, hq2⟩ := hg_bound hL0 h3 hn1 hn2 hV1 hlow hupp
    exact ⟨abs_pos.1 hq, hq2⟩
  have hVR : (0 : ℝ) < V := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hkL : (k : ℝ) ≤ L := by
    have : A ≤ L / (4 * 10 ^ 15) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  obtain ⟨hΛ1, hΛ2⟩ := lambda_bounds (k := k) (V := V) hL16 hkR hV1' hV2
  set Λ : ℝ := Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) with hΛ
  set Γ : ℝ := 3 + 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ with hΓ
  have hΓ3 : 3 ≤ Γ := by
    have : 0 ≤ 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ := by positivity
    linarith
  have hGb : ∀ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
      Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) else 3) ≤
      Γ * Real.exp (-(L * (if h ∈ I then (h : ℝ) - A else 0))) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      exact G_term_bound hCD hlα0 hVpos (by omega) hh.2 hΛ (by rw [hΓ]; linarith)
    · simp only [hhI, ↓reduceIte]
      simpa using hΓ3
  have hG0 : ∀ h ∈ Icc 1 k, 0 ≤ (if h ∈ I then C_D * g h *
      Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) else 3) := by
    intro h _
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      have := log_cast_nonneg (k := k) h hVpos (by omega)
      simp only [g]
      positivity
    · simp only [hhI, ↓reduceIte]; norm_num
  have hprodG := prod_G_le (A := A) (L := L) I hIsub
    (fun h => if h ∈ I then C_D * g h * Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ))
      else 3) (Γ := Γ) hG0 hGb
  have hpt := vino_pointwise hH hM hC₁ hC₂ hCD hD k (12 * k) V hk2 (by omega) hP αf I g hg
  have hϑ0 : 0 ≤ (1 - 1 / (k : ℝ)) ^ (12 * k) := by
    refine pow_nonneg ?_ _
    rw [sub_nonneg, div_le_one hkpos]; linarith
  have hΓpos : 0 < Γ := by linarith
  have hGprod0 : 0 ≤ ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
      Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) else 3) :=
    Finset.prod_nonneg hG0
  have hrhs := rhs_bound (C₁ := C₁) (Γ := Γ) (ϑ := (1 - 1 / (k : ℝ)) ^ (12 * k)) (L := L)
    (E := ∑ h ∈ I, ((h : ℝ) - A)) hC₁ hΓpos (by omega) hVpos hV2 hϑ0 hGprod0 hprodG
  have hN := hpt.trans hrhs
  -- the exponent
  obtain ⟨-, hEsum⟩ := sum_gap_ge hA
  have hlogΓ := logGamma_le (k := k) hCD hlα0 hΛ1 hΓ
  have hM1 : (1 + Real.log C₁ + Real.log (3 + 2 * C_D)) ≤
      (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂) := by linarith
  have hLM : 10 ^ 15 * (1 + Real.log C₁ + Real.log (3 + 2 * C_D)) * A ^ 2 ≤ L := by
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 10 ^ 15)) (sq_nonneg A)
    linarith
  have hcore := num_core (A := A) (L := L) (lα := lα) (C1 := C₁) (Cd := C_D)
    (ϑ := (1 - 1 / (k : ℝ)) ^ (12 * k)) (Λ := Λ) (E := ∑ h ∈ I, ((h : ℝ) - A)) (k := k)
    hA hkA1 hkA2 hC₁ hCD hLM hlα0 hlα hEsum hϑ0 (theta_le hk2) hΛ1 hΛ2
  have hT : 312 * (k : ℝ) ^ 3 * Real.log C₁ + 2 * k * Real.log (13 * (k : ℝ) ^ 2) +
      L * (k * (k + 1)) * (1 - 1 / (k : ℝ)) ^ (12 * k) / 4 + k * Real.log Γ -
        L * ∑ h ∈ I, ((h : ℝ) - A) ≤ -(A ^ 2 * L) / 500 := by
    have : (k : ℝ) * Real.log Γ ≤ k * (Real.log (3 + 2 * C_D) + k * Real.log 8 +
        (k : ℝ) ^ 3 * lα + Real.log Λ) := by gcongr
    linarith
  have hNpos : 2 * (k * (k + 12 * k)) ^ 2 ≠ 0 := by
    have : 0 < k * (k + 12 * k) := Nat.mul_pos (by omega) (by omega)
    positivity
  exact finish_root (norm_nonneg _) (by positivity) hNpos hN hT (root_const hA hkA2 hL0)

theorem card_Icc_le_real {a b : ℝ} (hab : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  have h7 : ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ b - a + 1 := by
    have := Int.floor_le b
    have := Int.le_ceil a
    push_cast
    linarith
  rcases le_or_gt 0 (⌊b⌋ + 1 - ⌈a⌉) with h8 | h8
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h8]
    exact h7
  · rw [Int.toNat_of_nonpos h8.le]
    simp
    linarith

theorem norm_double_sum_le (V : ℕ) (f : ℕ → ℕ → ℝ) :
    ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (f x y)‖ ≤ (V : ℝ) ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x ∈ Icc 1 V, ‖∑ y ∈ Icc 1 V, vinoE (f x y)‖ ≤ V := by
    intro x _
    refine (norm_sum_le _ _).trans ?_
    simp [norm_vinoE]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  simp [sq]

/-- The pointwise bound for one `n` (both regimes). -/
theorem pointwise_n {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hMV : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hDb : DBoundWith C_D) {X F α a b L A : ℝ} {f : ℝ → ℝ}
    {n : ℤ} (V : ℕ) (hX0 : 0 < X) (hα0 : 0 < α) (hlα : 0 ≤ Real.log α)
    (hder : VinoDerivBound X F α a b f) (hXe : X = Real.exp L) (hFe : F = Real.exp (A * L))
    (hA4 : 4 ≤ A) (hlαA : Real.log α * A ^ 2 ≤ L / 10 ^ 8) (ha : X ≤ a) (hna : a ≤ n)
    (hnb : (n : ℝ) ≤ b) (hb : b ≤ 2 * X) (hVdef : V = ⌊X ^ ((1 : ℝ) / 4)⌋₊)
    (hY : X ^ ((1 : ℝ) / 4) = Real.exp (L / 4)) (hAL : Real.log F / Real.log X = A) :
    ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      (V : ℝ) ^ 2 * Real.exp (1 / 10 ^ 10 * (10 ^ 15 *
        (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂))) *
        Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogD : 0 ≤ Real.log (3 + 2 * C_D) := Real.log_nonneg (by linarith)
  set M₂ : ℝ := 1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂ with hM₂
  have hM₂1 : 1 ≤ M₂ := by rw [hM₂]; linarith
  set Cmax : ℝ := Real.exp (1 / 10 ^ 10 * (10 ^ 15 * M₂)) with hCmax
  have hCmax1 : 1 ≤ Cmax := Real.one_le_exp (by positivity)
  have hceilZ : ((⌈A⌉ : ℤ) : ℝ) = (⌈A⌉₊ : ℝ) := by
    rw [← Int.natCast_ceil_eq_ceil (by linarith), Int.cast_natCast]
  by_cases hbig : 10 ^ 15 * M₂ * A ^ 2 < L
  · have hL16 : 16 * 10 ^ 15 ≤ L := by nlinarith
    have hYge : 2 ≤ Real.exp (L / 4) := by
      have := Real.add_one_le_exp (L / 4); linarith
    have hV1 : Real.exp (L / 4) / 2 ≤ V := by
      have h1 : X ^ ((1 : ℝ) / 4) < V + 1 := by rw [hVdef]; exact Nat.lt_floor_add_one _
      rw [hY] at h1; linarith
    have hV2 : (V : ℝ) ≤ Real.exp (L / 4) := by
      rw [← hY, hVdef]; exact Nat.floor_le (by positivity)
    have hnc := nontrivial_core (C₁ := C₁) (C₂ := C₂) (C_D := C_D) hH hMV hC₁ hC₂ hCD hDb
      (L := L) (A := A) (lα := Real.log α) (n := (n : ℝ)) V
      (fun j => iteratedDeriv j f n / j.factorial) hA4 hlα hlαA hbig.le
      (by rw [← hXe]; linarith) (by rw [← hXe]; linarith) hV1 hV2
      (by
        intro h h1 h2
        have hhr : (h : ℝ) ≤ 10 * ((⌈A⌉ : ℤ) : ℝ) + 1 := by
          rw [hceilZ]
          have : h ≤ 10 * ⌈A⌉₊ := h2
          have : (h : ℝ) ≤ 10 * (⌈A⌉₊ : ℝ) := by exact_mod_cast this
          linarith
        obtain ⟨hl, hu⟩ := hder h h1 (by rw [hAL]; exact hhr) (n : ℝ) ⟨hna, hnb⟩
        have hfac : (0 : ℝ) < h.factorial := by positivity
        have habs : ∀ x : ℝ, (n : ℝ) ^ h * |x / h.factorial| = (n : ℝ) ^ h * |x| / h.factorial := by
          intro x
          rw [abs_div, Nat.abs_cast, mul_div_assoc]
        have e1 : α ^ (-((h : ℝ) ^ 3)) = Real.exp (-(h : ℝ) ^ 3 * Real.log α) := by
          rw [Real.rpow_def_of_pos hα0]; congr 1; ring
        have e2 : α ^ ((h : ℝ) ^ 3) = Real.exp ((h : ℝ) ^ 3 * Real.log α) := by
          rw [Real.rpow_def_of_pos hα0]; congr 1; ring
        rw [e1, hFe] at hl
        rw [e2, hFe] at hu
        change _ ≤ (n : ℝ) ^ h * |iteratedDeriv h f n / h.factorial| ∧
          (n : ℝ) ^ h * |iteratedDeriv h f n / h.factorial| ≤ _
        rw [habs]
        exact ⟨hl, hu⟩)
    have : (V : ℝ) ^ 2 * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) ≤
        (V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
      have h0 : 0 ≤ (V : ℝ) ^ 2 * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by positivity
      nlinarith
    exact hnc.trans this
  · have hA0 : 0 < A := by linarith
    have hKle : L / A ^ 2 ≤ 10 ^ 15 * M₂ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : 1 ≤ Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
      rw [hCmax, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 := norm_double_sum_le V (fun x y => vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))
    calc _ ≤ (V : ℝ) ^ 2 := h2
      _ = (V : ℝ) ^ 2 * 1 := by ring
      _ ≤ (V : ℝ) ^ 2 * (Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by gcongr
      _ = _ := by ring

/-- **Lemma 4.1 from the three ingredients**: the polynomial-phase form of Vinogradov's estimate
(`VinogradovPoly`) follows from `VinoMVT`, `VinoHolder` and `VinoDBound`. -/
theorem vinogradovPoly_of (hM : VinoMVT) (hH : VinoHolder) (hD : VinoDBound) :
    VinogradovPoly := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hMV⟩ := hM
  obtain ⟨C_D, hCD, hDb⟩ := hD
  set Cmax : ℝ := Real.exp (1 / 10 ^ 10 * (10 ^ 15 *
    (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂))) with hCmax
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogD : 0 ≤ Real.log (3 + 2 * C_D) := Real.log_nonneg (by linarith)
  have hCmax1 : 1 ≤ Cmax := Real.one_le_exp (by positivity)
  refine ⟨1 / 10 ^ 10, by norm_num, 1 / 10 ^ 8, by norm_num, 3 / 2 * Cmax, by positivity, ?_⟩
  intro X F α a b f hX hF hα ha hab hb hcd hder hsmall
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLF : 4 * Real.log X ≤ Real.log F := by
    have := Real.log_le_log (by positivity) hF
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hα0 : 0 < α := by linarith
  have hlα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hF0 : 0 < F := by linarith [pow_pos hX0 4]
  set L : ℝ := Real.log X with hLdef
  set A : ℝ := Real.log F / L with hAdef
  have hLF' : Real.log F = A * L := by rw [hAdef]; field_simp
  have hA4 : 4 ≤ A := by rw [hAdef, le_div_iff₀ hL]; exact hLF
  have hXe : X = Real.exp L := by rw [hLdef, Real.exp_log hX0]
  have hFe : F = Real.exp (A * L) := by rw [← hLF', Real.exp_log hF0]
  have hlαA : Real.log α * A ^ 2 ≤ L / 10 ^ 8 := by
    have h1 : Real.log α * Real.log F ^ 2 / L ^ 3 = Real.log α * A ^ 2 / L := by
      rw [hLF']; field_simp
    rw [h1, div_lt_iff₀ hL] at hsmall
    linarith
  have hKexp : -(1 / 10 ^ 10 : ℝ) * L ^ 3 / Real.log F ^ 2 = -(1 / 10 ^ 10) * (L / A ^ 2) := by
    rw [hLF']; field_simp
  rw [hKexp]
  set V : ℕ := ⌊X ^ ((1 : ℝ) / 4)⌋₊ with hVdef
  have hY : X ^ ((1 : ℝ) / 4) = Real.exp (L / 4) := by
    rw [Real.rpow_def_of_pos hX0, ← hLdef]; congr 1; ring
  have hV1' : 1 ≤ V := Nat.le_floor (by
    rw [hY, Nat.cast_one]; exact Real.one_le_exp (by linarith : 0 ≤ L / 4))
  have hpt : ∀ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      (V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hna : a ≤ n := (Int.le_ceil a).trans (by exact_mod_cast hn.1)
    have hnb : (n : ℝ) ≤ b := (by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)
    exact pointwise_n hH hMV hC₁ hC₂ hCD hDb V hX0 hα0 hlα hder hXe hFe hA4 hlαA ha hna hnb hb
      hVdef hY rfl
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV1'
  have hE0 : 0 ≤ Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by positivity
  have hsum : ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      (Icc ⌈a⌉ ⌊b⌋).card * ((V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hpt
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ 3 / 2 * (α * X) := by
    have := card_Icc_le_real hab
    nlinarith
  calc ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖
      ≤ ((V : ℝ) ^ 2)⁻¹ * ((Icc ⌈a⌉ ⌊b⌋).card *
        ((V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)))) := by gcongr
    _ = (Icc ⌈a⌉ ⌊b⌋).card * (Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by
        have hV2ne : ((V : ℝ) ^ 2) ≠ 0 := by positivity
        generalize ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = c
        generalize Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) = E
        generalize Cmax = C
        generalize ((V : ℝ) ^ 2) = W at hV2ne
        field_simp
    _ ≤ (3 / 2 * (α * X)) * (Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by gcongr
    _ = 3 / 2 * Cmax * α * X * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by ring

end Singmaster
