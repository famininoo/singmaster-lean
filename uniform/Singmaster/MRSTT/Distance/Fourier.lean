-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Sawtooth
import Singmaster.MRSTT.VanDerCorput

/-!
# Fourier averaging lemmas for the distance bound

Abstract averaging lemmas used in Proposition 3.2 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen,
*Singmaster's conjecture in the interior of Pascal's triangle*. They only use bounds for the
exponential sums `avg e(d Z)`.

* `avg_distInd_le`: a Fejér-type majorant bounds the proportion of `p` with `dist(Z p, ℤ)` small.
* `norm_avgC_saw_le`, `norm_avgC_saw_mul_saw_add_le`: averages of the sawtooth `1/2 - {x}` and of
  products of two sawtooths, via the truncated Fourier expansion `sawC`.
-/

namespace Singmaster

open scoped Real

/-- Complex average over a finite set. -/
noncomputable def avgC (W : Finset ℕ) (f : ℕ → ℂ) : ℂ := (W.card : ℂ)⁻¹ * ∑ p ∈ W, f p

/-- The sawtooth `1/2 - {x}`. -/
noncomputable def saw (x : ℝ) : ℝ := 1 / 2 - Int.fract x

/-- Nonzero frequencies `0 < |k| ≤ N0`. -/
def freqs (N0 : ℕ) : Finset ℤ := (Finset.Icc (-(N0 : ℤ)) N0).erase 0

/-- Indicator of `dist(x, ℤ) ≤ 1/(6R)`. -/
noncomputable def distInd (R : ℕ) (x : ℝ) : ℝ := if |x - round x| ≤ 1 / (6 * R) then 1 else 0

/-! ### Linearity of `avgC` -/

private theorem avgC_add (W : Finset ℕ) (f g : ℕ → ℂ) :
    avgC W (fun p => f p + g p) = avgC W f + avgC W g := by
  simp [avgC, Finset.sum_add_distrib, mul_add]

private theorem avgC_mul_left (W : Finset ℕ) (c : ℂ) (f : ℕ → ℂ) :
    avgC W (fun p => c * f p) = c * avgC W f := by
  simp only [avgC, ← Finset.mul_sum]; ring

private theorem avgC_sum {ι : Type*} (W : Finset ℕ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    avgC W (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avgC W (f i) := by
  simp only [avgC]
  rw [← Finset.mul_sum, Finset.sum_comm]

private theorem norm_avgC_le (W : Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℝ)
    (h : ∀ p ∈ W, ‖f p‖ ≤ g p) : ‖avgC W f‖ ≤ (W.card : ℝ)⁻¹ * ∑ p ∈ W, g p := by
  rw [avgC, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) (by positivity)

private theorem avg_const (W : Finset ℕ) (hW : W.Nonempty) (c : ℝ) :
    (W.card : ℝ)⁻¹ * ∑ _p ∈ W, c = c := by
  have : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  simp [Finset.sum_const]
  field_simp

private theorem avgC_re (W : Finset ℕ) (f : ℕ → ℂ) :
    (avgC W f).re = (W.card : ℝ)⁻¹ * ∑ p ∈ W, (f p).re := by
  rw [avgC, show ((W.card : ℂ)⁻¹) = (((W.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]

/-! ### The sawtooth and its truncated Fourier series -/

/-- Fourier coefficient `1 / (2 π i k)` of the sawtooth. -/
noncomputable def sawCoef (k : ℤ) : ℂ := 1 / (2 * π * Complex.I * k)

/-- Truncated Fourier series `∑_{0<|k|≤N0} e(k x) / (2π i k)` of the sawtooth. -/
noncomputable def sawC (N0 : ℕ) (x : ℝ) : ℂ := ∑ k ∈ freqs N0, sawCoef k * eC (k * x)

private theorem sum_freqs (N : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ freqs N, f k = ∑ n ∈ Finset.Icc 1 N, (f n + f (-n)) := by
  induction N with
  | zero => simp [freqs]
  | succ N ih =>
    have h : freqs (N + 1) = insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (freqs N)) := by
      ext k
      simp only [freqs, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (freqs N) := by
      simp only [freqs, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉ freqs N := by
      simp only [freqs, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    rw [h, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private theorem sawC_eq (N : ℕ) (x : ℝ) : sawC N x = ((sawPartial N x : ℝ) : ℂ) := by
  rw [sawC, sum_freqs, sawPartial, ← sum_exp_div_eq_sum_sin]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast (by omega : n ≠ 0)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [sawCoef, eC]
  push_cast
  have e1 : (2 * π * Complex.I * (-(n : ℂ) * x) : ℂ) = -(2 * π * Complex.I * n * x) := by ring
  have e2 : (2 * π * Complex.I * ((n : ℂ) * x) : ℂ) = 2 * π * Complex.I * n * x := by ring
  rw [e1, e2]
  field_simp
  ring

private theorem norm_saw_sub_sawC_le (N : ℕ) (x : ℝ) :
    ‖((saw x : ℝ) : ℂ) - sawC N x‖ ≤ 6 / (1 + N * |x - round x|) := by
  rw [sawC_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sawtooth_sub_sawPartial_le N x

private theorem norm_saw_sub_sawC_le_six (N : ℕ) (x : ℝ) :
    ‖((saw x : ℝ) : ℂ) - sawC N x‖ ≤ 6 := by
  refine (norm_saw_sub_sawC_le N x).trans ?_
  have : (0 : ℝ) ≤ N * |x - round x| := by positivity
  exact div_le_self (by norm_num) (by linarith)

private theorem norm_saw_sub_sawC_le_w (R : ℕ) (hR : 1 ≤ R) (x : ℝ) :
    ‖((saw x : ℝ) : ℂ) - sawC (36 * R ^ 2) x‖ ≤ 6 * (distInd R x + 1 / (6 * R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  refine (norm_saw_sub_sawC_le (36 * R ^ 2) x).trans ?_
  unfold distInd
  split_ifs with hd
  · have h6 : (0 : ℝ) ≤ ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x| := by positivity
    have : 6 / (1 + ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x|) ≤ 6 :=
      div_le_self (by norm_num) (by linarith)
    have : (0 : ℝ) ≤ 1 / (6 * R) := by positivity
    linarith
  · replace hd := not_le.1 hd
    have h1 : 6 * (R : ℝ) ≤ 1 + ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x| := by
      have h2 : 1 < 6 * (R : ℝ) * |x - round x| := by
        rw [div_lt_iff₀ (by positivity)] at hd
        linarith
      push_cast
      nlinarith
    calc 6 / (1 + ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x|) ≤ 6 / (6 * R) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = 6 * (0 + 1 / (6 * R)) := by ring

/-! ### The Fejér majorant -/

/-- `∑_{k,l<R} e((k-l) z) = |∑_{k<R} e(k z)|²`. -/
private noncomputable def fejerT (R : ℕ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.range R, ∑ l ∈ Finset.range R, eC ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * z)

private theorem fejerT_eq (R : ℕ) (z : ℝ) :
    fejerT R z = ((‖∑ k ∈ Finset.range R, eC (k * z)‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.mul_conj' (∑ k ∈ Finset.range R, eC (k * z))
  rw [Complex.ofReal_pow, ← h, map_sum, Finset.sum_mul_sum, fejerT]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← eC_sub]
  congr 1
  push_cast
  ring

private theorem re_D_ge (R : ℕ) (hR : 1 ≤ R) (z : ℝ) (hz : |z - round z| ≤ 1 / (6 * R)) :
    (R : ℝ) / 2 ≤ (∑ k ∈ Finset.range R, eC (k * z)).re := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [Complex.re_sum]
  calc (R : ℝ) / 2 = ∑ _k ∈ Finset.range R, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) ≤ R := by exact_mod_cast (Finset.mem_range.1 hk).le
      have he : eC (k * z) = eC (k * (z - round z)) := by
        rw [← eC_sub_intCast (k * z) (k * round z)]
        congr 1
        push_cast
        ring
      rw [he, kl_eC_re]
      have hθ : |2 * π * (k * (z - round z))| ≤ π / 3 := by
        rw [abs_mul (2 * π), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg k)]
        have h1 : (k : ℝ) * |z - round z| ≤ R * (1 / (6 * R)) :=
          mul_le_mul hk' hz (abs_nonneg _) (by positivity)
        have h2 : (R : ℝ) * (1 / (6 * R)) = 1 / 6 := by field_simp
        nlinarith [Real.pi_pos]
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ

private theorem distInd_le_fejerT (R : ℕ) (hR : 1 ≤ R) (z : ℝ) :
    distInd R z ≤ 4 / (R : ℝ) ^ 2 * (fejerT R z).re := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  rw [fejerT_eq, Complex.ofReal_re]
  unfold distInd
  split_ifs with hz
  · have h1 := re_D_ge R hR z hz
    have h2 := (Complex.re_le_norm (∑ k ∈ Finset.range R, eC (k * z)))
    have h3 : (R : ℝ) ^ 2 / 4 ≤ ‖∑ k ∈ Finset.range R, eC (k * z)‖ ^ 2 := by nlinarith
    calc (1 : ℝ) = 4 / (R : ℝ) ^ 2 * ((R : ℝ) ^ 2 / 4) := by field_simp
      _ ≤ _ := by gcongr
  · positivity

/-- Fejér-type bound: if the exponential sums `avg e(d Z)` are `≤ τ` for `0 < |d| < R`, then
`Z` is within `1/(6R)` of an integer with probability `≤ 4/R + 4τ`. -/
theorem avg_distInd_le (W : Finset ℕ) (hW : W.Nonempty) (Z : ℕ → ℝ) (R : ℕ) (hR : 1 ≤ R)
    (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ d : ℤ, d ≠ 0 → |d| < R → ‖avgC W (fun p => eC (d * Z p))‖ ≤ τ) :
    (W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p) ≤ 4 / R + 4 * τ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hcard : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have h1 : (W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p) ≤
      4 / (R : ℝ) ^ 2 * (avgC W (fun p => fejerT R (Z p))).re := by
    have h0 : (W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p) ≤
        (W.card : ℝ)⁻¹ * ∑ p ∈ W, 4 / (R : ℝ) ^ 2 * (fejerT R (Z p)).re :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => distInd_le_fejerT R hR (Z p)) (by positivity)
    refine h0.trans (le_of_eq ?_)
    rw [avgC_re, ← Finset.mul_sum]
    ring
  have h2 : (avgC W (fun p => fejerT R (Z p))).re ≤ R + R * R * τ := by
    have hA : avgC W (fun p => fejerT R (Z p)) = ∑ k ∈ Finset.range R, ∑ l ∈ Finset.range R,
        avgC W (fun p => eC ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Z p)) := by
      simp only [fejerT]
      rw [avgC_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [avgC_sum]
    rw [hA]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hb : ∀ k ∈ Finset.range R, ‖∑ l ∈ Finset.range R,
        avgC W (fun p => eC ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Z p))‖ ≤ 1 + R * τ := by
      intro k hk
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ l ∈ Finset.range R, ((if k = l then (1 : ℝ) else 0) + τ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            by_cases hkl : k = l
            · subst hkl
              have : ‖avgC W (fun p => eC ((((k : ℤ) - (k : ℤ) : ℤ) : ℝ) * Z p))‖ ≤ 1 := by
                refine (norm_avgC_le W _ (fun _ => 1) fun p _ => ?_).trans
                  (le_of_eq (avg_const W hW 1))
                exact (norm_eC _).le
              simp only [ite_true]; linarith
            · simp only [hkl, ↓reduceIte, zero_add]
              refine hτ _ ?_ ?_
              · omega
              · have := Finset.mem_range.1 hk
                have := Finset.mem_range.1 hl
                rw [abs_lt]; constructor <;> omega
        _ = 1 + R * τ := by
            simp [Finset.sum_add_distrib, Finset.mem_range.1 hk]
    calc _ ≤ ∑ k ∈ Finset.range R, (1 + R * τ) := Finset.sum_le_sum hb
      _ = R + R * R * τ := by simp; ring
  calc _ ≤ _ := h1
    _ ≤ 4 / (R : ℝ) ^ 2 * (R + R * R * τ) := by gcongr
    _ = 4 / R + 4 * τ := by field_simp

/-! ### Averages of the sawtooth -/

private theorem norm_sawCoef_le (k : ℤ) (hk : k ≠ 0) : ‖sawCoef k‖ ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hn : ‖(2 * π * Complex.I * k : ℂ)‖ = 2 * π * |(k : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [sawCoef, norm_div, norm_one, hn, div_le_one (by positivity)]
  nlinarith [Real.pi_gt_three]

private theorem card_freqs_le (N : ℕ) : (freqs N).card ≤ 2 * N := by
  rw [freqs, Finset.card_erase_of_mem (by simp)]
  simp only [Int.card_Icc]
  omega

private theorem norm_saw_le (x : ℝ) : ‖((saw x : ℝ) : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, saw, abs_le]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  constructor <;> linarith

private theorem norm_sawC_le (N : ℕ) (x : ℝ) : ‖sawC N x‖ ≤ 13 / 2 := by
  have h : sawC N x = ((saw x : ℝ) : ℂ) - (((saw x : ℝ) : ℂ) - sawC N x) := by ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_saw_le x, norm_saw_sub_sawC_le_six N x]

private theorem avgC_sawC (W : Finset ℕ) (N : ℕ) (X : ℕ → ℝ) :
    avgC W (fun p => sawC N (X p)) =
      ∑ k ∈ freqs N, sawCoef k * avgC W (fun p => eC (k * X p)) := by
  simp only [sawC]
  rw [avgC_sum]
  exact Finset.sum_congr rfl fun k _ => avgC_mul_left W _ _

private theorem norm_avgC_sawC_le (W : Finset ℕ) (N : ℕ) (X : ℕ → ℝ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ d ∈ freqs N, ‖avgC W (fun p => eC (d * X p))‖ ≤ τ) :
    ‖avgC W (fun p => sawC N (X p))‖ ≤ 2 * N * τ := by
  rw [avgC_sawC]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _k ∈ freqs N, τ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul]
        have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
        calc _ ≤ 1 * τ := mul_le_mul (norm_sawCoef_le k hk0) (hτ k hk) (norm_nonneg _) zero_le_one
          _ = τ := one_mul τ
    _ = (freqs N).card * τ := by simp
    _ ≤ 2 * N * τ := by
        gcongr
        exact_mod_cast card_freqs_le N

private theorem avg_w (W : Finset ℕ) (hW : W.Nonempty) (Z : ℕ → ℝ) (R : ℕ) (m : ℝ) :
    (W.card : ℝ)⁻¹ * ∑ p ∈ W, m * (distInd R (Z p) + 1 / (6 * R)) =
      m * ((W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p)) + m * (1 / (6 * R)) := by
  have h := avg_const W hW (m * (1 / (6 * R)))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at h ⊢
  rw [h]
  ring

private theorem mem_freqs_abs_le (N : ℕ) {k : ℤ} (hk : k ∈ freqs N) : k ≠ 0 ∧ |k| ≤ N := by
  simp only [freqs, Finset.mem_erase, Finset.mem_Icc] at hk
  exact ⟨hk.1, abs_le.2 ⟨hk.2.1, hk.2.2⟩⟩

/-- Expectation of the sawtooth is small. -/
theorem norm_avgC_saw_le (W : Finset ℕ) (hW : W.Nonempty) (X : ℕ → ℝ) (R : ℕ) (hR : 1 ≤ R)
    (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 → ‖avgC W (fun p => eC (d * X p))‖ ≤ τ) :
    ‖avgC W (fun p => ((saw (X p) : ℝ) : ℂ))‖ ≤ (72 * (R : ℝ) ^ 2 + 24) * τ + 25 / R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hA : ‖avgC W (fun p => sawC (36 * R ^ 2) (X p))‖ ≤ 72 * (R : ℝ) ^ 2 * τ := by
    refine (norm_avgC_sawC_le W (36 * R ^ 2) X τ hτ0 fun d hd => ?_).trans (le_of_eq ?_)
    · obtain ⟨h0, h1⟩ := mem_freqs_abs_le _ hd
      exact hτ d h0 (by exact_mod_cast h1)
    · push_cast; ring
  have hD := avg_distInd_le W hW X R hR τ hτ0 fun d hd hlt => hτ d hd (by nlinarith)
  have hB : ‖avgC W (fun p => ((saw (X p) : ℝ) : ℂ) - sawC (36 * R ^ 2) (X p))‖ ≤
      6 * (4 / R + 4 * τ) + 1 / R := by
    refine (norm_avgC_le W _ (fun p => 6 * (distInd R (X p) + 1 / (6 * R)))
      fun p _ => norm_saw_sub_sawC_le_w R hR (X p)).trans ?_
    rw [avg_w W hW X R 6]
    have : (6 : ℝ) * (1 / (6 * R)) = 1 / R := by field_simp
    nlinarith
  have hsplit : avgC W (fun p => ((saw (X p) : ℝ) : ℂ)) =
      avgC W (fun p => sawC (36 * R ^ 2) (X p)) +
        avgC W (fun p => ((saw (X p) : ℝ) : ℂ) - sawC (36 * R ^ 2) (X p)) := by
    rw [← avgC_add]
    congr 1
    funext p
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have : (25 : ℝ) / R = 24 / R + 1 / R := by ring
  have h2 : 6 * (4 / (R : ℝ)) = 24 / R := by ring
  nlinarith

private theorem distInd_nonneg (R : ℕ) (x : ℝ) : 0 ≤ distInd R x := by
  unfold distInd
  split_ifs <;> norm_num

private theorem sawCoef_mul {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) :
    sawCoef k * sawCoef l = -((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [sawCoef]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

private theorem avgC_sawC_mul (W : Finset ℕ) (N : ℕ) (X Y : ℕ → ℝ) :
    avgC W (fun p => sawC N (X p) * sawC N (Y p)) =
      ∑ k ∈ freqs N, ∑ l ∈ freqs N,
        (sawCoef k * sawCoef l) * avgC W (fun p => eC (k * X p + l * Y p)) := by
  have h : ∀ p, sawC N (X p) * sawC N (Y p) = ∑ k ∈ freqs N, ∑ l ∈ freqs N,
      (sawCoef k * sawCoef l) * eC (k * X p + l * Y p) := by
    intro p
    simp only [sawC]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [eC_add]
    ring
  simp only [h]
  rw [avgC_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [avgC_sum]
  exact Finset.sum_congr rfl fun l _ => avgC_mul_left W _ _

/-- Expectation of a product of two sawtooths equals the Fourier double sum, up to `O(1/R + τ)`. -/
theorem norm_avgC_saw_mul_saw_add_le (W : Finset ℕ) (hW : W.Nonempty) (X Y : ℕ → ℝ) (R : ℕ)
    (hR : 1 ≤ R) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hX : ∀ d : ℤ, d ≠ 0 → |d| < R → ‖avgC W (fun p => eC (d * X p))‖ ≤ τ)
    (hY : ∀ d : ℤ, d ≠ 0 → |d| < R → ‖avgC W (fun p => eC (d * Y p))‖ ≤ τ) :
    ‖avgC W (fun p => ((saw (X p) * saw (Y p) : ℝ) : ℂ)) +
        ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
          ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
            avgC W (fun p => eC (k * X p + l * Y p))‖ ≤ 300 / R + 400 * τ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  set N := 36 * R ^ 2 with hN
  have hDX := avg_distInd_le W hW X R hR τ hτ0 hX
  have hDY := avg_distInd_le W hW Y R hR τ hτ0 hY
  -- pointwise decomposition
  have hpt : ∀ p, (((saw (X p) * saw (Y p) : ℝ)) : ℂ) = sawC N (X p) * sawC N (Y p) +
      (((((saw (X p) : ℝ) : ℂ) - sawC N (X p)) * ((saw (Y p) : ℝ) : ℂ)) +
        sawC N (X p) * (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p))) := by
    intro p
    push_cast
    ring
  have hSS : avgC W (fun p => sawC N (X p) * sawC N (Y p)) =
      -∑ k ∈ freqs N, ∑ l ∈ freqs N, ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
        avgC W (fun p => eC (k * X p + l * Y p)) := by
    rw [avgC_sawC_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [sawCoef_mul (mem_freqs_abs_le N hk).1 (mem_freqs_abs_le N hl).1]
    ring
  have hrem : ‖avgC W (fun p => (((saw (X p) : ℝ) : ℂ) - sawC N (X p)) *
        ((saw (Y p) : ℝ) : ℂ) + sawC N (X p) * (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p)))‖ ≤
      42 * (4 / R + 4 * τ + 1 / (6 * R)) := by
    refine (norm_avgC_le W _ (fun p => 3 * (distInd R (X p) + 1 / (6 * R)) +
      39 * (distInd R (Y p) + 1 / (6 * R))) fun p _ => ?_).trans ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a1 := norm_saw_sub_sawC_le_w R hR (X p)
      have a2 := norm_saw_le (Y p)
      have a3 := norm_sawC_le N (X p)
      have a4 := norm_saw_sub_sawC_le_w R hR (Y p)
      have n1 := norm_nonneg (((saw (X p) : ℝ) : ℂ) - sawC N (X p))
      have n2 := norm_nonneg (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p))
      have n3 := norm_nonneg (sawC N (X p))
      have n4 := norm_nonneg (((saw (Y p) : ℝ) : ℂ))
      have d0 := distInd_nonneg R (X p)
      have b1 := mul_le_mul a1 a2 n4 (by positivity)
      have b2 := mul_le_mul a3 a4 n2 (by norm_num)
      linarith
    · have e : ∀ f g : ℕ → ℝ, (W.card : ℝ)⁻¹ * ∑ p ∈ W, (f p + g p) =
          (W.card : ℝ)⁻¹ * ∑ p ∈ W, f p + (W.card : ℝ)⁻¹ * ∑ p ∈ W, g p := by
        intro f g; rw [Finset.sum_add_distrib, mul_add]
      rw [e, avg_w W hW X R 3, avg_w W hW Y R 39]
      have : (1 : ℝ) / (6 * R) ≥ 0 := by positivity
      nlinarith
  have hfin : (42 : ℝ) * (4 / R + 4 * τ + 1 / (6 * R)) ≤ 300 / R + 400 * τ := by
    have h1 : (42 : ℝ) * (4 / R + 4 * τ + 1 / (6 * R)) = 175 / R + 168 * τ := by
      field_simp; ring
    have h2 : (175 : ℝ) / R ≤ 300 / R := div_le_div_of_nonneg_right (by norm_num) hRpos.le
    linarith
  have hsplit : avgC W (fun p => ((saw (X p) * saw (Y p) : ℝ) : ℂ)) +
      ∑ k ∈ freqs N, ∑ l ∈ freqs N, ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
        avgC W (fun p => eC (k * X p + l * Y p)) =
      avgC W (fun p => (((saw (X p) : ℝ) : ℂ) - sawC N (X p)) * ((saw (Y p) : ℝ) : ℂ) +
        sawC N (X p) * (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p))) := by
    simp only [hpt]
    rw [avgC_add, hSS]
    ring
  rw [hsplit]
  exact hrem.trans hfin

end Singmaster
