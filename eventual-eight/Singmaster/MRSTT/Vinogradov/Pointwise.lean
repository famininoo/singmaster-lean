-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Vinogradov.Defs

/-!
# Vinogradov's estimate: the bound for a single polynomial

Combines the Hölder step `VinoHolder` (IK (8.76)), the mean value theorem `VinoMVT` (IK
Theorem 8.21) and the bound `VinoDBound` for the linear sums (IK (8.88)) into a bound for
`S = ∑_{x,y ≤ P} e(F(xy))` in terms of the coefficients `α_h` of `F`, for `h` in a set `I` of
"good" indices (those with `P^(-2h) ≪ |α_h| ≪ 1`); this is the pointwise form of IK (8.87).
-/

namespace Singmaster

open Finset
open scoped Real

theorem sum_Icc_two_mul (k : ℕ) : ∑ h ∈ Icc 1 k, 2 * h = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

theorem prod_Icc_pow_sq (ℓ P k : ℕ) :
    ∏ h ∈ Icc 1 k, (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 =
      (ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) := by
  have : ∀ h ∈ Icc 1 k, (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 = (ℓ : ℝ) ^ 2 * (P : ℝ) ^ (2 * h) := by
    intro h _
    push_cast
    ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  rw [Finset.prod_pow_eq_pow_sum, sum_Icc_two_mul]
  simp [pow_mul]

/-- The mean value theorem in the form used below (constants `C₁, C₂` as in `VinoMVT`). -/
def MVTWith (C₁ C₂ : ℝ) : Prop :=
  ∀ k m ℓ P : ℕ, 2 ≤ k → 1 ≤ m → k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ C₁ ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

/-- The linear-sum bound in the form used below (constant `C_D` as in `VinoDBound`). -/
def DBoundWith (C_D : ℝ) : Prop :=
  ∀ (α : ℝ) (X : ℕ), α ≠ 0 → 1 ≤ X →
    vinoD α X ≤ 3 * (X : ℝ) ^ 2 ∧
      vinoD α X ≤ C_D * (|α| * (X : ℝ) ^ 2 + |α|⁻¹) * Real.log (3 * X)

theorem vinoD_nonneg (α : ℝ) (X : ℕ) : 0 ≤ vinoD α X :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The trivial bound `vinoD α X ≤ 3 X²`. -/
theorem vinoD_le_three (α : ℝ) {X : ℕ} (hX : 1 ≤ X) : vinoD α X ≤ 3 * (X : ℝ) ^ 2 := by
  have h1 : ∀ s ∈ Icc (-(X : ℤ)) X, ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (α * s * t)‖ ≤ X := by
    intro s _
    refine (norm_sum_le _ _).trans ?_
    simp [norm_vinoE]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Int.card_Icc, nsmul_eq_mul]
  have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
  rw [this]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  push_cast
  nlinarith

/-- **Pointwise Vinogradov bound** (IK (8.87)) for `ℓ = k (k + m)`. -/
theorem vino_pointwise {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hM : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hD : DBoundWith C_D) (k m P : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hP : (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P) (α : ℕ → ℝ) (I : Finset ℕ)
    (g : ℕ → ℝ)
    (hg : ∀ h ∈ I, α h ≠ 0 ∧ |α h| + |α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹ ≤ g h) :
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ^ (2 * (k * (k + m)) ^ 2) ≤
      C₁ ^ (2 * (k * (k + m)) * m) * ((k * (k + m) : ℕ) : ℝ) ^ (2 * k) *
        (P : ℝ) ^ ((4 * ((k * (k + m) : ℕ) : ℝ) ^ 2) +
          k * (k + 1) * (1 - 1 / (k : ℝ)) ^ m) *
        ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h * Real.log (3 * ((k * (k + m) * P ^ h : ℕ) : ℝ))
          else 3) := by
  set ℓ : ℕ := k * (k + m) with hℓdef
  have hk0 : 0 < k := by omega
  have hℓ1 : 1 ≤ ℓ := Nat.mul_pos hk0 (by omega)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) := by
      refine Real.one_le_rpow (by linarith) ?_
      have : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      positivity
    exact_mod_cast h1.trans hP
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hHolder := hH k ℓ P α hℓ1 hP1
  have hJ := hM k m ℓ P hk hm le_rfl hP
  have hprod : ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) ≤
      ∏ h ∈ Icc 1 k, ((((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 *
        (if h ∈ I then C_D * g h * Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) else 3)) := by
    refine Finset.prod_le_prod₀ (fun h _ => vinoD_nonneg _ _) fun h hh => ?_
    have hX1 : 1 ≤ ℓ * P ^ h := Nat.mul_pos hℓ1 (pow_pos hP1 h)
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      obtain ⟨hne, hgh⟩ := hg h hhI
      refine (hD (α h) _ hne hX1).2.trans ?_
      have hXR : (P : ℝ) ^ h ≤ ((ℓ * P ^ h : ℕ) : ℝ) := by
        have : P ^ h ≤ ℓ * P ^ h := Nat.le_mul_of_pos_left _ hℓ1
        exact_mod_cast this
      have hXpos : (0 : ℝ) < ((ℓ * P ^ h : ℕ) : ℝ) := by exact_mod_cast hX1
      have hlog : 0 ≤ Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) :=
        Real.log_nonneg (by have : (1 : ℝ) ≤ ((ℓ * P ^ h : ℕ) : ℝ) := by exact_mod_cast hX1
                            linarith)
      have hPh2 : (P : ℝ) ^ (2 * h) ≤ ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (by positivity) hXR 2
      have hPh2pos : (0 : ℝ) < (P : ℝ) ^ (2 * h) := by positivity
      have hinv : |α h|⁻¹ ≤ ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by
        have h0 : 0 ≤ |α h|⁻¹ := by positivity
        calc |α h|⁻¹ = |α h|⁻¹ * ((P : ℝ) ^ (2 * h) * ((P : ℝ) ^ (2 * h))⁻¹) := by
              rw [mul_inv_cancel₀ hPh2pos.ne', mul_one]
          _ ≤ |α h|⁻¹ * (((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * ((P : ℝ) ^ (2 * h))⁻¹) := by gcongr
          _ = _ := by ring
      have hbr : |α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 + |α h|⁻¹ ≤
          ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * g h := by
        calc _ ≤ |α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 +
              ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by gcongr
          _ = ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h| + |α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by ring
          _ ≤ _ := by gcongr
      calc C_D * (|α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 + |α h|⁻¹) *
            Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ))
          ≤ C_D * (((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * g h) * Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) := by
            gcongr
        _ = _ := by ring
    · simp only [hhI, ↓reduceIte]
      calc vinoD (α h) (ℓ * P ^ h) ≤ 3 * (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 := vinoD_le_three _ hX1
        _ = _ := by ring
  set G : ℝ := ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
    Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) else 3) with hG
  set ϑ : ℝ := (1 - 1 / (k : ℝ)) ^ m with hϑ
  set e : ℝ := (2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * ϑ with he
  have hprod' : ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) ≤
      ((ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1))) * G := by
    refine hprod.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, prod_Icc_pow_sq]
  have hJ0 : (0 : ℝ) ≤ vinoJ ℓ k P := Nat.cast_nonneg _
  have hJ2 : (vinoJ ℓ k P : ℝ) ^ 2 ≤ (C₁ ^ (ℓ * m) * (P : ℝ) ^ e) ^ 2 :=
    pow_le_pow_left₀ hJ0 hJ 2
  have hPe : (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * ((P : ℝ) ^ e) ^ 2 * (P : ℝ) ^ (k * (k + 1)) =
      (P : ℝ) ^ ((4 * (ℓ : ℝ) ^ 2) + k * (k + 1) * ϑ) := by
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := Nat.cast_sub hℓ1 |>.trans (by simp)
    rw [← Real.rpow_natCast (P : ℝ) (4 * ℓ * (ℓ - 1)), ← Real.rpow_natCast (P : ℝ) (k * (k + 1)),
      ← Real.rpow_natCast ((P : ℝ) ^ e) 2, ← Real.rpow_mul hPpos.le, ← Real.rpow_add hPpos,
      ← Real.rpow_add hPpos]
    congr 1
    push_cast
    rw [hcast, he]
    ring
  have hC1pos : (0 : ℝ) < C₁ := by linarith
  calc _ ≤ (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (vinoJ ℓ k P : ℝ) ^ 2 *
        ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) := hHolder
    _ ≤ (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (C₁ ^ (ℓ * m) * (P : ℝ) ^ e) ^ 2 *
        (((ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1))) * G) := by
        gcongr
        exact Finset.prod_nonneg fun h _ => vinoD_nonneg _ _
    _ = C₁ ^ (2 * ℓ * m) * (ℓ : ℝ) ^ (2 * k) *
        ((P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * ((P : ℝ) ^ e) ^ 2 * (P : ℝ) ^ (k * (k + 1))) * G := by
        rw [mul_pow, ← pow_mul]
        ring_nf
    _ = _ := by rw [hPe]

end Singmaster
