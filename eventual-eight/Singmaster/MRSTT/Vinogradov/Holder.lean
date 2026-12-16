-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow
import Singmaster.MRSTT.Vinogradov.Defs

/-!
# Vinogradov's Hölder step (IK (8.76))

We prove `vino_holder : VinoHolder`: for `S = ∑_{x,y ≤ P} e(F(xy))` one has
`|S|^(2ℓ²) ≤ P^(4ℓ(ℓ-1)) J_{ℓ,k}(P)² ∏_{h ≤ k} vinoD (α_h) (ℓ P^h)`.

The proof follows IK, Steps III–IV: the `ℓ`-th power of the inner sum is regrouped according to
the power-sum vector `μ` with multiplicity `ν(μ)`; a unimodular twist turns `∑_x |T_x|^ℓ` into
`∑_μ ν(μ) |A(μ)|`; Hölder's inequality and the expansion of `∑_μ |A(μ)|^(2ℓ)` finish the proof.
-/

namespace Singmaster

open Finset
open scoped Real

namespace VinoHolder

/-! ### Elementary real inequalities -/

/-- Hölder in the form `(∑ ν a)^(2ℓ) ≤ (∑ ν)^(2ℓ-2) (∑ ν²) ∑ a^(2ℓ)`, `ℓ = m + 1`. -/
theorem holder_aux {ι : Type*} (s : Finset ι) (ν a : ι → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (m : ℕ) :
    (∑ i ∈ s, ν i * a i) ^ (2 * (m + 1)) ≤
      (∑ i ∈ s, ν i) ^ (2 * m) * (∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1)) := by
  set N := ∑ i ∈ s, ν i with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg hν
  have h1 : (∑ i ∈ s, ν i * a i) ^ (m + 1) ≤ N ^ m * ∑ i ∈ s, ν i * a i ^ (m + 1) := by
    rcases hN0.eq_or_lt with h0 | hpos
    · have hz : ∀ i ∈ s, ν i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hν).1 h0.symm
      have : ∑ i ∈ s, ν i * a i = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      rw [this, zero_pow (Nat.succ_ne_zero m)]
      exact mul_nonneg (pow_nonneg hN0 _) (Finset.sum_nonneg fun i hi =>
        mul_nonneg (hν i hi) (pow_nonneg (ha i hi) _))
    · have hw := Real.pow_arith_mean_le_arith_mean_pow s (fun i => ν i / N) a
        (fun i hi => div_nonneg (hν i hi) hN0)
        (by rw [← Finset.sum_div, div_self hpos.ne']) ha (m + 1)
      have e1 : ∑ i ∈ s, ν i / N * a i = (∑ i ∈ s, ν i * a i) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i ∈ s, ν i / N * a i ^ (m + 1) = (∑ i ∈ s, ν i * a i ^ (m + 1)) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) hpos] at hw
      refine le_of_mul_le_mul_right ?_ hpos
      calc (∑ i ∈ s, ν i * a i) ^ (m + 1) * N
          ≤ (∑ i ∈ s, ν i * a i ^ (m + 1)) * N ^ (m + 1) := hw
        _ = N ^ m * (∑ i ∈ s, ν i * a i ^ (m + 1)) * N := by ring
  have h2 : (∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 ≤
      (∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s ν (fun i => a i ^ (m + 1))
    simpa [← pow_mul, mul_comm] using this
  have hnn : 0 ≤ (∑ i ∈ s, ν i * a i) ^ (m + 1) := by
    refine pow_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hν i hi) (ha i hi)) _
  calc (∑ i ∈ s, ν i * a i) ^ (2 * (m + 1))
      = ((∑ i ∈ s, ν i * a i) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    _ ≤ (N ^ m * ∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 := pow_le_pow_left₀ hnn h1 2
    _ = N ^ (2 * m) * (∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]
    _ ≤ N ^ (2 * m) * ((∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1))) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hN0 _)
    _ = _ := by ring

/-- A unimodular number rotating `w` to its norm. -/
theorem exists_unit_mul (w : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1, by simp, by simp [hw]⟩
  · have hn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
    refine ⟨(starRingEnd ℂ) w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (norm_nonneg _),
        div_self hn]
    · rw [div_mul_eq_mul_div, Complex.conj_mul']
      have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      field_simp

/-! ### Reindexing -/

theorem prod_Icc_eq_prod_fin {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ h ∈ Icc 1 k, f h = ∏ i : Fin k, f (i + 1) := by
  have : Icc 1 k = Ico 1 (k + 1) := rfl
  rw [this, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Fin.prod_univ_eq_prod_range (fun i => f (1 + i)) k]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm]

/-! ### The inner sums `T_x` and their `ℓ`-th powers -/

/-- The inner sum `T_x = ∑_{y ≤ P} e(F(xy))`. -/
noncomputable def Tsum (α : ℕ → ℝ) (k P x : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 P, vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)

/-- The phase `e(∑_{h ≤ k} α_h μ_h x^h)`. -/
noncomputable def G (α : ℕ → ℝ) (k : ℕ) (μ : Fin k → ℤ) (x : ℕ) : ℂ :=
  vinoE (∑ i : Fin k, α ((i : ℕ) + 1) * (μ i : ℝ) * (x : ℝ) ^ ((i : ℕ) + 1))

theorem poly_split (α : ℕ → ℝ) (k x y : ℕ) :
    ∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j =
      α 0 + ∑ i : Fin k, α ((i : ℕ) + 1) * (x : ℝ) ^ ((i : ℕ) + 1) * (y : ℝ) ^ ((i : ℕ) + 1) := by
  rw [Finset.sum_range_succ', add_comm]
  have : ∑ i : Fin k, α ((i : ℕ) + 1) * (x : ℝ) ^ ((i : ℕ) + 1) * (y : ℝ) ^ ((i : ℕ) + 1) =
      ∑ i ∈ range k, α (i + 1) * (x : ℝ) ^ (i + 1) * (y : ℝ) ^ (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => α (i + 1) * (x : ℝ) ^ (i + 1) * (y : ℝ) ^ (i + 1)) k
  rw [this]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

theorem term_eq (α : ℕ → ℝ) (k ℓ x : ℕ) (p : Fin ℓ → ℕ) :
    ∏ i : Fin ℓ, vinoE (∑ j ∈ range (k + 1), α j * ((x * p i : ℕ) : ℝ) ^ j) =
      vinoE (ℓ * α 0) * G α k (vinoPhi ℓ k p) x := by
  rw [G, ← vinoE_sum, ← vinoE_add]
  congr 1
  simp only [poly_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vinoPhi, vinoPow]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Tsum_pow (α : ℕ → ℝ) (k P x ℓ : ℕ) :
    Tsum α k P x ^ ℓ = vinoE (ℓ * α 0) *
      ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℂ) * G α k μ x := by
  classical
  rw [Tsum, Finset.sum_pow']
  have h1 : ∑ p ∈ Fintype.piFinset fun _ : Fin ℓ => Icc 1 P,
      ∏ i : Fin ℓ, vinoE (∑ j ∈ range (k + 1), α j * ((x * p i : ℕ) : ℝ) ^ j) =
      ∑ p ∈ vinoBox ℓ P, vinoE (ℓ * α 0) * G α k (vinoPhi ℓ k p) x :=
    Finset.sum_congr rfl fun p _ => term_eq α k ℓ x p
  rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comp (s := vinoBox ℓ P) (fun μ => G α k μ x) (vinoPhi ℓ k)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [nsmul_eq_mul]
  rfl

/-! ### The twisted sums `A(μ)` and the first Hölder step -/

/-- The twisted sum `A(μ) = ∑_{x ≤ P} ζ_x e(∑_h α_h μ_h x^h)`. -/
noncomputable def Aof (α : ℕ → ℝ) (k P : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) : ℂ :=
  ∑ x ∈ Icc 1 P, ζ x * G α k μ x

theorem exists_twist (α : ℕ → ℝ) (k P ℓ : ℕ) :
    ∃ ζ : ℕ → ℂ, (∀ x, ‖ζ x‖ = 1) ∧
      ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ ℓ ≤
        ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k),
          (vinoNu ℓ k P μ : ℝ) * ‖Aof α k P ζ μ‖ := by
  set Timg := (vinoBox ℓ P).image (vinoPhi ℓ k) with hTimg
  set w : ℕ → ℂ := fun x => ∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * G α k μ x with hw
  have hT : ∀ x, ‖Tsum α k P x‖ ^ ℓ = ‖w x‖ := fun x => by
    rw [← norm_pow, Tsum_pow, norm_mul, norm_vinoE, one_mul]
  choose ζ hζ1 hζ2 using fun x => exists_unit_mul (w x)
  refine ⟨ζ, hζ1, ?_⟩
  set R := ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ ℓ with hR
  have hC : (R : ℂ) = ∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ := by
    rw [hR, Complex.ofReal_sum]
    simp only [hT]
    simp only [Aof, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hζ2 x, hw]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  calc R = ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => by positivity)]
    _ = ‖∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ‖ := by rw [hC]
    _ ≤ ∑ μ ∈ Timg, ‖(vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun μ _ => by rw [norm_mul, Complex.norm_natCast]

/-! ### Expansion of `|A(μ)|^(2ℓ)` -/

/-- The phase exponent `∑_h α_h μ_h ∑_i y_i^h`. -/
noncomputable def Phi (α : ℕ → ℝ) (k ℓ : ℕ) (μ : Fin k → ℤ) (y : Fin ℓ → ℕ) : ℝ :=
  ∑ j : Fin k, α ((j : ℕ) + 1) * (μ j : ℝ) * (vinoPow ℓ y ((j : ℕ) + 1) : ℝ)

/-- The difference vector `(∑ y_i^h - ∑ z_i^h)_h`. -/
def sdiff (ℓ k : ℕ) (p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)) : Fin k → ℤ :=
  fun j => (vinoPow ℓ p.1 ((j : ℕ) + 1) : ℤ) - vinoPow ℓ p.2 ((j : ℕ) + 1)

/-- The phase `e(∑_h α_h σ_h μ_h)`. -/
noncomputable def EE (α : ℕ → ℝ) (k : ℕ) (σ μ : Fin k → ℤ) : ℂ :=
  vinoE (∑ j : Fin k, α ((j : ℕ) + 1) * (σ j : ℝ) * (μ j : ℝ))

theorem Aof_pow (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) :
    Aof α k P ζ μ ^ ℓ =
      ∑ y ∈ vinoBox ℓ P, (∏ i, ζ (y i)) * vinoE (Phi α k ℓ μ y) := by
  rw [Aof, Finset.sum_pow']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [G, Phi, ← vinoE_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vinoPow]
  push_cast
  rw [Finset.mul_sum]

theorem phase_diff (α : ℕ → ℝ) (k ℓ : ℕ) (μ : Fin k → ℤ) (y z : Fin ℓ → ℕ) :
    vinoE (Phi α k ℓ μ y - Phi α k ℓ μ z) = EE α k (sdiff ℓ k (y, z)) μ := by
  rw [EE, Phi, Phi, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sdiff]
  push_cast
  ring

theorem norm_pow_two_mul (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) :
    ((‖Aof α k P ζ μ‖ ^ (2 * ℓ) : ℝ) : ℂ) =
      ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
        ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
          EE α k (sdiff ℓ k p) μ := by
  have h1 : ((‖Aof α k P ζ μ‖ ^ (2 * ℓ) : ℝ) : ℂ) =
      Aof α k P ζ μ ^ ℓ * (starRingEnd ℂ) (Aof α k P ζ μ ^ ℓ) := by
    rw [map_pow, ← mul_pow, Complex.mul_conj', pow_mul]
    push_cast
    rfl
  rw [h1, Aof_pow, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [← phase_diff, sub_eq_add_neg, vinoE_add, vinoE_neg, map_mul]
  ring

/-! ### The box of `μ` and the linear sums -/

/-- The box `∏_{h ≤ k} [1, ℓ P^h]` containing all power-sum vectors. -/
def Mset (ℓ k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j : Fin k => Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)

/-- The box `∏_{h ≤ k} [-ℓ P^h, ℓ P^h]` containing all difference vectors. -/
def Nset (ℓ k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j : Fin k =>
    Icc (-((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)

/-- `∏_h |∑_{t ≤ ℓ P^h} e(α_h σ_h t)|`. -/
noncomputable def Wt (α : ℕ → ℝ) (ℓ k P : ℕ) (σ : Fin k → ℤ) : ℝ :=
  ∏ j : Fin k, ‖∑ t ∈ Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
    vinoE (α ((j : ℕ) + 1) * (σ j : ℝ) * (t : ℝ))‖

theorem norm_sum_EE (α : ℕ → ℝ) (ℓ k P : ℕ) (σ : Fin k → ℤ) :
    ‖∑ μ ∈ Mset ℓ k P, EE α k σ μ‖ = Wt α ℓ k P σ := by
  have h := Finset.prod_univ_sum
    (fun j : Fin k => Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
    (fun j t => vinoE (α ((j : ℕ) + 1) * (σ j : ℝ) * (t : ℝ)))
  rw [Wt, ← norm_prod, h, Mset]
  simp only [EE, vinoE_sum]

theorem vinoPow_le {ℓ P : ℕ} {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) (j : ℕ) :
    vinoPow ℓ y j ≤ ℓ * P ^ j := by
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  calc vinoPow ℓ y j ≤ ∑ _i : Fin ℓ, P ^ j :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hy i).2 j
    _ = ℓ * P ^ j := by simp

theorem le_vinoPow {ℓ P : ℕ} {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) (j : ℕ) :
    ℓ ≤ vinoPow ℓ y j := by
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  calc ℓ = ∑ _i : Fin ℓ, 1 := by simp
    _ ≤ vinoPow ℓ y j := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (hy i).1

theorem vinoPhi_mem {ℓ k P : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) :
    vinoPhi ℓ k y ∈ Mset ℓ k P := by
  rw [Mset, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have h1 := le_vinoPow hy ((j : ℕ) + 1)
  have h2 := vinoPow_le hy ((j : ℕ) + 1)
  simp only [vinoPhi]
  constructor
  · exact_mod_cast hℓ.trans h1
  · exact_mod_cast h2

theorem sdiff_mem {ℓ k P : ℕ} {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)}
    (hp : p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P) : sdiff ℓ k p ∈ Nset ℓ k P := by
  rw [Finset.mem_product] at hp
  rw [Nset, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have h1 := vinoPow_le hp.1 ((j : ℕ) + 1)
  have h2 := vinoPow_le hp.2 ((j : ℕ) + 1)
  simp only [sdiff]
  have h1' : ((vinoPow ℓ p.1 ((j : ℕ) + 1) : ℕ) : ℤ) ≤ ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h2' : ((vinoPow ℓ p.2 ((j : ℕ) + 1) : ℕ) : ℤ) ≤ ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    exact_mod_cast h2
  have h3 : (0 : ℤ) ≤ (vinoPow ℓ p.1 ((j : ℕ) + 1) : ℕ) := Int.natCast_nonneg _
  have h4 : (0 : ℤ) ≤ (vinoPow ℓ p.2 ((j : ℕ) + 1) : ℕ) := Int.natCast_nonneg _
  constructor <;> omega

theorem sum_norm_le (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (hζ : ∀ x, ‖ζ x‖ = 1) (hℓ : 1 ≤ ℓ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), ‖Aof α k P ζ μ‖ ^ (2 * ℓ) ≤
      ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, Wt α ℓ k P (sdiff ℓ k p) := by
  have hsub : (vinoBox ℓ P).image (vinoPhi ℓ k) ⊆ Mset ℓ k P := by
    intro μ hμ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hμ
    exact vinoPhi_mem hℓ hy
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  set R := ∑ μ ∈ Mset ℓ k P, ‖Aof α k P ζ μ‖ ^ (2 * ℓ) with hR
  have hC : (R : ℂ) = ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
      ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
        ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ := by
    rw [hR, Complex.ofReal_sum]
    simp only [norm_pow_two_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  calc R = ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    _ = ‖∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
          ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
            ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ‖ := by rw [hC]
    _ ≤ ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, ‖((∏ i, ζ (p.1 i)) * (starRingEnd ℂ)
          (∏ i, ζ (p.2 i))) * ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ‖ := norm_sum_le _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_mul, norm_prod, Complex.norm_conj, norm_prod]
        simp [hζ, norm_sum_EE]

/-! ### Counting the difference vectors -/

open scoped Classical in
theorem card_fiber_le (ℓ k P : ℕ) (σ' : Fin k → ℤ) :
    ((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter fun p => sdiff ℓ k p = σ').card ≤ vinoJ ℓ k P := by
  set σ : ℕ → ℤ := fun j => if h : j - 1 < k then σ' ⟨j - 1, h⟩ else 0 with hσ
  refine le_trans (le_of_eq ?_) (vinoCount_le_vinoJ ℓ k P σ)
  rw [vinoCount]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have h1 := congrFun h ⟨j - 1, by omega⟩
    simp only [sdiff] at h1
    have e : j - 1 + 1 = j := by omega
    rw [e] at h1
    rw [h1, hσ]
    simp only
    split_ifs with hh
    · rfl
    · omega
  · intro h
    funext i
    have h1 := h ((i : ℕ) + 1) (by rw [Finset.mem_Icc]; omega)
    simp only [sdiff]
    rw [h1, hσ]
    simp only
    split_ifs with hh
    · rfl
    · omega

theorem sum_Wt_le (α : ℕ → ℝ) (ℓ k P : ℕ) :
    ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, Wt α ℓ k P (sdiff ℓ k p) ≤
      (vinoJ ℓ k P : ℝ) * ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := sdiff ℓ k) (t := Nset ℓ k P)
    (fun p hp => sdiff_mem hp)]
  have hprod : ∑ σ' ∈ Nset ℓ k P, Wt α ℓ k P σ' =
      ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) := by
    have h := Finset.prod_univ_sum
      (fun j : Fin k => Icc (-((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
      (fun j s => ‖∑ t ∈ Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        vinoE (α ((j : ℕ) + 1) * (s : ℝ) * (t : ℝ))‖)
    rw [Nset]
    simp only [Wt]
    rw [← h]
    rfl
  rw [← hprod, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ' _ => ?_
  have hnn : 0 ≤ Wt α ℓ k P σ' := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ∑ p ∈ (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ'),
        Wt α ℓ k P (sdiff ℓ k p)
      = ∑ p ∈ (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ'),
        Wt α ℓ k P σ' :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = (((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ')).card : ℝ) *
          Wt α ℓ k P σ' := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le ℓ k P σ') hnn

theorem sum_norm_le_J (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (hζ : ∀ x, ‖ζ x‖ = 1)
    (hℓ : 1 ≤ ℓ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), ‖Aof α k P ζ μ‖ ^ (2 * ℓ) ≤
      (vinoJ ℓ k P : ℝ) * ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) :=
  (sum_norm_le α k P ℓ ζ hζ hℓ).trans (sum_Wt_le α ℓ k P)

/-! ### The multiplicities `ν` -/

theorem sum_nu (ℓ k P : ℕ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℝ) = (P : ℝ) ^ ℓ := by
  classical
  have h1 : (vinoBox ℓ P).card = P ^ ℓ := by
    simp [vinoBox, Fintype.card_piFinset]
  have h2 := Finset.card_eq_sum_card_image (vinoPhi ℓ k) (vinoBox ℓ P)
  rw [h1] at h2
  have h3 : (P ^ ℓ : ℕ) = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), vinoNu ℓ k P μ := h2
  exact_mod_cast h3.symm

theorem sum_nu_sq (ℓ k P : ℕ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℝ) ^ 2 = (vinoJ ℓ k P : ℝ) := by
  have h : vinoJ ℓ k P = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), vinoNu ℓ k P μ ^ 2 := by
    rw [vinoJ, vinoCount_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (μ - fun _ : Fin k => (0 : ℤ)) = μ := by funext; simp
    rw [this, sq]
  rw [h]
  push_cast
  rfl

end VinoHolder

open VinoHolder in
/-- **IK (8.76)**: Vinogradov's Hölder step. -/
theorem vino_holder : VinoHolder := by
  intro k ℓ P α hℓ hP
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨ζ, hζ, hR⟩ := exists_twist α k P (m + 1)
  set Timg := (vinoBox (m + 1) P).image (vinoPhi (m + 1) k) with hTimg
  set ν : (Fin k → ℤ) → ℝ := fun μ => (vinoNu (m + 1) k P μ : ℝ) with hν
  set a : (Fin k → ℤ) → ℝ := fun μ => ‖Aof α k P ζ μ‖ with ha
  set D := ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) ((m + 1) * P ^ ((j : ℕ) + 1)) with hD
  have hDeq : ∏ h ∈ Icc 1 k, vinoD (α h) ((m + 1) * P ^ h) = D :=
    prod_Icc_eq_prod_fin k (fun h => vinoD (α h) ((m + 1) * P ^ h))
  rw [hDeq]
  have hS : ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
      vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ≤
        ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ := norm_sum_le _ _
  set S := ∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
      vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j) with hSdef
  have hU : (∑ x ∈ Icc 1 P, ‖Tsum α k P x‖) ^ (m + 1) ≤
      (P : ℝ) ^ m * ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ (m + 1) := by
    have h := pow_sum_div_card_le_sum_pow (s := Icc 1 P) (f := fun x => ‖Tsum α k P x‖)
      (fun _ _ => norm_nonneg _) m
    have hc : ((Icc 1 P).card : ℝ) = P := by simp
    rw [hc, div_le_iff₀ (by positivity)] at h
    linarith
  have hV0 : 0 ≤ ∑ μ ∈ Timg, ν μ * a μ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hS1 : ‖S‖ ^ (m + 1) ≤ (P : ℝ) ^ m * ∑ μ ∈ Timg, ν μ * a μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hS _).trans
      (hU.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
  have hH := holder_aux Timg ν a (fun μ _ => Nat.cast_nonneg _) (fun μ _ => norm_nonneg _) m
  have hZ : ∑ μ ∈ Timg, a μ ^ (2 * (m + 1)) ≤ (vinoJ (m + 1) k P : ℝ) * D :=
    sum_norm_le_J α k P (m + 1) ζ hζ (by omega)
  have hν1 : ∑ μ ∈ Timg, ν μ = (P : ℝ) ^ (m + 1) := sum_nu (m + 1) k P
  have hν2 : ∑ μ ∈ Timg, ν μ ^ 2 = (vinoJ (m + 1) k P : ℝ) := sum_nu_sq (m + 1) k P
  rw [hν1, hν2] at hH
  have hJ0 : (0 : ℝ) ≤ vinoJ (m + 1) k P := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have e : (P : ℝ) ^ (4 * (m + 1) * (m + 1 - 1)) =
      (P : ℝ) ^ (m * (2 * (m + 1))) * ((P : ℝ) ^ (m + 1)) ^ (2 * m) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel]
    congr 1
    ring
  calc ‖S‖ ^ (2 * (m + 1) ^ 2) = (‖S‖ ^ (m + 1)) ^ (2 * (m + 1)) := by
        rw [← pow_mul]; ring_nf
    _ ≤ ((P : ℝ) ^ m * ∑ μ ∈ Timg, ν μ * a μ) ^ (2 * (m + 1)) :=
        pow_le_pow_left₀ (by positivity) hS1 _
    _ = (P : ℝ) ^ (m * (2 * (m + 1))) * (∑ μ ∈ Timg, ν μ * a μ) ^ (2 * (m + 1)) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ (P : ℝ) ^ (m * (2 * (m + 1))) * (((P : ℝ) ^ (m + 1)) ^ (2 * m) *
          (vinoJ (m + 1) k P : ℝ) * ((vinoJ (m + 1) k P : ℝ) * D)) := by
        refine mul_le_mul_of_nonneg_left (hH.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = _ := by rw [e]; ring

end Singmaster
