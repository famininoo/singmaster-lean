-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-!
# Vinogradov's exponential sum estimate: shared definitions and interfaces

This file fixes the vocabulary of the formalization of Iwaniec–Kowalski, Theorem 8.25
(Lemma 4.1 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen), proved in `Vinogradov*.lean`.

* `vinoE` is `e(x) = exp (2 π i x)`.
* `vinoCount ℓ k P σ` counts the solutions `y, z ∈ [1, P]^ℓ` of the system
  `∑ y_h^j - ∑ z_h^j = σ_j` (`1 ≤ j ≤ k`); `vinoJ ℓ k P = J_{ℓ,k}(P)` is the case `σ = 0`
  (IK (8.73)).
* `vinoD α X` is the sum `∑_{|s| ≤ X} |∑_{1 ≤ t ≤ X} e(α s t)|` of IK Step VI.
* The `Prop`s `VinoPadic`, `VinoMVT`, `VinoHolder`, `VinoDBound` are the four ingredients of
  the proof (IK Corollary 8.23, Theorem 8.21, (8.76), (8.88)), each proved in its own file.
-/

namespace Singmaster

open Finset
open scoped Real

/-- `e(x) = exp (2 π i x)`. -/
noncomputable def vinoE (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_vinoE (x : ℝ) : ‖vinoE x‖ = 1 := by
  rw [vinoE, show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_vinoE_sub_le (x y : ℝ) : ‖vinoE x - vinoE y‖ ≤ 2 * π * |x - y| := by
  have h : vinoE x - vinoE y = vinoE y * (Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ))
      - 1) := by
    rw [mul_sub, mul_one, vinoE, vinoE, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, norm_vinoE, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem vinoE_add (x y : ℝ) : vinoE (x + y) = vinoE x * vinoE y := by
  rw [vinoE, vinoE, vinoE, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem vinoE_zero : vinoE 0 = 1 := by simp [vinoE]

theorem vinoE_neg (x : ℝ) : vinoE (-x) = (starRingEnd ℂ) (vinoE x) := by
  rw [vinoE, vinoE, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  push_cast
  ring

theorem vinoE_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    vinoE (∑ i ∈ s, f i) = ∏ i ∈ s, vinoE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vinoE_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, vinoE_add, ih]

/-- The box `[1, P]^ℓ` of `ℓ`-tuples of positive integers. -/
def vinoBox (ℓ P : ℕ) : Finset (Fin ℓ → ℕ) := Fintype.piFinset fun _ => Icc 1 P

/-- The power sum `∑_h y_h ^ j`. -/
def vinoPow (ℓ : ℕ) (y : Fin ℓ → ℕ) (j : ℕ) : ℕ := ∑ h, y h ^ j

open scoped Classical in
/-- The number of `(y, z) ∈ [1, P]^ℓ × [1, P]^ℓ` with `∑ y_h^j - ∑ z_h^j = σ j` for
`1 ≤ j ≤ k`. -/
noncomputable def vinoCount (ℓ k P : ℕ) (σ : ℕ → ℤ) : ℕ :=
  ((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter fun p =>
    ∀ j ∈ Icc 1 k, (vinoPow ℓ p.1 j : ℤ) - vinoPow ℓ p.2 j = σ j).card

/-- `J_{ℓ,k}(P)`: the number of solutions of the system (8.73) of IK, i.e.
`y_1^j + … + y_ℓ^j = z_1^j + … + z_ℓ^j` for `1 ≤ j ≤ k`, in integers `1 ≤ y_h, z_h ≤ P`. -/
noncomputable def vinoJ (ℓ k P : ℕ) : ℕ := vinoCount ℓ k P fun _ => 0

/-- `∑_{|s| ≤ X} |∑_{1 ≤ t ≤ X} e(α s t)|` (IK, Step VI). -/
noncomputable def vinoD (α : ℝ) (X : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(X : ℤ)) X, ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (α * s * t)‖

open scoped Classical in
/-- The set of `x : Fin (k + k) → ℤ` with entries in `(X, X + P]` such that the first `k` entries
are pairwise distinct modulo `p` and `∑_{h<k} (x_h^m - x_{k+h}^m) ≡ 0 (mod p^m)` for
`1 ≤ m ≤ k` (IK (8.82)). -/
noncomputable def vinoPadicSet (k p P : ℕ) (X : ℤ) : Finset (Fin (k + k) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (k + k) => Ioc X (X + P)).filter fun x =>
    (∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ x (Fin.castAdd k h₁) - x (Fin.castAdd k h₂)) ∧
    ∀ m ∈ Icc 1 k, (p : ℤ) ^ m ∣
      ∑ h : Fin k, (x (Fin.castAdd k h) ^ m - x (Fin.natAdd k h) ^ m)

/-- **IK Corollary 8.23** (the `p`-adic count): for a prime `p > k`,
`U_{k,p}(P) ≤ k! (p^k + P)^k P^k p^{-k(k+1)/2}`. -/
def VinoPadic : Prop :=
  ∀ (k p P : ℕ) (X : ℤ), p.Prime → k < p →
    ((vinoPadicSet k p P X).card : ℝ) ≤
      (k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k / (p : ℝ) ^ (k * (k + 1) / 2)

/-- **IK Theorem 8.21** (Vinogradov's mean value theorem, classical form, with absolute
constants `C₁, C₂` in place of IK's `2^4` and `1`): for `k ≥ 2`, `m ≥ 1`, `ℓ ≥ k (k + m)` and
`P ≥ k ^ (C₂ k (1 - 1/k)^(-m))`,
`J_{ℓ,k}(P) ≤ C₁^(ℓ m) P^(2ℓ - k(k+1)/2 + (k(k+1)/2) (1 - 1/k)^m)`. -/
def VinoMVT : Prop :=
  ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ k m ℓ P : ℕ, 2 ≤ k → 1 ≤ m → k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ C₁ ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

/-- **IK (8.76)** (Vinogradov's Hölder step, with the linear sums left as `vinoD`):
for `S = ∑_{x,y ≤ P} e(F(xy))`, `F(q) = ∑_{j ≤ k} α_j q^j`,
`|S|^(2ℓ²) ≤ P^(4ℓ(ℓ-1)) J_{ℓ,k}(P)² ∏_{h=1}^k vinoD (α_h) (ℓ P^h)`. -/
def VinoHolder : Prop :=
  ∀ (k ℓ P : ℕ) (α : ℕ → ℝ), 1 ≤ ℓ → 1 ≤ P →
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ^ (2 * ℓ ^ 2) ≤
      (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (vinoJ ℓ k P : ℝ) ^ 2 *
        ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h)

/-- **IK Step VI** (the linear sums): `vinoD α X ≤ 3 X²` trivially and
`vinoD α X ≤ C (|α| X² + |α|⁻¹) log (3 X)` (IK (8.88)). -/
def VinoDBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (X : ℕ), α ≠ 0 → 1 ≤ X →
    vinoD α X ≤ 3 * (X : ℝ) ^ 2 ∧
      vinoD α X ≤ C * (|α| * (X : ℝ) ^ 2 + |α|⁻¹) * Real.log (3 * X)

/-- The vector `(∑ y_h^1, …, ∑ y_h^k)` of the first `k` power sums. -/
def vinoPhi (ℓ k : ℕ) (y : Fin ℓ → ℕ) : Fin k → ℤ := fun j => (vinoPow ℓ y (j + 1) : ℤ)

open scoped Classical in
/-- The number of `y ∈ [1, P]^ℓ` whose power-sum vector is `μ` (the function `ν` of IK,
Step III). -/
noncomputable def vinoNu (ℓ k P : ℕ) (μ : Fin k → ℤ) : ℕ :=
  ((vinoBox ℓ P).filter fun y => vinoPhi ℓ k y = μ).card

theorem vinoCount_eq_sum (ℓ k P : ℕ) (σ : ℕ → ℤ) :
    vinoCount ℓ k P σ = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k),
      vinoNu ℓ k P μ * vinoNu ℓ k P (μ - fun j : Fin k => σ (j + 1)) := by
  classical
  have hcond : ∀ y z : Fin ℓ → ℕ, (∀ j ∈ Icc 1 k, (vinoPow ℓ y j : ℤ) - vinoPow ℓ z j = σ j) ↔
      vinoPhi ℓ k z = vinoPhi ℓ k y - fun j : Fin k => σ (j + 1) := by
    intro y z
    constructor
    · intro h
      funext i
      have := h (i + 1) (by rw [Finset.mem_Icc]; omega)
      simp only [vinoPhi, Pi.sub_apply]
      omega
    · intro h j hj
      rw [Finset.mem_Icc] at hj
      have := congrFun h ⟨j - 1, by omega⟩
      simp only [vinoPhi, Pi.sub_apply] at this
      have e : j - 1 + 1 = j := by omega
      rw [e] at this
      omega
  unfold vinoCount
  rw [Finset.card_filter, Finset.sum_product]
  have h1 : ∀ y ∈ vinoBox ℓ P, (∑ z ∈ vinoBox ℓ P,
      if (∀ j ∈ Icc 1 k, (vinoPow ℓ (y, z).1 j : ℤ) - vinoPow ℓ (y, z).2 j = σ j) then 1 else 0)
      = vinoNu ℓ k P (vinoPhi ℓ k y - fun j : Fin k => σ (j + 1)) := by
    intro y _
    rw [vinoNu, Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hcond]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comp (s := vinoBox ℓ P) (fun μ => vinoNu ℓ k P (μ - fun j : Fin k => σ (j + 1)))
      (vinoPhi ℓ k)]
  simp only [smul_eq_mul]
  rfl

/-- **IK (8.75)**: the number of solutions of the inhomogeneous system is at most the number of
solutions of the homogeneous one. -/
theorem vinoCount_le_vinoJ (ℓ k P : ℕ) (σ : ℕ → ℤ) : vinoCount ℓ k P σ ≤ vinoJ ℓ k P := by
  classical
  set T := (vinoBox ℓ P).image (vinoPhi ℓ k) with hT
  set τ : Fin k → ℤ := fun j => σ (j + 1) with hτ
  have hJ : vinoJ ℓ k P = ∑ μ ∈ T, vinoNu ℓ k P μ ^ 2 := by
    rw [vinoJ, vinoCount_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (μ - fun _ : Fin k => (0 : ℤ)) = μ := by funext; simp
    rw [this, sq]
  rw [hJ, vinoCount_eq_sum]
  set M := vinoNu ℓ k P with hM
  have hzero : ∀ ν, ν ∉ T → M ν = 0 := by
    intro ν hν
    rw [hM, vinoNu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy h
    exact hν (Finset.mem_image.2 ⟨y, hy, h⟩)
  have hb : ∑ μ ∈ T, M (μ - τ) ^ 2 ≤ ∑ μ ∈ T, M μ ^ 2 := by
    have : ∑ μ ∈ T, M (μ - τ) ^ 2 = ∑ ν ∈ T.image (fun μ => μ - τ), M ν ^ 2 :=
      (Finset.sum_image (f := fun ν => M ν ^ 2) (s := T) (g := fun μ => μ - τ)
        (fun a _ b _ h => by simpa using h)).symm
    rw [this]
    refine Finset.sum_le_sum_of_ne_zero fun ν _ hne => ?_
    by_contra hν
    exact hne (by rw [hzero ν hν]; rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T M (fun μ => M (μ - τ))
  have h2 : (∑ μ ∈ T, M μ * M (μ - τ)) ^ 2 ≤ (∑ μ ∈ T, M μ ^ 2) ^ 2 :=
    hcs.trans (by rw [sq (∑ μ ∈ T, M μ ^ 2)]; exact Nat.mul_le_mul_left _ hb)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2

end Singmaster
