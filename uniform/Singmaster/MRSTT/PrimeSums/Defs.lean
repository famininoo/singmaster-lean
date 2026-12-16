-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Statements
import Singmaster.MRSTT.Vaughan

/-!
# Vocabulary for the proof of `PrimeEquidistribution`

Definitions shared by the files `PrimeSums*.lean`, which prove MRSTT Proposition 1.12 (i) in the
form `PrimeEquidistribution` from `ExpSumIntegersEstimate`:

* the window `[P, P + P / log^{100} P]`, the phase `N / t + M / t ^ j`, the size
  `F = |N| / P + |M| / P ^ j`;
* the weighted sums `winSum P N M j f = ∑_{n ∈ window} f(n) e(N / n + M / n ^ j)`;
* the three arithmetic functions of Vaughan's identity with `y = z = P ^ (1/3)`;
* `IntSumBound`, `PairBound`, `BlockBound`: the interface between the exponential sums over
  integers (MRSTT Proposition 4.2) and the Type I / Type II estimates.
-/

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The length `P / log^{100} P` of the window. -/
noncomputable def winLen (P : ℝ) : ℝ := P / Real.log P ^ (100 : ℝ)

/-- The integers in `[P, P + P / log^{100} P]`. -/
noncomputable def intWindow (P : ℝ) : Finset ℕ := Finset.Icc ⌈P⌉₊ ⌊P + winLen P⌋₊

/-- The phase `N / t + M / t ^ j`. -/
noncomputable def phaseF (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ := N / t + M / t ^ j

/-- The size `F = |N| / P + |M| / P ^ j` of the phase. -/
noncomputable def sizeF (P N M : ℝ) (j : ℕ) : ℝ := |N| / P + |M| / P ^ j

/-- `∑_{n ∈ window} f(n) e(N / n + M / n ^ j)`. -/
noncomputable def winSum (P N M : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ intWindow P, ((f n : ℝ) : ℂ) * eC (phaseF N M j n)

/-- `∫_P^{P + L} e(N / t + M / t ^ j) dt`. -/
noncomputable def phaseInt (P N M : ℝ) (j : ℕ) : ℂ :=
  ∫ t in P..(P + winLen P), eC (phaseF N M j t)

theorem primeWindow_eq (P : ℝ) : primeWindow P = (intWindow P).filter Nat.Prime := rfl

/-- The Vaughan parameter `y = z = P ^ (1/3)`. -/
noncomputable def vY (P : ℝ) : ℝ := P ^ (1 / 3 : ℝ)

/-- `μ_{≤y} * log`. -/
noncomputable def vT1 (P : ℝ) : ArithmeticFunction ℝ :=
  truncLE (μ : ArithmeticFunction ℝ) (vY P) * ArithmeticFunction.log

/-- `μ_{≤y} * Λ_{≤z}`, supported on `[1, P ^ (2/3)]`, bounded by `log`. -/
noncomputable def vA (P : ℝ) : ArithmeticFunction ℝ :=
  truncLE (μ : ArithmeticFunction ℝ) (vY P) * truncLE Λ (vY P)

/-- `μ_{>y} = μ - μ_{≤y}`. -/
noncomputable def vB (P : ℝ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) (vY P)

/-- `1 * Λ_{>z}`, supported on `k > z`, bounded by `log`. -/
noncomputable def vC (P : ℝ) : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ (vY P))

/-- **The exponential sum estimate over integers, in the form used for Vaughan's identity.**
With `X ∈ [P ^ (1/3), P]` the hypotheses of `ExpSumIntegersEstimate` hold for the scale `X`
(all logarithms are those of `P`, which are within a factor `3` of those of `X`). The
summation variable is a natural number. -/
def IntSumBound (ε A c B C P₁ : ℝ) : Prop :=
  ∀ (P X N M a b : ℝ) (j : ℕ), P₁ ≤ P → 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    P ^ (1 / 3 : ℝ) ≤ X → X ≤ P → X ≤ a → a ≤ b → b ≤ X + X / Real.log P ^ (100 : ℝ) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
      C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log P ^ (B * A) +
        X / Real.log P ^ A)

/-- **The pair estimate of the Type II sums**: for `k, k'` in the (short) range of cofactors of
the block `[K, K (1 + δ)]`, `δ = log^{-100} P`, the sum over `m` in a subinterval of the block of
`e(f(m k) - f(m k'))` has the saving `(1 + F |k - k'| / (4 P / K)) ^ (-c)`. -/
def PairBound (ε A c B C P₁ : ℝ) : Prop :=
  ∀ (P N M K a₁ b₁ : ℝ) (j k k' : ℕ), P₁ ≤ P → 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    P ^ (1 / 3 : ℝ) ≤ K → K ≤ P → K ≤ a₁ → a₁ ≤ b₁ →
    b₁ ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ)) →
    P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) ≤ k → (k : ℝ) ≤ (P + winLen P) / K →
    P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) ≤ k' → (k' : ℝ) ≤ (P + winLen P) / K →
    ‖∑ m ∈ (Finset.Icc ⌈a₁⌉₊ ⌊b₁⌋₊).filter (fun m : ℕ =>
          P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
          P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P),
        eC (phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k'))‖ ≤
      C * (K * (1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K))) ^ (-c) *
          Real.log P ^ (B * A) + K / Real.log P ^ A)

/-- **The block estimate of the Type II sums**: a block of multipliers `m ∈ [m₀, m₁)` inside
`[K, K (1 + δ)]`, with cofactors `k` in the short range determined by the block, and arbitrary
bounded coefficients, has the saving `(1 + F) ^ (-c/2)`. -/
def BlockBound (ε A c B C₃ P₂ : ℝ) : Prop :=
  ∀ (P N M K : ℝ) (j m₀ m₁ : ℕ) (β γ : ℕ → ℂ), P₂ ≤ P → 2 ≤ j →
    (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    1 ≤ sizeF P N M j → P ^ (1 / 3 : ℝ) ≤ K → K ≤ 2 * P ^ (2 / 3 : ℝ) → K ≤ m₀ →
    (m₁ : ℝ) - 1 ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ)) →
    (∀ m, ‖β m‖ ≤ 1) → (∀ k, ‖γ k‖ ≤ 2 * Real.log P) →
    ‖∑ m ∈ Finset.Ico m₀ m₁, ∑ k ∈ Finset.Icc ⌈P / (K * (1 + 1 / Real.log P ^ (100 : ℝ)))⌉₊
        ⌊(P + winLen P) / K⌋₊,
      β m * γ k * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        eC (phaseF N M j ((m : ℝ) * k)) else 0)‖ ≤
      C₃ * (P / Real.log P ^ (100 : ℝ)) * Real.log P *
        ((1 + sizeF P N M j) ^ (-(c / 2)) * Real.log P ^ (B * A) + 1 / Real.log P ^ (A / 2))

theorem winLen_nonneg {P : ℝ} (hP : 1 ≤ P) : 0 ≤ winLen P :=
  div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hP) _)

theorem mem_intWindow {P : ℝ} (hP : 1 ≤ P) {n : ℕ} :
    n ∈ intWindow P ↔ P ≤ n ∧ (n : ℝ) ≤ P + winLen P := by
  have h0 : 0 ≤ P + winLen P := by linarith [winLen_nonneg hP]
  rw [intWindow, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h0]

/-- **Bilinear form of a Dirichlet convolution over the window**: both factors range over the
box `[1, ⌊P + L⌋]`, and the pair `(m, k)` contributes when `m k` lies in the window. -/
theorem winSum_mul {P : ℝ} (hP : 1 ≤ P) (N M : ℝ) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    winSum P N M j (f * g) =
      ∑ m ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, ∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊,
        ((f m * g k : ℝ) : ℂ) * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
          eC (phaseF N M j ((m : ℝ) * k)) else 0) := by
  set b := ⌊P + winLen P⌋₊ with hb
  have h0 : 0 ≤ P + winLen P := by linarith [winLen_nonneg hP]
  rw [← Finset.sum_product']
  have hrhs : ∑ x ∈ Finset.Icc 1 b ×ˢ Finset.Icc 1 b,
      ((f x.1 * g x.2 : ℝ) : ℂ) * (if P ≤ (x.1 : ℝ) * x.2 ∧ (x.1 : ℝ) * x.2 ≤ P + winLen P then
        eC (phaseF N M j ((x.1 : ℝ) * x.2)) else 0) =
      ∑ x ∈ (Finset.Icc 1 b ×ˢ Finset.Icc 1 b).filter (fun x : ℕ × ℕ => x.1 * x.2 ∈ intWindow P),
        ((f x.1 * g x.2 : ℝ) : ℂ) * eC (phaseF N M j ((x.1 : ℝ) * x.2)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 * x.2 ∈ intWindow P
    · have := (mem_intWindow hP).1 hx
      push_cast at this
      simp only [hx, this, and_self, ↓reduceIte]
    · have hx' : ¬ (P ≤ (x.1 : ℝ) * x.2 ∧ (x.1 : ℝ) * x.2 ≤ P + winLen P) := by
        intro h
        exact hx ((mem_intWindow hP).2 (by push_cast; exact h))
      simp only [hx, hx', ↓reduceIte, mul_zero]
  rw [hrhs, ← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2)
    (t := intWindow P) (fun x hx => (Finset.mem_filter.1 hx).2)]
  unfold winSum
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by
    have := ((mem_intWindow hP).1 hn).1
    have h1 : (0 : ℝ) < n := by linarith
    exact_mod_cast h1
  have hnb : n ≤ b := by
    have := ((mem_intWindow hP).1 hn).2
    rw [hb]
    exact Nat.le_floor this
  have hfib : ((Finset.Icc 1 b ×ˢ Finset.Icc 1 b).filter
      (fun x : ℕ × ℕ => x.1 * x.2 ∈ intWindow P)).filter (fun x : ℕ × ℕ => x.1 * x.2 = n) =
      Nat.divisorsAntidiagonal n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      have hx1 : x.1 ≠ 0 := fun h0 => by simp [h0] at h; omega
      have hx2 : x.2 ≠ 0 := fun h0 => by simp [h0] at h; omega
      have h1 : x.1 ≤ n := h ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx2)
      have h2 : x.2 ≤ n := h ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx1)
      exact ⟨⟨⟨⟨Nat.pos_of_ne_zero hx1, by omega⟩, Nat.pos_of_ne_zero hx2, by omega⟩, h ▸ hn⟩, h⟩
  rw [hfib, ArithmeticFunction.mul_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have : (x.1 : ℝ) * x.2 = n := by exact_mod_cast hx.1
  rw [this]

end Singmaster
