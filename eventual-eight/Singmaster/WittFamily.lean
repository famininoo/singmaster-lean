import Singmaster.WittBound
import Singmaster.WittDigit
import OAI.NumberTheory.ABC.Split.Displacement

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ τ K : Type*} [CommRing K] {p s : ℕ}

private theorem real_weight_sum {η : Type*} [Fintype η] [DecidableEq η]
    (w : η → ℝ) (a : η →₀ ℕ) :
    Finsupp.weight w a = ∑ j, (a j:ℝ)*w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [nsmul_eq_mul]

section Rate
variable [Fintype σ] [DecidableEq σ]

private theorem weight_axis_eq_sum (p : ℕ) (i : σ) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (wAxis p i) a = ∑ j, (a (i,j):ℝ)*wt p (i,j) := by
  rw [real_weight_sum, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [wAxis,scaledWt]
  · intro x _ hxi
    simp [wAxis,scaledWt,hxi]
  · simp

/-- Scaled total weight is the sum of the rate-weighted axis counts. -/
theorem weight_scaledWt_eq_sum_axes (p : ℕ) (w : σ → ℝ) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (scaledWt p w) a =
      ∑ i, w i * Finsupp.weight (wAxis p i) a := by
  rw [real_weight_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_axis_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold scaledWt
  ring

/-- A box bound gives the associated linear rate bound. -/
theorem WBox.deg_scaledWt_of_rates {m : σ → ℕ} {d : ℝ} {f : WP σ s K}
    (hf : WBox p m d f) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Deg (scaledWt p w) (d * ∑ i, w i*(m i:ℝ)) f := by
  intro a ha
  rw [weight_scaledWt_eq_sum_axes, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ w i * (d*m i) := mul_le_mul_of_nonneg_left (hf.axis i a ha) (hw i)
    _ = _ := by ring

/-- Vector substitution preserves the resulting rate bound. -/
theorem WBox.deg_waeval_scaledWt_of_rates {m : σ → ℕ} {d : ℝ} {f : WP σ s K}
    (hf : WBox p m d f) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : τ → ℝ) (H : σ → W p s (WP τ s K))
    (hH : ∀ i, WDeg (scaledWt p v) (w i) (H i)) :
    Deg (scaledWt p v) (d * ∑ i, w i*(m i:ℝ)) (waeval H f) :=
  (hf.deg_scaledWt_of_rates w hw).waeval_scaled hH

end Rate

/-- No finite-index or rate assumptions are needed for the energy
part of vector substitution. -/
theorem deg_energy_waeval_of_wEnergy {d : ℝ} {f : WP σ s K}
    (hf : Deg (energy p) d f) (H : σ → W p s (WP τ s K))
    (hH : ∀ i, WEnergy (energy p) (H i)) :
    Deg (energy p) d (waeval H f) :=
  hf.waeval_energy hH

/-- The same energy statement when the source has a box bound. -/
theorem WBox.deg_energy_waeval [DecidableEq σ] {m : σ → ℕ} {d : ℝ}
    {f : WP σ s K} (hf : WBox p m d f) (H : σ → W p s (WP τ s K))
    (hH : ∀ i, WEnergy (energy p) (H i)) :
    Deg (energy p) d (waeval H f) :=
  deg_energy_waeval_of_wEnergy hf.en H hH

/-- The base digit polynomial commutes with the power substitution because
the digit expression has coefficient one. -/
theorem wDigits_base_pow [Fact p.Prime] [NeZero s] [CharP K p] {k : ℕ}
    (θ : σ) (d : Fin k → σ) (D : ℕ) :
    W.base (wDigits K p s θ d)^(D*p^(s-1)) =
      aeval (Split.basePow (K := K) p s) ((digitPoly K θ d)^D) := by
  rw [Nat.mul_comm D, pow_mul, map_pow]
  congr 1
  simp only [wDigits,digitPoly,map_sum,map_mul,map_pow,base_wx,aeval_X,Split.basePow]
  rw [sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  congr 1
  rw [← pow_mul, ← pow_mul, mul_comm i.val]

end Singmaster
