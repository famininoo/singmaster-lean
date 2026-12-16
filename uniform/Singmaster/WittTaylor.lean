import Singmaster.WittEnergy
import OAI.NumberTheory.ABC.Witt.Eval

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {ι σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

/-- Weighted Taylor truncation at the prescribed translated center. -/
theorem jet_waeval_add_truncate {f : WP ι s K} (x Δ : ι → W p s (WP σ s K))
    (z : σ → W p s K) (r : ℝ)
    (hΔ : ∀ i, WLow (wt p) 1 (W.map (shift z) (Δ i))) :
    Jet z r (waeval (x+Δ) f)
      (∑ a ∈ (invSupport p f).filter (fun a => Finsupp.weight (wt p) a ≤ r),
        waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) := by
  classical
  rw [Jet, map_sub, waeval_add, map_sum, map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (invSupport p f)
    (fun a => Finsupp.weight (wt p) a ≤ r), add_sub_cancel_left]
  apply High.sum
  intro a ha
  have ha' : r < Finsupp.weight (wt p) a := lt_of_not_ge (Finset.mem_filter.mp ha).2
  rw [map_mul]
  apply High.mul_left _ (wt_nonneg p)
  rw [algHom_waeval]
  exact ((Low.monomial (r := (1:K)) (w := wt p) (m := a) le_rfl).waeval_wt hΔ).high ha'

omit [Fact p.Prime] in
private theorem deg_waeval_wt_mul {w : σ → ℝ} {d e : ℝ} {f : WP ι s K}
    (hd : 0 ≤ d) (hf : Deg (wt p) e f) {x : ι → W p s (MvPolynomial σ K)}
    (hx : ∀ i, WDeg w d (x i)) : Deg w (d*e) (waeval x f) :=
  (hf.scaled hd).waeval hx

/-- Each Taylor term preserves the expected degree bound after substitution. -/
theorem deg_witt_taylor_term {w : σ → ℝ} {d e : ℝ} {f : WP ι s K}
    (hd : 0 ≤ d) (hf : Deg (wt p) e f) (x Δ : ι → W p s (MvPolynomial σ K))
    (hx : ∀ i, WDeg w d (x i)) (hΔ : ∀ i, WDeg w d (Δ i))
    (a : ι × Fin s →₀ ℕ) :
    Deg w (d*e) (waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) := by
  have h₀ := deg_waeval_wt_mul hd (hf.invDeriv a) hx
  have h₁ := deg_waeval_wt_mul hd (Deg.monomial (w := wt p) (m := a) (r := (1:K)) le_rfl) hΔ
  convert h₀.mul h₁ using 1
  ring

/-- The corresponding energy (or energy-shaped) bound for each Taylor term. -/
theorem energy_witt_taylor_term {w : σ → ℝ} {e : ℝ} {f : WP ι s K}
    (hf : Deg (energy p) e f) (x Δ : ι → W p s (MvPolynomial σ K))
    (hx : ∀ i, WEnergy w (x i)) (hΔ : ∀ i, WEnergy w (Δ i))
    (a : ι × Fin s →₀ ℕ) :
    Deg w e (waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) := by
  have h₀ := (hf.invDeriv_energy a).waeval_energy hx
  have h₁ := (Deg.monomial (w := energy p) (m := a) (r := (1:K)) le_rfl).waeval_energy hΔ
  convert h₀.mul h₁ using 1
  ring

end Singmaster
