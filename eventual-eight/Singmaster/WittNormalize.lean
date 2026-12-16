import OAI.NumberTheory.ABC.Split.Pairing
import OAI.NumberTheory.ABC.Witt.JetInverse

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial

/-- Any weight bounded above by one is controlled by ordinary total degree.
No lower bound on the weight is needed. -/
theorem deg_of_totalDegree_le {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {J : ℕ} (hJ : f.totalDegree ≤ J)
    {w : σ → ℝ} (hw : ∀ i, w i ≤ 1) : Deg w (J:ℝ) f := by
  exact ((deg_one_nat_iff J).mpr hJ).mono_weight hw

/-- At a center where the Witt factor has nonzero value, normalize a
chosen ordinary target monomial, with simultaneous weighted bounds. -/
theorem exists_witt_normalization {σ K : Type*} [Field K]
    {p s : ℕ} [Fact p.Prime] (f : WP σ s K) (ζ : σ → W p s K)
    (d : ℝ) (J : ℕ) (x : σ → K) (hf : waeval ζ f ≠ 0)
    (m : σ →₀ ℕ) (hm : m.degree ≤ J) :
    ∃ V : Split.Mixed σ s K, Split.WittDeg p d V ∧
      (∀ w : σ → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Deg w (J:ℝ) V) ∧
      Split.Rect ζ d J (C f * Split.ordShift x V) (monomial m 1) := by
  obtain ⟨Q,hQ,hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hf) d
  let mon : Mon σ J := ⟨m,hm⟩
  obtain ⟨V,hV,hJ,hrect⟩ := Split.normalizes_witt (J := J) hQ hinv x mon
  exact ⟨V,hV,fun _ _ hw => deg_of_totalDegree_le hJ hw,hrect⟩

end Singmaster
