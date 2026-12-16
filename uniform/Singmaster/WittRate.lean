import Singmaster.WittCertificate
import Singmaster.WittBound
import Singmaster.WittTail
import OAI.NumberTheory.ABC.Witt.Eval

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Embedding into generalized Witt axes preserves exactly the pulled-back
rate bound, even for a non-injective map of indices. -/
theorem deg_scaledWt_waeval_wx {ι σ : Type*} (w : σ → ℝ) (x : ι → σ)
    {d : ℝ} {f : WP ι s K} (hf : Deg (scaledWt p (w ∘ x)) d f) :
    Deg (scaledWt p w) d (waeval (p := p) (fun j => wx (R := K) (s := s) (x j)) f) :=
  hf.waeval_scaled fun _ => WDeg.wx_scaled

/-- Evaluating an embedded polynomial means evaluating on the chosen axes. -/
theorem waeval_waeval_wx {ι σ A : Type*} [CommRing A] [Algebra K A]
    (x : ι → σ) (ζ : σ → W p s A) (f : WP ι s K) :
    waeval ζ (waeval (p := p) (fun j => wx (R := K) (s := s) (x j)) f) = waeval (ζ ∘ x) f := by
  simp only [algHom_waeval, map_waeval_wx, Function.comp_def]

variable [NeZero s]

omit [Fact p.Prime] in
/-- The ordinary base variable power has one unit of rate per power. -/
theorem deg_scaledWt_base_pow {σ : Type*} (w : σ → ℝ) (g : σ) (j : ℕ)
    (hg : w g = 1) :
    Deg (scaledWt p w) (j:ℝ) ((X (g,(0:Fin s)) : WP σ s K)^j) := by
  have he : scaledWt p w (g,(0:Fin s)) = 1 := by simp [scaledWt,wt,hg]
  have hh := (Deg.X (show scaledWt p w (g,(0:Fin s)) ≤ 1 by rw [he])
    (R := K)).pow j
  simpa only [mul_one] using hh

theorem wBox_base_pow {σ : Type*} [DecidableEq σ] (M : σ → ℕ) (g : σ) (j : ℕ)
    (hg : 1 ≤ M g) :
    WBox p M (j:ℝ) ((X (g,(0:Fin s)) : WP σ s K)^j) := by
  have h := ((WBound.wx (p := p) (s := s) (K := K) g hg).base (show (0:ℝ) ≤ 1 by norm_num)).pow j
  simpa [base_wx] using h

section Source
variable {L : Type*} [Field L] {q : ℕ} {n : Fin 2 → ℕ} {f : WP (Fin 2) s L}

/-- Translation and invariant differentiation preserve the original
per-axis source bound; weighting the two axes gives the rate estimate. -/
theorem WittSource.deg_scaledWt_shift_invDeriv (hf : WittSource p n q f)
    (u : Fin 2 → W p s L) (a : Fin 2 × Fin s →₀ ℕ)
    (v : Fin 2 → ℝ) {c : ℝ} (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i*n i ≤ c) :
    Deg (scaledWt p v) (4*q*c*(p:ℝ)^(s-1)) (shift u (invDeriv p a f)) := by
  have hAxis (i : Fin 2) :
      Deg (wAxis p i) (2*q*(p:ℝ)^(s-1)*n i) (shift u (invDeriv p a f)) := by
    have hh := ((hf.axis i).invDeriv_scaled a).mono
      (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))
    exact hh.shift_scaled (fun _ => by split <;> norm_num) u
  intro t ht
  rw [weight_scaledWt_two_axes]
  have h0 := hAxis 0 t ht
  have h1 := hAxis 1 t ht
  change Finsupp.weight (wAxis p 0) t ≤ _ at h0
  change Finsupp.weight (wAxis p 1) t ≤ _ at h1
  rw [wAxis_zero_eq_xWt] at h0
  rw [wAxis_one_eq_yWt] at h1
  have hz := add_le_add (mul_le_mul_of_nonneg_left h0 (hv 0)) (mul_le_mul_of_nonneg_left h1 (hv 1))
  have hn : 0 ≤ 2*(q:ℝ)*(p:ℝ)^(s-1) := by positivity
  have hh := mul_le_mul_of_nonneg_left (add_le_add (hc 0) (hc 1)) hn
  refine hz.trans ?_
  nlinarith only [hh]

end Source
end Singmaster
