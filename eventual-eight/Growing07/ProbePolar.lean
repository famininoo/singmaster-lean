import Growing07.WittMatrix
import OAI.NumberTheory.ABC.Polar

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {σ I α β : Type} [Fintype σ] [DecidableEq I]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {A : I → σ → ℤ}
variable {S : Set (σ → W p s (ZMod p))} {z : α → σ → W p s (ZMod p)}
variable {L : β → σ →₀ ℕ} {h : MvPolynomial σ (ZMod p)}
variable {D E E' d : ℝ} {T₁ T₂ : Finset (σ →₀ ℕ)}

/-- The Witt centers after encoding; the ordinary probe coordinates are unchanged. -/
def polarCenter (A : I → σ → ℤ) (z : σ → W p s (ZMod p)) : I → W p s (ZMod p) :=
  fun i => ∑ j, (A i j : W p s (ZMod p)) * z j

/-- Polarized witness matrix with the original probe columns. -/
def PolarWMatrix (A : I → σ → ℤ) (S : Set (σ → W p s (ZMod p)))
    (z : α → σ → W p s (ZMod p)) (L : β → σ →₀ ℕ) (h : MvPolynomial σ (ZMod p))
    (D d : ℝ) (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)) : Prop :=
  ∃ G : Matrix (α×β) (↥T₁ ⊕ ↥T₂) (WP I s (ZMod p)),
    (∀ a r i, Deg (fun x => if x.1 = i then wt p x else 0) d (G a r)) ∧
    (∀ a b : α×β, Jet (polarCenter A (z b.1)) D
      (∑ r, G a r * C (firstProbe T₁ T₂ (center (z b.1)) (L b.2) r))
      (if a = b then 1 else 0)) ∧
    (∀ ζ ∈ S, ∀ k : σ →₀ ℕ, k.degree ≤ J → ∀ a, Jet (polarCenter A ζ) D
      (∑ r, G a r * C (firstProbe T₁ T₂ (center ζ) k r))
      (∑ r, G a r * C (secondProbe T₁ T₂ h (center ζ) k r)))

theorem polarWMatrix_of_wMatrix (P : Polar.Polarization A p s E' d)
    (hE : 0 ≤ E) (hEE : E ≤ E') (H : WMatrix S z L h D E J T₁ T₂) :
    PolarWMatrix A S z L h D d J T₁ T₂ := by
  obtain ⟨G, hdeg, htrue, heq⟩ := H
  have hsum (a : α×β) (c : (↥T₁ ⊕ ↥T₂) → ZMod p) :
      Deg (wt p) E' (∑ r, G a r * C (c r)) := by
    apply Deg.sum
    intro r _
    rw [mul_comm]
    exact ((hdeg a r).mono hEE).C_mul _
  have hT (a : α×β) (c : (↥T₁ ⊕ ↥T₂) → ZMod p) :
      P.T (∑ r, G a r * C (c r)) = ∑ r, P.T (G a r) * C (c r) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm (G a r), mul_comm (P.T (G a r)), ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  refine ⟨fun a r => P.T (G a r), fun a r i => P.deg (G a r) i, ?_, ?_⟩
  · intro a b
    have hd : Deg (wt p) E' (if a = b then 1 else (0 : WP σ s (ZMod p))) := by
      split
      · exact Deg.one (hE.trans hEE)
      · exact Deg.zero
    have h01 : P.T (if a = b then 1 else 0) = if a = b then 1 else 0 := by
      split <;> simp [P.one]
    unfold polarCenter
    simpa only [ hT, h01] using P.jet (hsum a _) hd (htrue a b)
  · intro ζ hζ k hk a
    unfold polarCenter
    simpa only [ hT] using P.jet (hsum a _) (hsum a _) (heq ζ hζ k hk a)

/-- For sufficiently large prime characteristic, any witness within the
polarization input budget polarizes, uniformly in the choice of probes. -/
theorem eventually_polarWMatrix_of_wMatrix [Fintype I] [Nonempty I]
    {q : ℕ} (hq : 2 ≤ q) (hA : Polar.Moments A) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime]
      (S : Set (σ → W p s (ZMod p))) (z : α → σ → W p s (ZMod p))
      (L : β → σ →₀ ℕ) (h : MvPolynomial σ (ZMod p)) (D E : ℝ)
      (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)),
      0 ≤ E → E ≤ (Fintype.card I : ℝ) * q * (p : ℝ) ^ (s-1) / 10000 →
      WMatrix S z L h D E J T₁ T₂ →
      PolarWMatrix A S z L h D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) J T₁ T₂ := by
  filter_upwards [Polar.polar hA (NeZero.pos s) hq] with p hp
  intro hp' S z L h D E J T₁ T₂ hE hEE H
  obtain ⟨P⟩ := @hp hp'
  exact polarWMatrix_of_wMatrix P hE hEE H

end Singmaster.Growing.Probes
