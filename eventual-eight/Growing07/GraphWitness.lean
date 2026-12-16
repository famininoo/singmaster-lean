import Growing07.GraphVector
import Growing07.ProbePolar

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical Matrix

variable {σ I α β Row Col : Type} [Fintype σ] [Fintype I] [DecidableEq I]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {r e D d b : ℝ} {A : I → σ → ℤ}
variable {S : Set (σ → W p s (ZMod p))} {z : α → σ → W p s (ZMod p)}
variable {L : β → σ →₀ ℕ} {h : MvPolynomial σ (ZMod p)}
variable {T₁ T₂ : Finset (σ →₀ ℕ)}

abbrev Mask (s p : ℕ) [Fact p.Prime] := G (Fin 4) s (W p s (ZMod p))

local notation "V₀" => Ambient (Fin 4) s p D
local notation "B₀" => Aperture (Fin 4) s p d
local notation "S₀" => largeMonomials (Fin 4) s p D
local notation "T₀" => smallMonomials (Fin 4) s p d

def Reads [Fintype Row] (F : Dec (Fin 4) I (ZMod p) Row Col p s D d)
    (b : ℝ) (m : I → Mask s p) (x : Row → ZMod p) (y : Col → ZMod p) : Prop :=
  ∀ J : Finset I, (J.card:ℝ) ≤ b*Fintype.card I →
    ∀ v : I → V₀ → ZMod p, (∀ i ∉ J, v i ∈ (frame S₀ T₀ (m i)).mulVecLin.range) →
      F *ᵥ wired v x = wired (fun i => tests S₀ T₀ (ZMod p) *ᵥ v i) y

open Probes
/-- One common decoder for all true and all auxiliary labels.
The output masks need not be integral or Teichmüller lifts. -/
def Robust (A : I → σ → ℤ) (S : Set (σ → W p s (ZMod p)))
    (z : α → σ → W p s (ZMod p)) (L : β → σ →₀ ℕ) (h : MvPolynomial σ (ZMod p))
    (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)) (D d b : ℝ) : Prop :=
  ∀ c : W p s (ZMod p), IsUnit c → ∀ g : I → Mask s p,
    ∃ F : Dec (Fin 4) I (ZMod p) (↥T₁ ⊕ ↥T₂) (α×β) p s D d,
      (∀ a : α×β, Reads F b (shifted c g (polarCenter A (z a.1)))
        (firstProbe T₁ T₂ (center (z a.1)) (L a.2)) (fun a' => if a' = a then 1 else 0)) ∧
      (∀ ζ ∈ S, ∀ k : σ →₀ ℕ, k.degree ≤ J →
        Reads F b (shifted c g (polarCenter A ζ))
          (firstProbe T₁ T₂ (center ζ) k - secondProbe T₁ T₂ h (center ζ) k) 0)

theorem robust_of_polar [Fintype α] [Fintype β]
    (hd : 0 ≤ d) (he : 0 ≤ e) (hDE : s*d + s*e ≤ D)
    (hr : (d+b*D)*Fintype.card I ≤ r)
    (u : PolarWMatrix A S z L h r e J T₁ T₂) :
    Robust A S z L h J T₁ T₂ D d b := by
  obtain ⟨M,hM,ht,ha⟩ := u
  intro c hc g
  obtain ⟨v,hv⟩ := hc.exists_left_inv
  have hs : (s:ℝ)*d ≤ D := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he)).trans hDE
  refine ⟨decoder hs v g M,?_,?_⟩
  · intro a
    apply decoder_vector v c hv hd he hs hDE hr g _ (M:=M) hM
    intro a'
    simpa only [apply_ite C,map_one,map_zero] using ht a' a
  · intro ζ hζ k hk
    apply decoder_vector v c hv hd he hs hDE hr g _ (M:=M) hM
    intro a
    simp only [Pi.sub_apply,Pi.zero_apply,map_sub,map_zero,mul_sub,Finset.sum_sub_distrib,
      Jet,sub_zero]
    simpa only [Jet,map_sub] using ha ζ hζ k hk a

end Singmaster.Growing.Graph
