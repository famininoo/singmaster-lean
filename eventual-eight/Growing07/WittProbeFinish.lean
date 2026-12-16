import Growing07.WittProbeSite
import Singmaster.WittRate
import Singmaster.WittDouble
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}
local notation "P" => p^(s-1)
local notation "Pℝ" => ((p:ℝ)^(s-1))
local notation "A" => wElimCost s q
local notation "b" => 200*q
local notation "D" => t+wElimCost s q
local notation "N" => ![m,n]

local notation "C₀" => wProbeCost s q t
local notation "Cᵣ" => wKeepCost s q t
local notation "Ω" => wCenters p s K x g y N
local notation "δ" => ((t:ℝ)-1/2)
local notation "E" => (w ∘ x)
local notation "Done" => WProbe Ω M g w ζ (t+b) C₀

namespace WProbeSite
variable (u : WProbeSite p s q t m n x y g M w ρ η)
include u

/-- Insert one base power and the two designated axes. -/
theorem finish (hg : W.base (ζ g) ≠ 0) (j d : ℕ) (e : ℝ)
    (hd : j+d ≤ C₀) (he : (j:ℝ)+e ≤ (↑(t+b):ℝ)-1/2)
    (hF : WBox p N ((d:ℝ)*Pℝ) F) (hE : Deg (scaledWt p E) (e*Pℝ) F)
    (hζ : waeval (ζ ∘ x) F ≠ 0)
    (hJ : JetFactor Ω M g ((t+b)*P) (Pℝ/2) ((C₀:ℝ)*Pℝ)
      (X (g,(0:Fin s))^(j*P) * waeval (p := p) (fun i => wx (x i)) F)) :
    Done := by
  refine ⟨_,?_,?_,?_,hJ⟩
  · rw [map_mul,map_pow,waeval_X,waeval_waeval_wx]
    exact mul_ne_zero (pow_ne_zero _ (show (ζ g).slot 0 ≠ 0 from hg)) hζ
  · refine ((wBox_base_pow M g (j*P) u.hg).mul
      (hF.waeval_axes (by positivity) u.hx u.hm)).mono ?_
    rw [Nat.cast_mul,Nat.cast_pow,← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  · refine ((deg_scaledWt_base_pow w g (j*P) u.hwg).mul
      (deg_scaledWt_waeval_wx w x hE)).mono ?_
    rw [Nat.cast_mul,Nat.cast_pow,← add_mul]
    exact mul_le_mul_of_nonneg_right he (by positivity)

variable [CharP K p]
theorem direct (hg : W.base (ζ g) ≠ 0)
    (hf : WittSource p N q F)
    (a : Fin 2 × Fin s →₀ ℕ)
    (ha : Finsupp.weight (wt p) a ≤ 4*s*Pℝ)
    (i : Fin 2 → ℕ) (hi : ∀ j, i j ≤ 4*N j)
    (hne : waeval (ζ ∘ x) (shift (fun j => (i j : W p s K)) (invDeriv p a F)) ≠ 0) :
    Done := by
  apply u.finish hg t (slotFactor s q) (4*q*(1+η)) _ _ _ _ hne
  · have hj := (JetFactor.base_pow Ω M g (t*P) (Pℝ/2)).mul
      (hf.quotient u.hg u.hx u.pos u.hnp u.hm u.hy a ha i hi)
    rw [← Nat.add_mul,zero_add] at hj
    refine hj.mono ?_ le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show wQuotCost s q ≤ C₀ by unfold wProbeCost; omega)
  · unfold wProbeCost wKeepCost
    omega
  · rw [Nat.cast_add]
    linarith [u.simple_rate]
  · exact (hf.box.inv a).shift _
  · exact hf.deg_scaledWt_shift_invDeriv _ _ E (fun i => u.hw (x i)) u.hc

omit [CharP K p] in
/-- Correction does not disturb the chosen nonzero value. -/
theorem corrected (hg : W.base (ζ g) ≠ 0)
    (hF : WBox p N ((Cᵣ:ℝ)*Pℝ) F) (hE : Deg (scaledWt p E) (δ*Pℝ) F)
    (hζ : waeval (ζ ∘ x) F ≠ 0)
    (h : WCorrect Ω M g x N E ζ (b*P) ((t+b)*P) (Pℝ/2)
      ((Cᵣ:ℝ)*Pℝ) (δ*Pℝ) ((C₀:ℝ)*Pℝ) F) :
    Done := by
  obtain ⟨U,hU,he,hu,hj⟩ := h
  refine u.finish hg b Cᵣ δ ?_ ?_ ?_ (hE.sub he) ?_ hj
  · unfold wProbeCost
    omega
  · rw [Nat.cast_add]; linarith
  · rw [sub_eq_add_neg]
    exact hF.add hU.neg
  · rwa [map_sub,hu,sub_zero]

omit u [DecidableEq σ] in
theorem wLift_nonzero (z : Fin 2 → W p s K)
    (h : eval (fun i => W.base (z i)) (MvPolynomial.map (Int.castRingHom K) V) ≠ 0) :
    waeval z (wLift K s P (MvPolynomial.map (Int.castRingHom K) V)) ≠ 0 := by
  have he : (waeval z).comp (wLift K s P) =
      aeval (fun i => W.base (z i)^P) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,wLift,aeval_X,map_pow,waeval_X,aeval_X,W.base_apply]
  rw [← AlgHom.comp_apply,he,aeval_eq_eval]
  exact eval_int_mapped_base_pow_ne_zero V (fun i => W.base (z i)) h

omit [CharP K p] [DecidableEq σ] [Fact p.Prime] in
theorem wLift_bounds
    (hV : V.degreeOf 0 ≤ cost A*m ∧ V.degreeOf 1 ≤ cost A*n)
    (he : WeightedMargin m n t V) :
    let G := wLift K s P (MvPolynomial.map (Int.castRingHom K) V)
    WBox p N ((Cᵣ:ℝ)*Pℝ) G ∧ Deg (scaledWt p E) (δ*Pℝ) G := by
  have hbox : MvPolynomial.map (Int.castRingHom K) V ∈ box K (cost A*m) (cost A*n) := by
    apply mem_box_iff.mpr
    exact ⟨degreeOf_le_iff.mpr (fun a h => degreeOf_le_iff.mp hV.1 a (support_map_subset _ _ h)),
      degreeOf_le_iff.mpr (fun a h => degreeOf_le_iff.mp hV.2 a (support_map_subset _ _ h))⟩
  dsimp only
  constructor
  · refine (wLift_box hbox).mono ?_
    rw [Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show cost A ≤ Cᵣ by unfold wKeepCost; omega)
  · refine (wLift_weightedMargin he (u.pos 0) (u.pos 1) E
      (fun i => u.hw (x i)) (u.hc 0) (u.hc 1)).mono ?_
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right u.ordinary_rate (by positivity)
end WProbeSite
end Singmaster.Growing
