import Growing07.WittRepresentatives
import Singmaster.WittEncodeResidual
import Singmaster.WittPower
import Singmaster.WittFamily
import Singmaster.WittSubJet

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

variable {σ τ ι : Type} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]
variable {p s j c T J : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {w : σ → ℝ} {g : σ}
variable {S : Set (σ → W p s K)} {ζ : τ → W p s K}
variable {H : σ → W p s (WP τ s K)} {G : MvPolynomial τ K}
variable {F L f : WP σ s K}
variable {u : ι → σ → ℝ} {v : ι → τ → ℝ} {e d : ι → ℝ}
variable {E wd : ℝ}
local notation "P₀" => P p s

/-- The point obtained by evaluating a polynomial Witt substitution. -/
def wThrough (H : σ → W p s (WP τ s K)) (z : τ → W p s K) (i : σ) :=
  W.map (waeval (R:=K) z) (H i)

/-- Substitution and rate budget for two blocks. One member of the
family may carry the stricter first-block rate. -/
structure WRoute (j c : ℕ) (M : σ → ℕ) (g : σ) (w : σ → ℝ)
    (H : σ → W p s (WP τ s K)) (G : MvPolynomial τ K)
    (u : ι → σ → ℝ) (v : ι → τ → ℝ) (e d : ι → ℝ) : Prop where
  energy : ∀ i, WEnergy (Witt.energy p) (H i)
  admissible : ∀ z i, WJetAdmissible z (H i)
  base : W.base (H g)^(j*p^(s-1)) = aeval (basePow p s) (G^j)
  raw : ∀ i, Deg (v i) (u i g) G
  scaled : ∀ i r, WDeg (scaledWt p (v i)) (u i r) (H r)
  hu : ∀ i r, 0 ≤ u i r
  hv : ∀ i r, 0 ≤ v i r
  he : ∀ i, 0 ≤ e i
  hd : ∀ i, 0 ≤ d i
  upper : ∀ i, (j+c:ℝ)*(∑ r, u i r*(M r:ℝ)) ≤ d i
  lower : ∀ i, (u i = w ∧ (j:ℝ)-1/2 ≤ e i) ∨
    ((j+c:ℝ)*(∑ r, u i r*(M r:ℝ)) ≤ e i)

def wFirst (T J : ℕ) (e d : ι → ℝ) (i : ι) := T*e i+2*J*d i
def wSecond (T J j : ℕ) (g : σ) (u : ι → σ → ℝ) (d : ι → ℝ) (i : ι) :=
  T*d i+↑(j*(2*J))*u i g

namespace WRoute
variable (r : WRoute j c M g w H G u v e d)
include r

theorem full_deg (i : ι) (h : WBox p M ((j+c:ℝ)*P₀) F) :
    Deg (scaledWt p (u i)) (d i*P₀) F := by
  refine (h.deg_scaledWt_of_rates (u i) (r.hu i)).mono ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (r.upper i) P_nonneg

theorem cheap_deg (i : ι) (h : WBox p M ((j+c:ℝ)*P₀) F)
    (he : Deg (scaledWt p w) (((j:ℝ)-1/2)*P₀) F) :
    Deg (scaledWt p (u i)) (e i*P₀) F := by
  rcases r.lower i with ⟨hu,hc⟩|hc
  · rw [hu]
    exact he.mono (mul_le_mul_of_nonneg_right hc P_nonneg)
  · refine (h.deg_scaledWt_of_rates (u i) (r.hu i)).mono ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc P_nonneg

theorem first_deg (i : ι) (h : WBox p M ((j+c:ℝ)*P₀) F)
    (he : Deg (scaledWt p w) (((j:ℝ)-1/2)*P₀) F)
    (hf : WBox p M ((j+c:ℝ)*P₀) f) :
    Deg (scaledWt p (v i)) (wFirst T J e d i*P₀) (waeval H (wPhi₁ T J F f)) := by
  have hd := mul_nonneg (r.hd i) (P_nonneg (p:=p) (s:=s))
  have he' := mul_nonneg (r.he i) (P_nonneg (p:=p) (s:=s))
  refine ((deg_scaledWt_wPhi₁ (T:=T) (J:=J) (u i) hd he'
    (r.cheap_deg i h he) (r.full_deg i h) (r.full_deg i hf)).waeval_scaled (r.scaled i)).mono ?_
  unfold wFirst
  exact le_of_eq (by ring)

theorem second_deg (i : ι) (h : WBox p M ((j+c:ℝ)*P₀) L) :
    Deg (scaledWt p (v i)) (T*d i*P₀) ((waeval H L)^T) := by
  rw [mul_assoc]
  exact ((r.full_deg i h).waeval_scaled (r.scaled i)).pow _

omit [DecidableEq σ] in
theorem second_eq (h : f = X (g,(0:Fin s))^(j*p^(s-1)) * L) :
    (waeval H f)^T = aeval (basePow p s) (G^(j*T)) * (waeval H L)^T := by
  rw [h,map_mul,map_pow,waeval_X,mul_pow,pow_mul G,map_pow,← r.base]
  rfl


variable [Fintype τ] [CharP K p]
/-- Apply the two rate budgets to the two blocks simultaneously. -/
theorem encode (hj : 0 < j) (hT : 2*J ≤ T)
    (hw : T*((j+c:ℝ)*P₀) + Fintype.card τ*P₀ + P₀*(2*J) ≤ wd)
    (h : WBox p M ((j+c:ℝ)*P₀) F)
    (he : Deg (scaledWt p w) (((j:ℝ)-1/2)*P₀) F)
    (hf : WBox p M ((j+c:ℝ)*P₀) f)
    (hL : WBox p M ((j+c:ℝ)*P₀) L)
    (hfL : f = X (g,(0:Fin s))^(j*p^(s-1)) * L) :
    WEncoded p (J*P₀) J 1 wd v (wFirst T J e d)
      (C (waeval H (wPhi₁ T J F f))) ∧
    WEncoded p (J*P₀) J (G^(j*(T-2*J))) wd v (wSecond T J j g u d)
      (C ((waeval H f)^T)) := by
  have hd : (J:ℝ)*P₀ < P₀*(J+1) := by linarith [P_pos (p:=p) (s:=s)]
  have hp := mul_nonneg (show 0 ≤ (j+c:ℝ) by positivity) (P_nonneg (p:=p) (s:=s))
  constructor
  · have h₁ := wBox_wPhi₁ hp h hf hT
    exact wEncoded_first hd (h₁.deg_energy_waeval H r.energy) r.hv
      (fun i => r.first_deg i h he hf) hw
  · rw [r.second_eq hfL]
    refine wEncoded_second (M:=fun i => T*d i) hj hT hd
      ((hL.deg_energy_waeval H r.energy).pow T) r.hv (fun i => r.second_deg i hL) ?_ hw
    intro i
    unfold wSecond
    rw [add_sub_cancel_left]
    exact (r.raw i).pow _

end WRoute

/-- Two ordinary blocks with a common nonzero value on a product jet. -/
def WStack (S : Set (τ → W p s K)) (ζ : τ → W p s K)
    (h : MvPolynomial τ K) (D wd : ℝ) (J : ℕ)
    (v : ι → τ → ℝ) (t₁ t₂ : ι → ℝ) : Prop :=
  ∃ (A B : Mixed τ s K) (f : WP τ s K),
    WittDeg p wd A ∧ WittDeg p wd B ∧
    (∀ i, Deg (v i) (t₁ i) A) ∧ (∀ i, Deg (v i) (t₂ i) B) ∧
    waeval ζ f ≠ 0 ∧ ∀ z ∈ S,
      Rect z D J (ordShift (center z) A) (C f) ∧
      Rect z D J (ordShift (center z) (ordinary h * B)) (C f)

variable [Fintype τ] [CharP K p]
theorem WProbe.stack
    (h : WProbe S M g w (wThrough H ζ) j c)
    (hg : 1 ≤ M g) (hz : wThrough H ζ ∈ S)
    (r : WRoute j c M g w H G u v e d)
    (hj : 0 < j) (hT : 2*J ≤ T)
    (hw : T*((j+c:ℝ)*P₀) + Fintype.card τ*P₀ + P₀*(2*J) ≤ wd) :
    WStack (wThrough H ⁻¹' S) ζ (G^(j*(T-2*J))) (J*P₀) wd J
      v (wFirst T J e d) (wSecond T J j g u d) := by
  obtain ⟨F,f,L,hfL,hF₀,hf₀,hjet,he,hF,hf,hL⟩ := h.pair hg hz
  have hh : c*P₀ ≤ (j+c:ℝ)*P₀ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) P_nonneg
  obtain ⟨⟨A,ha,ha',ha₀⟩,B,hb,hb',hb₀⟩ :=
    r.encode hj hT hw (hF.mono hh) he hf (hL.mono hh) hfL
  refine ⟨A,B,(waeval H f)^T,ha,hb,ha',hb',?_,?_⟩
  · rw [map_pow,algHom_waeval]
    exact pow_ne_zero _ (hf₀.symm ▸ hF₀)
  · intro z hZ
    have hz' := jet_wPhi₁ (P_nonneg (p:=p) (s:=s)) hT (hjet _ hZ)
    have hsubst := jet_waeval_of_admissible (r.admissible z) hz'
    rw [map_pow] at hsubst
    have h₁ := ha₀ z
    have h₂ := hb₀ z
    rw [map_one,one_mul,ordShift_C] at h₁
    rw [ordShift_C] at h₂
    exact ⟨h₁.trans (Rect.C hsubst),h₂⟩

end Singmaster.Growing
