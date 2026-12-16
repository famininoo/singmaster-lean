import Growing07.WittProbeFinish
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
variable [CharP K p]
local notation "Correct" => WCorrect Ω M g x N E ζ (b*P) ((t+b)*P) (Pℝ/2)
  ((Cᵣ:ℝ)*Pℝ) (δ*Pℝ) ((C₀:ℝ)*Pℝ)

/-- Correct one summand using a vanishing translated derivative. -/
theorem term
    (hH : WBox p N ((D:ℕ)*Pℝ) H)
    (hf : WittSource p N q F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*Pℝ)
    (i : Fin 2 → ℕ) (hi : ∀ j, i j ≤ 4*N j)
    (hvan : waeval (ζ ∘ x) (shift (fun j => (i j : W p s K)) (invDeriv p a F)) = 0) :
    Correct (H * shift (fun j => (i j : W p s K)) (invDeriv p a F)) := by
  have hs := witt_split x y g M N u.hx u.pos u.hm u.hg u.hy E
    (fun i => ⟨u.hw (x i),u.hv i⟩) u.hc b t D hH
  have hc := hs.correct_mul ((hf.box.inv a).shift _)
    (hf.deg_scaledWt_shift_invDeriv _ _ E (fun j => u.hw (x j)) u.hc)
    hvan (hf.quotient u.hg u.hx u.pos u.hnp u.hm u.hy a ha i hi)
  rw [← Nat.add_mul] at hc
  refine hc.mono ?_ ?_ ?_ le_rfl
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 3*D+2+slotFactor s q ≤ Cᵣ by unfold wKeepCost; omega)
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right u.correction_rate (by positivity)
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 5*D+b+2+wQuotCost s q ≤ C₀ by unfold wProbeCost; omega)

/-- All allowed translates vanish at the true point. -/
def Vanishing (m n : ℕ) (z : Fin 2 → W p s K)
    (F : WP (Fin 2) s K) : Prop :=
  ∀ a : Fin 2 × Fin s →₀ ℕ, Finsupp.weight (wt p) a ≤ 4*s*Pℝ →
    ∀ i : Fin 2 → ℕ, (∀ j, i j ≤ 4*![m,n] j) →
    waeval z (shift (fun j => (i j : W p s K)) (invDeriv p a F)) = 0

theorem double_term
    (hH : WBox p N ((D:ℕ)*Pℝ) H)
    (hf : WittSource p N q F) (hvan : Vanishing m n (ζ ∘ x) F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*Pℝ)
    (i : Fin (3*m) × Fin (3*n)) :
    Correct (H * wDoubleShift (p:=p) i (invDeriv p a F)) := by
  let j : Fin 2 → ℕ := ![i.1.val,i.2.val]
  have hj : ∀ k, j k ≤ 4*N k := by
    rw [Fin.forall_fin_two]
    change i.1.val ≤ 4*m ∧ i.2.val ≤ 4*n
    omega
  have he : ![(i.1.val : W p s K),(i.2.val : W p s K)] =
      (fun k => (j k : W p s K)) := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [wDoubleShift,he]
  exact u.term hH hf a ha j hj (hvan a ha j hj)

/-- The high-order residual is absorbed without retaining any correction. -/
theorem residual
    (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ t, Z j ∈ box K ((cost A+A+t)*m) ((cost A+A+t)*n)) :
    Correct (wLift K s P (wGridResidual m n t Z)) := by
  apply WCorrect.high
  refine (wGridResidual_jetFactor_mul_base_pow x y g M m n A t b u.hx
    (u.hm 0) (u.hm 1) (u.hy 0) (u.hy 1) Z hZ).mono ?_ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show cost A+A+2*t ≤ C₀ by unfold wProbeCost; omega)

variable [PerfectRing K p]
/-- Correct every multiplier; no nonvanishing of the elimination B is
required at the true point. -/
theorem correction
    (hf : WittSource p N q F) (hvan : Vanishing m n (ζ ∘ x) F)
    (G : MvPolynomial (Fin 2) K)
    (hcert : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K (A*m) (A*n) →
      Certificate m n A t G B) :
    Correct (wLift K s P G) := by
  obtain ⟨B,R,hB,hBdeg,hR,heq⟩ :=
    witt_projection (a:=slotFactor s q) u.hp hf.ne hf.box
  have hBbox : B ∈ box K (A*m) (A*n) := mem_box_iff.mpr ⟨hBdeg 0,hBdeg 1⟩
  obtain ⟨U,Z,hU,hZ,he⟩ :=
    exists_witt_double_certificate (p:=p) (hcert B hB hBbox) F _ R heq
  rw [he]
  apply WCorrect.add (u.residual Z hZ)
  apply WCorrect.sum
  intro i _
  apply WCorrect.sum
  intro a ha
  have hw := (Finset.mem_filter.mp ha).2
  have hb := wDoubleCoeff_box_standard («A»:=A) i (hU i) (hR a)
  rw [← Nat.cast_add] at hb
  exact u.double_term hb hf hvan a hw i

theorem probe
    (hg : W.base (ζ g) ≠ 0)
    (hV : V.degreeOf 0 ≤ cost A*m ∧ V.degreeOf 1 ≤ cost A*n)
    (he : WeightedMargin m n t V)
    (hζ : eval (fun i => W.base (ζ (x i))) (MvPolynomial.map (Int.castRingHom K) V) ≠ 0)
    (hcert : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K (A*m) (A*n) →
      Certificate m n A t (MvPolynomial.map (Int.castRingHom K) V) B) :
    Done := by
  obtain ⟨f,hf⟩ := exists_witt_source K p u.scale.hs u.scale.hq u.hn
    u.scale.tax u.scale.energy u.scale.scale
  by_cases h : Vanishing m n (ζ ∘ x) f
  · obtain ⟨hb,hd⟩ := u.wLift_bounds (K:=K) hV he
    exact u.corrected hg hb hd (wLift_nonzero (ζ ∘ x) hζ) (u.correction hf h _ hcert)
  · unfold Vanishing at h
    push Not at h
    obtain ⟨a,ha,i,hi,hne⟩ := h
    exact u.direct hg hf a ha i hi hne

end WProbeSite
end Singmaster.Growing
