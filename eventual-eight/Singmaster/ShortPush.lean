import Singmaster.ShortSite

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K]
variable {k p s j c T J : ℕ} {η : ℝ} {l : Fin 2 → ℕ}
local notation "P₀" => P p s
local notation "V" => tgt l η k
local notation "F₀" => WP (Vars k) s K

variable {d h E n : ℕ}
variable [Fact p.Prime] [NeZero s]
variable {ζ : Vars k → W p s K} {S : Set (Vars k → W p s K)}
local notation "Q" => baseG K p s k ^ (p^(s-1))
local notation "Pᵤ" => p^(s-1)
local notation "N" => ![d,n]


local notation "wt₀" => scaledWt p (V none)
variable {q t : ℕ}
local notation "M" => size ![d,n]
local notation "b" => 200*q
local notation "A" => wElimCost s q
local notation "C₀" => wProbeCost s q t
local notation "L" => t+wElimCost s q

local notation "Ω₀" => wCenters p s K sx sg sy ![d,n]

variable {G F : WP (Fin 2) s K}
variable {D : Extra d k E (t-200*q)}
local notation "Ω" => (D.Domain n : Set (Vars k → W p s K))
local notation "J" => D.embed K p s
local notation "H" => D.reg K p s
local notation "Z₀" => wThrough H ζ ∘ sx
local notation "bd" => 9*E*P₀
local notation "δ" => ((t:ℝ)-1/2)*P₀

/-- A common quotient modulo Q^u with full control of all its rates. -/
def Lifted (S : Set (Vars k → W p s K)) (l : Fin 2 → ℕ) (η : ℝ)
    (u E : ℕ) (F : WP (Vars k) s K) : Prop :=
  ∃ B, RBox p l η (E*P₀) B ∧ ∀ z ∈ S, Jet z (P₀/2) F (Q^u*B)

variable [CharP K p]
namespace Extra

theorem push (D : Extra d k E h) (r : Rates d k E n l η) {a u : ℕ}
    (ha : a*(d+5) ≤ E)
    (hj : JetFactor Ω₀ M sg (u*Pᵤ) (P₀/2) (a*P₀)
      (waeval (p:=p) (fun j => wx (R:=K) (s:=s) (sx j)) F)) :
    Lifted (p:=p) (D.Domain n) l η u E (D.embed K p s F) := by
  obtain ⟨B,hB,hjets⟩ := hj
  refine ⟨_,(D.box_reg r (mul_nonneg (Nat.cast_nonneg _) P_nonneg) hB).mono
    (Site.scaled ha),?_⟩
  intro z hz
  rw [D.embed_eq]
  have he := jet_waeval_of_admissible (D.reg_admissible z) (hjets _ hz.1)
  rw [map_mul,map_pow,waeval_X,mul_comm u,pow_mul] at he
  exact he

omit [NeZero s] [CharP K p] in
theorem waeval_embed (D : Extra d k E h) (z : Vars k → W p s K) (F : WP (Fin 2) s K) :
    waeval z (D.embed K p s F) = waeval (wThrough (D.reg K p s) z ∘ sx) F := by
  rw [D.embed_eq,algHom_waeval,waeval_waeval_wx]
  rfl

end Extra

namespace Site
variable (u : Site d k E n l η p s q t)
include u

theorem residual (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ t, Z j ∈ box K ((cost A+A+t)*d) ((cost A+A+t)*n)) :
    Lifted Ω l η t E (J (wLift K s Pᵤ (wGridResidual d n t Z))) := by
  refine D.push u.toRates u.spare₃ ?_
  have hx : Function.Injective sx := by intro i j h; simpa [sx] using h
  have h' := wGridResidual_jetFactor (p:=p) (s:=s) sx sy sg M d n A t hx
    le_rfl le_rfl (by exact le_rfl) (by exact le_rfl) Z hZ
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,P] using h'

theorem source (hf : WittSource p N q F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*P₀)
    (i : Fin 2 → ℕ) (hi : ∀ j, i j ≤ 4*N j) :
    Lifted Ω l η b E (J (shift (fun j => (i j : W p s K)) (invDeriv p a F))) := by
  have hx : Function.Injective sx := by intro i j h; simpa [sx] using h
  refine D.push u.toRates u.spare₂ ?_
  exact hf.quotient (m:=M) (i:=sg) (x:=sx) (y:=sy) le_rfl hx u.pos u.below (fun _ => le_rfl) (fun _ => le_rfl) a ha i hi

theorem multiplier_box :
    RBox p l η (E*P₀) (J (wLift K s Pᵤ (multiplier K d n A))) ∧
    Deg wt₀ δ (J (wLift K s Pᵤ (multiplier K d n A))) := by
  have hp := P_nonneg (p:=p) (s:=s)
  have hb := wLift_box (p:=p) (s:=s) (P:=Pᵤ) (multiplier_mem K d n A)
  rw [Nat.cast_pow] at hb
  refine ⟨(D.box_embed u.toRates (mul_nonneg (Nat.cast_nonneg _) hp) hb).mono
    (Site.scaled u.spare₀),?_⟩
  have hv : ∀ i, 0 ≤ Extra.pull l d k i := by
    rw [Fin.forall_fin_two]
    simp only [Extra.pull,Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor <;> positivity
  have h := hb.deg_waeval_scaledWt_of_rates _ hv _ _ (D.reg_rate u.toRates)
  refine h.mono ?_
  have hc : 10*(cost A:ℝ) ≤ t := by exact_mod_cast u.large
  have ht : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by have := u.ht; have := u.scale.hq; omega)
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ P_nonneg
  linarith [mul_le_mul_of_nonneg_left u.pull_bound (Nat.cast_nonneg (α:=ℝ) (cost A))]

end Site
end Singmaster.Probes
