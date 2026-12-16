import Singmaster.ShortCorrection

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

/-- The only input needed from the strengthened two-axis concentration step. -/
structure Narrow (p q d n k : ℕ) (l : Fin 2 → ℕ) [Fact p.Prime]
    (F : WP (Fin 2) s K) : Prop where
  ne : F ≠ 0
  box : WBox p ![d,n] (slotFactor s q * P p s) F
  bound : ∀ a : Fin 2 × Fin s →₀ ℕ, Finsupp.weight (wt p) a ≤ 4*s*P p s →
    ∀ i : Fin 2 → ℕ, (∀ j, i j ≤ 4*![d,n] j) →
    let B := shift (fun j => (i j : W p s K)) (invDeriv p a F)
    Deg (scaledWt p (Extra.pull l d k)) (120*q*P p s) B ∧
    JetFactor (wCenters p s K sx sg sy ![d,n]) (size ![d,n]) sg
      (200*q*p^(s-1)) (P p s/2) (wQuotCost s q*P p s)
      (waeval (p:=p) (fun j => wx (R:=K) (s:=s) (sx j)) B)

namespace Site

variable [CharP K p]
variable (u : Site d k E n l η p s q t)
include u
open WProbeSite (Vanishing)

theorem translated (hf : Narrow p q d n k l F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*P₀)
    (i : Fin 2 → ℕ) (hi : ∀ j, i j ≤ 4*N j) :
    let U := J (shift (fun j => (i j : W p s K)) (invDeriv p a F))
    RBox p l η (E*P₀) U ∧ Deg wt₀ (120*q*P₀) U ∧ Lifted Ω l η b E U := by
  obtain ⟨h₀,h₁⟩ := hf.bound a ha i hi
  refine ⟨?_,h₀.waeval_scaled (D.reg_rate u.toRates),D.push u.toRates u.spare₂ h₁⟩
  have hh := D.box_embed u.toRates (mul_nonneg (Nat.cast_nonneg _) P_nonneg)
    ((hf.box.inv a).shift (fun j => (i j : W p s K)))
  exact hh.mono (Site.scaled u.spare₁)

theorem double (hf : Narrow p q d n k l F) (hvan : Vanishing d n Z₀ F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*P₀)
    (i : Fin (3*d) × Fin (3*n)) (hG : WBox p N ((L:ℕ)*P₀) G) :
    Correction Ω ζ l η t E (J (G * wDoubleShift (p:=p) i (invDeriv p a F))) := by
  let j : Fin 2 → ℕ := ![i.1.val,i.2.val]
  have hj : ∀ a, j a ≤ 4*N a := by
    rw [Fin.forall_fin_two]
    change i.1.val ≤ 4*d ∧ i.2.val ≤ 4*n
    omega
  have he : ![(i.1.val : W p s K),(i.2.val : W p s K)] =
      (fun a => (j a : W p s K)) := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have hs := D.residue u.toRates u.short (Nat.sub_le _ _ |>.trans u.reserve) (u.pos 1) u.spare hG
  obtain ⟨hu,hc,hjet⟩ := u.translated (D:=D) hf a ha j hj
  rw [wDoubleShift,he,map_mul]
  refine Correction.multiply u hs hu hc ?_ hjet
  rw [D.waeval_embed]
  exact hvan a ha j hj

variable [PerfectRing K p]

set_option maxHeartbeats 700000 in
theorem correct (hf : Narrow p q d n k l F) (hvan : Vanishing d n Z₀ F) :
    Correction Ω ζ l η t E (J (wLift K s Pᵤ (multiplier K d n A))) := by
  obtain ⟨B,R,hB,hBdeg,hR,heq⟩ :=
    witt_projection (a:=slotFactor s q) u.high hf.ne hf.box
  have hBbox : B ∈ box K (A*d) (A*n) := mem_box_iff.mpr ⟨hBdeg 0,hBdeg 1⟩
  have hcert := short_certificate_finite (m:=d) p u.scale.elim_pos (u.pos 0) u.many u.first u.prime B hB hBbox t
  obtain ⟨U,Z,hU,hZ,he⟩ :=
    exists_witt_double_certificate (p:=p) hcert F _ R heq
  rw [he,map_add,map_sum]
  apply Correction.add (Correction.high (u.residual Z hZ))
  apply Correction.sum
  intro i _
  rw [map_sum]
  apply Correction.sum
  intro a ha
  have hw := (Finset.mem_filter.mp ha).2
  have hb := wDoubleCoeff_box_standard («A»:=A) i (hU i) (hR a)
  rw [← Nat.cast_add] at hb
  exact u.double hf hvan a hw i hb

theorem of_narrow (hf : Narrow p q d n k l F)
    (hg : W.base (wThrough H ζ sg) ≠ 0)
    (hv : eval (fun i => W.base ((Z₀) i)) (multiplier K d n A) ≠ 0) :
    Raw l η (t+b) C₀ Ω ζ := by
  have hq : waeval ζ Q ≠ 0 := by
    rw [map_pow]
    apply pow_ne_zero
    rw [wThrough,W.base_map] at hg
    exact hg
  by_cases h : Vanishing d n Z₀ F
  · refine u.restored hq ?_ (u.correct hf h)
    rw [D.waeval_embed]
    have hne := WProbeSite.wLift_nonzero (p:=p) (s:=s) («V»:=multiplier ℤ d n A)
      (Z₀) (by rw [map_multiplier]; exact hv)
    rwa [map_multiplier] at hne
  · unfold Vanishing at h
    push Not at h
    obtain ⟨a,ha,i,hi,hne⟩ := h
    obtain ⟨hu,hc,hjet⟩ := u.translated (D:=D) hf a ha i hi
    refine u.direct hq hu hc ?_ hjet
    rw [D.waeval_embed]
    exact hne

end Site

end Singmaster.Probes
