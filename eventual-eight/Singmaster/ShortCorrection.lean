import Singmaster.ShortPush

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

/-- The retained part vanishes at the specified true label (not
necessarily at any other center). -/
def Correction (S : Set (Vars k → W p s K)) (ζ : Vars k → W p s K)
    (l : Fin 2 → ℕ) (η : ℝ) (t E : ℕ) (F : WP (Vars k) s K) : Prop :=
  ∃ U B : F₀, RBox p l η (9*E*P₀) U ∧ RBox p l η (9*E*P₀) B ∧
    Deg (scaledWt p (tgt l η k none)) (((t:ℝ)-1/2)*P₀) U ∧
    waeval ζ U = 0 ∧ ∀ z ∈ S, Jet z (P₀/2) F (U+Q^t*B)

namespace Correction
variable {U W₀ : WP (Vars k) s K}

theorem sum {ι : Type*} {u : Finset ι} {G : ι → F₀}
    (hg : ∀ i ∈ u, Correction S ζ l η t E (G i)) :
    Correction S ζ l η t E (∑ i ∈ u, G i) := by
  unfold Correction at hg
  choose! A' B hA hB hd hz' hj using hg
  refine ⟨∑ i ∈ u, A' i,∑ i ∈ u, B i,RBox.sum hA,RBox.sum hB,Deg.sum hd,?_,?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero hz'
  intro z hz
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Jet.sum (fun i hi => hj i hi z hz)

theorem add (ha : Correction S ζ l η t E U) (hb : Correction S ζ l η t E W₀) :
    Correction S ζ l η t E (U+W₀) := by
  obtain ⟨B,C,hB,hC,he,hz,hj⟩ := ha
  obtain ⟨B',C',hB',hC',he',hz',hj'⟩ := hb
  refine ⟨_,_,hB.add hB',hC.add hC',he.add he',by rw [map_add,hz,hz',zero_add],?_⟩
  intro z h
  exact ((hj z h).add (hj' z h)).trans (Jet.of_eq (by ring))

theorem high (ha : Lifted S l η t E U) : Correction S ζ l η t E U := by
  obtain ⟨B,hB,hj⟩ := ha
  refine ⟨0,_,RBox.zero,hB.mono ?_,Deg.zero,map_zero _,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) E]) P_nonneg
  · exact fun z hz => by rw [zero_add]; exact hj z hz

theorem multiply (u : Site d k E n l η p s q t)
    (ha : Residue S l η (t-b) E U)
    (hW : RBox p l η (E*P₀) W₀) (he : Deg wt₀ (120*q*P₀) W₀)
    (hz : waeval ζ W₀ = 0) (hf : Lifted S l η b E W₀) :
    Correction S ζ l η t E (U*W₀) := by
  obtain ⟨B,C,hB,hC,hc,hJ⟩ := ha
  obtain ⟨R,hR,hF⟩ := hf
  have hl : 8*E*P₀ + E*P₀ ≤ 9*E*P₀ := le_of_eq (by ring)
  refine ⟨_,_,(hB.mul hW).mono hl,(hC.mul hR).mono hl,(hc.mul he).mono
    u.correct_price,by rw [map_mul,hz,mul_zero],?_⟩
  intro z h
  refine ((hJ z h).mul_right W₀).trans ?_
  rw [add_mul]
  refine ((Jet.refl _).add ((hF z h).mul_left _)).trans (Jet.of_eq ?_)
  have heq : Q^(t-b)*Q^b = Q^t := by rw [←pow_add,Nat.sub_add_cancel (by have := u.ht; omega)]
  rw [←heq]
  ring

end Correction

namespace Site
variable (u : Site d k E n l η p s q t)
include u

theorem finish (hg : waeval ζ Q ≠ 0)
    {U B : WP (Vars k) s K} (hU : RBox p l η bd U) (hB : RBox p l η bd B)
    (hc : Deg wt₀ δ U) (hz : waeval ζ U ≠ 0)
    (hj : ∀ z ∈ S, Jet z (P₀/2) U (Q^t*B)) :
    Raw l η (t+b) C₀ S ζ := by
  have hq := boxQ (K:=K) (p:=p) (s:=s) (l:=l) (η:=η) u.kpos (200*q)
  have hh := hq.dim none
  rw [unitCost,mul_one] at hh
  have hu := u.large_box
  refine ⟨Q^b * U,B,?_,(hq.mul hU).mono ?_,hB.mono ?_,
    (hh.mul hc).mono Site.big_price,?_⟩
  · rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hg) hz
  · simpa only [add_comm,Nat.cast_mul,Nat.cast_ofNat] using hu
  · exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 200) (Nat.cast_nonneg q)) P_nonneg)).trans hu
  · intro z h
    rw [add_comm t,pow_add,mul_assoc]
    exact (hj z h).mul_left _

theorem direct (hg : waeval ζ Q ≠ 0)
    {U : WP (Vars k) s K} (hU : RBox p l η (E*P₀) U)
    (hc : Deg wt₀ (120*q*P₀) U) (hz : waeval ζ U ≠ 0)
    (hj : Lifted S l η b E U) :
    Raw l η (t+b) C₀ S ζ := by
  obtain ⟨B,hB,hj'⟩ := hj
  have hq := boxQ (K:=K) (p:=p) (s:=s) (l:=l) (η:=η) u.kpos t
  have hh := hq.dim none
  rw [unitCost,mul_one] at hh
  refine ⟨Q^t*U,B,?_,(hq.mul hU).mono ?_,hB.mono ?_,(hh.mul hc).mono u.direct_price,?_⟩
  · rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hg) hz
  · rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ P_nonneg
    exact_mod_cast (show t+E ≤ C₀ by have := u.reserve; have := u.cost_le; omega)
  · apply mul_le_mul_of_nonneg_right _ P_nonneg
    exact_mod_cast (show E ≤ C₀ by have := u.cost_le; omega)
  · intro z h
    rw [pow_add,mul_assoc]
    exact (hj' z h).mul_left _

variable [CharP K p]

theorem restored (hg : waeval ζ Q ≠ 0)
    (hv : waeval ζ (J (wLift K s Pᵤ (multiplier K d n A))) ≠ 0)
    (hj : Correction Ω ζ l η t E (J (wLift K s Pᵤ (multiplier K d n A)))) :
    Raw l η (t+b) C₀ Ω ζ := by
  obtain ⟨U,B,hU,hB,hc,hz,hjet⟩ := hj
  obtain ⟨h₁,h₂⟩ := u.multiplier_box (K:=K) (D:=D)
  refine u.finish hg ((h₁.mono ?_).sub hU) hB (h₂.sub hc) ?_ ?_
  · exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) E]) P_nonneg
  · rwa [map_sub,hz,sub_zero]
  · intro z h
    exact ((hjet z h).sub (Jet.refl U)).trans (Jet.of_eq (by ring))

end Site
end Singmaster.Probes
