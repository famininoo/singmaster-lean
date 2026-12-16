import Singmaster.ShortNum
import Singmaster.ShortTheta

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
local notation "Z" => X (@theta k,(0:Fin s)) ^ (p^(s-1))

local notation "wt₀" => scaledWt p (V none)
variable {F A B : WP (Vars k) s K}

/-- A congruence for every center with the same two coefficients. -/
def Residue (S : Set (Vars k → W p s K)) (l : Fin 2 → ℕ) (η : ℝ)
    (h E : ℕ) (F : WP (Vars k) s K) : Prop :=
  ∃ A B : F₀, RBox p l η (8*E*P₀) A ∧ RBox p l η (8*E*P₀) B ∧
    Deg (scaledWt p (tgt l η k none)) ((h+10:ℝ)*P₀) A ∧
    ∀ ζ ∈ S, Jet ζ (P₀/2) F (A+Q^h*B)

theorem Residue.sum {ι : Type*} {u : Finset ι} {G : ι → F₀}
    (hg : ∀ i ∈ u, Residue S l η h E (G i)) :
    Residue S l η h E (∑ i ∈ u, G i) := by
  unfold Residue at hg
  choose! A B hA hB hd hj using hg
  refine ⟨∑ i ∈ u, A i,∑ i ∈ u, B i,RBox.sum hA,RBox.sum hB,Deg.sum hd,?_⟩
  intro z hz
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Jet.sum (fun i hi => hj i hi z hz)

namespace Rates
variable (r : Rates d k E n l η)
include r

omit [NeZero s] [Fact p.Prime] in
theorem thin : 5*P₀+2*E*P₀/k+P₀/k ≤ 6*P₀ := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast r.kpos
  have hb : 2*(E:ℝ)+1 ≤ k := by exact_mod_cast (show 2*E+1 ≤ k by have := r.hkE; have := r.hE; omega)
  have hp := P_nonneg (p:=p) (s:=s)
  rw [add_assoc,← add_div]
  have hu : (2*E*P₀+P₀)/k ≤ P₀ := by
    rw [div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_right hb hp]
  linarith

omit [NeZero s] [Fact p.Prime] in
theorem thin_y {u v : ℕ} (h : u+v ≤ E) :
    u*((2*η+1/(k:ℝ))*P₀) + v*((2*η+1/(k:ℝ))*P₀) ≤ P₀ := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast r.kpos
  have he : (2*η + 1/(k:ℝ))*E ≤ 1 := by
    have hh : 1/(k:ℝ)*E ≤ 1/2 := by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ hk]
      have h₁ : 100*(E:ℝ) ≤ k := by exact_mod_cast r.hkE
      linarith
    linarith [r.hfit]
  have hu : (u:ℝ)+v ≤ E := by exact_mod_cast h
  have hm := (mul_le_mul_of_nonneg_left hu (add_nonneg
    (mul_nonneg (by norm_num) r.hη) (by positivity))).trans he
  linarith only [mul_le_mul_of_nonneg_right hm (P_nonneg (p:=p) (s:=s))]

end Rates

namespace Extra
variable (D : Extra d k E h)
local notation "H" => D.reg K p s
local notation "Ω" => (D.Domain n : Set (Vars k → W p s K))
local notation "Y" => D.gy K p s
variable [CharP K p]

theorem euclidTerm (r : Rates d k E n l η) (hh : 1 ≤ h) (he : h ≤ E)
    (e : Fin (E+1)) (i : Fin (E*k+1))
    (hA : RBox p l η (E*P₀) A) (hd : Deg wt₀ (6*P₀) A)
    (hB : RBox p l η (E*P₀) B) (hb : Deg wt₀ P₀ B) :
    Residue Ω l η h E ((Q^e.val*Z^i.val) * (B*A)) := by
  have hw := D.box_rem (K:=K) (p:=p) (s:=s) r hh e i
  have hg := D.box_quo (K:=K) (p:=p) (s:=s) r e i
  refine ⟨_,_,(hw.mul (hB.mul hA)).mono ?_,(hg.mul (hB.mul hA)).mono ?_,?_,?_⟩
  · have h₀ : (h:ℝ) ≤ E := by exact_mod_cast he
    linarith [mul_le_mul_of_nonneg_right h₀ (P_nonneg (p:=p) (s:=s)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) E) (P_nonneg (p:=p) (s:=s))]
  · have h₀ : (1:ℝ) ≤ E := by exact_mod_cast r.hE
    linarith [mul_le_mul_of_nonneg_right h₀ (P_nonneg (p:=p) (s:=s)),P_nonneg (p:=p) (s:=s)]
  · have h₀ := hw.dim none
    rw [unitCost,mul_one] at h₀
    exact (h₀.mul (hb.mul hd)).mono (by linarith [P_nonneg (p:=p) (s:=s)])
  · intro z hz
    refine ((D.euclid hz e i).mul_right (B*A)).trans (Jet.of_eq ?_)
    ring

theorem euclidSum (r : Rates d k E n l η) (hh : 1 ≤ h) (he : h ≤ E)
    (e : Fin (E+1))
    (hA : RBox p l η (E*P₀) A)
    (hd : Deg (scaledWt p (cutPrice l η k)) (5*P₀) A)
    (hB : RBox p l η (E*P₀) B) (hb : Deg wt₀ P₀ B) :
    Residue Ω l η h E (Q^e.val * B * A) := by
  obtain ⟨G,hG,hdG,hEq⟩ := theta_cut r.kpos r.hη hA (discount_of_box r.kpos hA hd)
  rw [hEq,Finset.mul_sum]
  apply Residue.sum
  intro i _
  rw [show Q^e.val * B * (Z^i.val * G i) = (Q^e.val*Z^i.val)*(B*G i) by ring]
  exact D.euclidTerm r hh he e i (hG i) ((hdG i).mono r.thin) hB hb

theorem residueTerm (r : Rates d k E n l η) (hh : 1 ≤ h) (he : h ≤ E)
    (u v : ℕ) (huv : u+v ≤ E)
    (hA : RBox p l η (E*P₀) A)
    (hd : Deg (scaledWt p (cutPrice l η k)) (5*P₀) A) :
    Residue Ω l η h E ((D.embed K p s (wAxisChunk K s 0 d Pᵤ))^u *
      (D.embed K p s (wAxisChunk K s 1 n Pᵤ))^v * A) := by
  have hbox : RBox p l η (E*P₀) ((Y 0)^u * (Y 1)^v) := by
    refine (((D.box_gy r _).pow u).mul ((D.box_gy r _).pow v)).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast huv) P_nonneg
  have hdeg : Deg wt₀ P₀ ((Y 0)^u * (Y 1)^v) :=
    (((D.cost_gy r _).pow u).mul ((D.cost_gy r _).pow v)).mono (r.thin_y huv)
  let e : Fin (E+1) := ⟨u+v,Nat.lt_succ_of_le huv⟩
  obtain ⟨G,L,hG,hL,hg,hjet⟩ := D.euclidSum r hh he e hA hd hbox hdeg
  refine ⟨G,L,hG,hL,hg,?_⟩
  intro z hz
  have hj := (((D.chunk hz 0).pow u).mul ((D.chunk hz 1).pow v)).mul_right A
  refine hj.trans ((Jet.of_eq ?_).trans (hjet z hz))
  dsimp only [e]
  ring

set_option maxHeartbeats 600000 in
theorem residue (r : Rates d k E n l η) (hh : 1 ≤ h) (he : h ≤ E)
    (hn : 0 < n) {C₀ : ℕ} (hl : (C₀+2)*(d+5) ≤ E)
    {G : WP (Fin 2) s K} (hG : WBox p N (C₀*P₀) G) :
    Residue Ω l η h E (D.embed K p s G) := by
  have hm : 0 < d := by have := r.hd; omega
  have h₂ : 2*C₀ ≤ E := by
    have hx := Nat.mul_le_mul_left (C₀+2) (show 2 ≤ d+5 by omega)
    omega
  have hP : 0 < Pᵤ := pow_pos (Fact.out (p:=p.Prime)).pos _
  have hG' : WBox p N ((C₀:ℝ)*((Pᵤ:ℕ):ℝ)) G := by simpa only [Nat.cast_pow,P] using hG
  obtain ⟨B,C,hBC,heq⟩ := exists_witt_axis_expansion d n C₀ Pᵤ hm hn hP G hG'
  rw [heq,map_sum]
  apply Residue.sum
  intro a ha
  rw [map_sum]
  apply Residue.sum
  intro u hu
  rw [map_sum]
  apply Residue.sum
  intro v hv
  have hu' := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  have hv' := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have hU := (hBC a ha u hu').1
  have hV := (hBC a ha v hv').2
  have hb := hG'.wittRemainderTerm ha (B a u) (C a v) hU hV
  let w : Fin 2 → ℝ := ![0,1/(l 1:ℝ)]
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1/(l 1:ℝ) := by
    rw [Fin.forall_fin_two]
    simp [w]
  have hc : ∀ i, w i*N i ≤ 2 := by
    rw [Fin.forall_fin_two]
    simp only [w,Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul]
    constructor
    · norm_num
    · rw [one_div,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr r.long_pos)]
      exact_mod_cast r.hn
  have hw' := hG'.deg_scaledWt_wittRemainderTerm ha (B a u) (C a v) hU hV w hw hc
  rw [Nat.cast_pow] at hb hw'
  rw [map_mul,map_mul,map_pow,map_pow]
  refine D.residueTerm r hh he u v (by omega)
    ((D.box_embed r (by positivity) hb).mono ?_) ((hw'.waeval_scaled D.reg_cut).mono ?_)
  · rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ P_nonneg
    exact_mod_cast hl
  · apply mul_le_mul_of_nonneg_right _ P_nonneg
    have h1 : 1/(l 1:ℝ)*C₀ ≤ 1 := by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr r.long_pos),one_mul]
      exact_mod_cast (show C₀ ≤ l 1 by have := r.hbig; omega)
    linarith

end Extra
end Singmaster.Probes
