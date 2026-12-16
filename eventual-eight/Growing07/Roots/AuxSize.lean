import Growing07.Roots.StarSize

/-! Small simulation channels.  No contribution from a, N, or the full
true interpolation polynomial enters the auxiliary budget. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

open NumberField

variable {s U a G M : ℕ} {B : ℝ}

theorem raw_bound {c e e' : ℤ} {p : ℤ[X]} (hB : 2 ≤ B) (hc : |(c:ℝ)| ≤ B)
    (he : |(e:ℝ)| ≤ 1) (he' : |(e':ℝ)| ≤ 1) (hp : UL B 4 p) :
    UL B 6 (raw c e e' p) := by
  have h1 : 1 ≤ B := by linarith
  have hx : UL B 0 (C e * X) := by
    apply (ul1_mul_le _ _).trans
    rwa [ul1_C,ul1_X,pow_zero,mul_one]
  have h₁ : UL B 1 (C c) := UL.given (by rw [ul1_C]; exact hc)
  have h₂ : UL B 0 (C e') := by rwa [UL,ul1_C,pow_zero]
  exact h₁.mul ((hx.raise h1 (by decide : 0 ≤ 4)).add (h₂.mul hp) hB)

namespace Star
variable (S : Star a U) (h : G.Coprime M)
theorem sim_bound [NeZero M] (hG : 0 < G) (hb : Newton.Scale s U B)
    (hgm : (G:ℝ)*M ≤ B) (hg : (1+((3*U:ℕ):ℝ))^(3*U) ≤ B) :
    UL B 3 (S.sim h) := by
  have hE : UL B 2 (S.E h) := by
    have hd := (S.degree_E h).trans_lt (Nat.lt_succ_self _)
    apply (ul1_le_of_coeff hd (fun j _ => (S.small_E h hG j).trans hgm)).trans
    rw [Nat.cast_succ,sq]
    exact mul_le_mul_of_nonneg_right (hb.hdeg (by omega)) (zero_le_one.trans hb.one)
  have h0 : UL B 1 (grid 0 (3*U)) := UL.given ((grid_bound _ _).trans (by simpa using hg))
  exact (h0.raise hb.one (by decide : 1 ≤ 2)).add hE hb.two

theorem denom_bound [NeZero M] (hU : 0 < U) (hb : Newton.Scale s U B)
    (hm : (M:ℝ) ≤ B) : UL B 2 (S.denom M) := by
  apply UL.ofSmallLift hm
  exact hb.hdeg ((S.denom_degree hU).trans (by omega))

theorem num_bound [NeZero M] [Nontrivial (ZMod M)] (hU : 0 < U) (hb : Newton.Scale s U B)
    (hm : (M:ℝ) ≤ B) {H H' : ℤ[X]}
    (hd : H.natDegree ≤ 3*U-1) (hd' : H'.natDegree ≤ 3*U-1)
    (hH : UL B 6 H') (hs : UL B 3 (S.sim h)) : UL B 9 (S.num h H H') := by
  have hc : UL B 2 (adjust a U M H H') := by
    apply UL.ofSmallLift hm
    exact hb.hdeg ((adjust_degree (H:=H) (H':=H')).trans (by omega))
  exact ((S.denom_bound hU hb hm).mul hH).sub ((hc.mul hs).raise hb.one (by decide)) hb.two
end Star

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2)

def auxRadius : ℝ := (2+((D.l i + D.U i:ℕ):ℝ)+6*D.U i) * (2*D.radius j i)

theorem auxRadius_ge :
    2 + ((D.l i + D.U i:ℕ):ℝ) + 6*D.U i ≤ D.auxRadius j i :=
  le_mul_of_one_le_right (by positivity) (by linarith [D.one_le_radius j i])

theorem auxRadius_le : 2 * D.radius j i ≤ D.auxRadius j i :=
  le_mul_of_one_le_left (by linarith [D.one_le_radius j i])
    (by linarith [Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i),Nat.cast_nonneg (α:=ℝ) (D.U i)])

structure AuxSize (j : ι) (i : Fin 2) (s : ℕ) (B : ℝ) : Prop where
  scale : Newton.Scale s (D.U i) B
  radius : D.auxRadius j i ^ (D.l i + D.U i) ≤ B
  denom : |(D.c:ℝ)| ≤ B

theorem auxRadius_power (h : D.AuxSize j i s B) {R : ℝ} {n : ℕ}
    (hn : n ≤ D.l i + D.U i) (hr : 0 ≤ R) (hR : R ≤ D.auxRadius j i) : R^n ≤ B :=
  ((pow_le_pow_left₀ hr hR n).trans (pow_le_pow_right₀
    (by linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i),
      Nat.cast_nonneg (α:=ℝ) (D.U i)]) hn)).trans h.radius

theorem gm_bound (h : D.AuxSize j i s B) : (D.G j:ℝ)*D.M j ≤ B :=
  (D.GM_le j i).trans (D.auxRadius_power j i h (by omega)
    (by linarith [D.one_le_radius j i]) (by linarith [D.auxRadius_le j i,D.one_le_radius j i]))

theorem m_bound (h : D.AuxSize j i s B) : (D.M j:ℝ) ≤ B :=
  (le_mul_of_one_le_left (by positivity) (by exact_mod_cast D.G_pos j)).trans
    (D.gm_bound j i h)

theorem ul1_P (h : D.AuxSize j i s B) : UL B 4 (D.P j i) := by
  let m := D.l i + D.U i
  have h1 : 1+(m:ℝ) ≤ D.auxRadius j i := by
    unfold m; linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.U i)]
  have h2 : 3 ≤ D.auxRadius j i := by
    linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i),
      (by exact_mod_cast D.hU i : 1 ≤ (D.U i:ℝ))]
  have h3 : 0 < m := by unfold m; have := D.hU i;omega
  have ha := D.auxRadius_power j i h le_rfl (by positivity) h1
  have hb := D.auxRadius_power j i h le_rfl (by linarith [D.one_le_radius j i]) (D.auxRadius_le j i)
  have hc : (m:ℝ)+1 ≤ B :=
    (show (m:ℝ)+1 ≤ (1+(m:ℝ))^m by
      rw [add_comm];exact le_self_pow₀ (by simp) h3.ne').trans ha
  have hd := D.auxRadius_power j i h le_rfl (by norm_num) h2
  have h0 := zero_le_one.trans h.scale.one
  have hr := zero_le_one.trans (D.one_le_radius j i)
  apply (D.P_bound j i).trans
  change (1+(m:ℝ))^m * (2*D.radius j i)^m * ((m:ℝ)+1) * 3^m ≤ B^4
  rw [show B^4 = B * B * B * B by ring]
  gcongr


theorem aux_body (A : Probes.Vars k → ℤ) (hA : Signs A) (h : D.AuxSize j i s B) :
    Body (D.U i) B (D.auxChart j A i) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  let : Fact (1 < D.M j) := ⟨D.M_gt j⟩
  have h₁ : (D.trueH A i).natDegree ≤ 3*D.U i-1 :=
    (degree_interpolate _ _ _ _).trans (by omega)
  have h₂ : (D.auxH j A i).natDegree ≤ 3*D.U i-1 :=
    (D.S i).degree_raw (D.coprime j) (D.hU i) (D.G_pos j) (D.hm i) _ _ _
  have h₃ := (D.S i).degree_num (D.coprime j) (D.hU i) h₁ h₂
  have hg : (1+((3*D.U i:ℕ):ℝ))^(3*D.U i) ≤ B := by
    apply D.auxRadius_power j i h (D.hm i) (by positivity)
    have hm : ((3*D.U i:ℕ):ℝ) ≤ ((D.l i + D.U i:ℕ):ℝ) := by exact_mod_cast D.hm i
    linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.U i)]
  have hf := (D.S i).sim_bound (D.coprime j) (D.G_pos j) h.scale (D.gm_bound j i h) hg
  have hu := D.hU i
  have hm := D.m_bound j i h
  have hj := (D.S i).num_bound (D.coprime j) hu h.scale hm h₁ h₂
    (raw_bound h.scale.two h.denom (hA _) (hA _) (D.ul1_P j i h)) hf
  exact ⟨((D.S i).degree_sim (D.coprime j) hu).le, (D.S i).denom_degree hu, h₃.trans (by omega),
    hf.raise h.scale.one (by decide),
    ((D.S i).denom_bound hu h.scale hm).raise h.scale.one (by decide),hj.raise h.scale.one (by decide)⟩

theorem aux_bounds (A : Probes.Vars k → ℤ) (hA : Signs A) (h : D.AuxSize j i s B) :
    MvPolynomial.degreeOf 0 ((D.auxChannel j A s).R i) ≤ Newton.cost s * D.U i ∧
    MvPolynomial.degreeOf 1 ((D.auxChannel j A s).R i) ≤ Newton.cost s ∧
    ‖(D.auxChannel j A s).R i‖ ≤ B^(20 * Newton.cost s) :=
  (D.aux_body j i A hA h).flat_bounds h.scale

variable {K : Type*} [Field K] [NumberField K]

theorem xi_power (w : D.Label K) (σ : 𝓞 K →+* ℂ) (h : D.AuxSize w.1 i s B) :
    (1+‖σ (D.xi w i)‖)^(3*D.U i) ≤ B := by
  apply D.auxRadius_power w.1 i h (D.hm i) (by positivity)
  rw [auxRadius]
  have hh := D.xi_bound i w σ
  have hr := D.one_le_radius w.1 i
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i)) (zero_le_one.trans hr),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (D.U i)) (zero_le_one.trans hr)]

theorem den_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) (h : D.AuxSize w.1 i s B) :
    ‖σ (D.den w i)‖ ≤ B^17 := by
  have h0 : Signs (fun _ : Probes.Vars k => 0) := fun _ => by simp
  have he := (D.aux_body w.1 i _ h0 h).den_eval h.scale _ (D.xi_power i w σ h)
  rw [auxChart,Star.aux_d_independent] at he
  rw [den,←eval_map_apply,Polynomial.map_map,
    RingHom.ext_int (σ.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom ℂ)]
  exact he

theorem coeff_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) (h : D.AuxSize w.1 i s B)
    (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) :
    ‖σ (D.weight w i b e inv l)‖ ≤ B^2 * (D.ℓ w.1:ℝ)^b := by
  apply (D.weight_bound i b e w inv l σ).trans
  rw [sq,mul_right_comm]
  have h0 := zero_le_one.trans h.scale.one
  have hU : 3 * (D.U i:ℝ) ≤ B := by
    linarith [h.scale.len,Nat.cast_nonneg (α:=ℝ) (D.U i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hU (D.xi_power i w σ h) (by positivity) h0)
    (by positivity)

end Plan

end Singmaster.Growing.Roots
