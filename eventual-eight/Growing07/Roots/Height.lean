import Growing07.Roots.Plan
import Growing07.Roots.Reverse

/-! Conjugate bounds.  All evaluations are uniform in the embedding.
The term log ℓ in the root bound is divided by U, using that the
simulation perturbation has degree ≤ U rather than 3U. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

open NumberField
local notation "φ" => Int.castRingHom ℂ

variable {f : ℤ[X]} {B : ℝ} {x : ℂ}

theorem norm_eval_le (f : ℤ[X]) (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    ‖(f.map φ).eval x‖ ≤ ul1 f * B^n := by
  rw [eval_map,eval₂_eq_sum_range,ul1_eq_range (Nat.lt_succ_self f.natDegree),sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,norm_pow,Int.coe_castRingHom,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
     (pow_le_pow_right₀ hB ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn)))
    (abs_nonneg _)

theorem Rev.norm_root (h : Rev f f.natDegree B) (hf : f.Monic) (hB : 1 ≤ B)
    (hn : 0 < f.natDegree) (hx : (f.map φ).eval x = 0) :
    ‖x‖ ≤ f.natDegree * B := by
  have hB' := zero_lt_one.trans_le hB
  by_contra! hlt
  have hxB : B < ‖x‖ :=
    lt_of_le_of_lt (le_mul_of_one_le_left hB'.le (by exact_mod_cast hn)) hlt
  have hx0 : 0 < ‖x‖ := hB'.trans hxB
  rw [eval_map,eval₂_eq_sum_range,sum_range_succ,hf.coeff_natDegree,map_one,one_mul] at hx
  have hlead : ‖x‖^f.natDegree =
      ‖∑ j ∈ range f.natDegree, φ (f.coeff j) * x^j‖ := by
    rw [eq_neg_of_add_eq_zero_left hx,norm_neg,norm_pow]
  have hterm (j : ℕ) (hj : j ∈ range f.natDegree) :
      ‖φ (f.coeff j) * x^j‖ ≤ B * ‖x‖^(f.natDegree-1) := by
    have hj' := mem_range.mp hj
    rw [norm_mul,norm_pow,Int.coe_castRingHom,Complex.norm_intCast]
    refine (mul_le_mul_of_nonneg_right (h j hj'.le) (by positivity : 0 ≤ ‖x‖^j)).trans ?_
    rw [show f.natDegree-j = (f.natDegree-1-j)+1 by omega,pow_succ',mul_assoc,
      show f.natDegree-1 = f.natDegree-1-j+j by omega]
    rw [show f.natDegree-1-j+j-j = f.natDegree-1-j by omega, pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB'.le hxB.le _) (by positivity)) hB'.le
  have hsum := (norm_sum_le _ _).trans
    (sum_le_card_nsmul (range f.natDegree) _ _ hterm)
  rw [card_range,nsmul_eq_mul,←hlead, ←mul_assoc] at hsum
  have hp : ‖x‖^f.natDegree = ‖x‖ * ‖x‖^(f.natDegree-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hn]
  rw [hp] at hsum
  exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_right hlt (by positivity))

namespace Star
variable {a U G M : ℕ} (S : Star a U) (h : G.Coprime M)

theorem small_E [NeZero M] (hG : 0 < G) (j : ℕ) :
    |((S.E h).coeff j:ℝ)| ≤ (G:ℝ) * M := by
  have he : 0 ≤ (S.E h).coeff j ∧ (S.E h).coeff j < (G:ℤ) * M :=
    perturb_bound h hG _ j
  rw [abs_of_nonneg (by exact_mod_cast he.1)]
  exact_mod_cast he.2.le

theorem rev_sim [NeZero M] (hU : 0 < U) (hG : 0 < G)
    (hB : 1 + (3*(U:ℝ))*(3*U) ≤ B) (hM : (G:ℝ) * M ≤ B^U) :
    Rev (S.sim h) (S.sim h).natDegree (2*B) := by
  rw [S.degree_sim h hU]
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have hB0 := zero_le_one.trans hB'
  have hr := (rev_grid 0 (3*U)).mono (R:=B) (by positivity)
    (by simpa only [Nat.cast_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] using hB)
  intro j hj
  rw [sim,coeff_add,Int.cast_add]
  apply (abs_add_le _ _).trans
  by_cases hju : j ≤ U
  · have hE := ((S.small_E h hG j).trans hM).trans
      (pow_le_pow_right₀ hB' (show U ≤ 3*U-j by omega))
    apply (add_le_add (hr j hj) hE).trans
    rw [← two_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt ((S.degree_E h).trans_lt (by omega)),
      Int.cast_zero,abs_zero,add_zero]
    exact (hr j hj).trans (pow_le_pow_left₀ hB0 (by linarith) _)

theorem norm_sim_root [NeZero M] (hU : 0 < U) (hG : 0 < G)
    (hB : 1 + (3*(U:ℝ))*(3*U) ≤ B) (hM : (G:ℝ) * M ≤ B^U)
    (hx : ((S.sim h).map φ).eval x = 0) : ‖x‖ ≤ 6*U*B := by
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have he := (S.rev_sim h hU hG hB hM).norm_root (S.monic_sim h hU) (by linarith)
    (by rw [S.degree_sim h hU]; omega) hx
  rw [S.degree_sim h hU,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he.trans_eq (by ring)

theorem bound_P [NeZero M] (hU : 0 < U) (hG : 0 < G)
    (hB : 1 + (3*(U:ℝ))*(3*U) ≤ B) (hM : (G:ℝ) * M ≤ B^U)
    {m : ℕ} (hm : 3*U ≤ m) :
    ul1 (S.P h hU hm) ≤ (1+(m:ℝ))^m * (2*B)^m * ((m:ℝ)+1) * 3^m := by
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hB
  have hd := division_bound (S.monic_sim h hU) (by rw [S.degree_sim h hU]; omega)
    (S.rev_sim h hU hG hB hM) (by linarith) (natDegree_grid 0 m).le
  have hp : ul1 (S.P h hU hm) ≤ ul1 (grid 0 m %ₘ S.sim h) := by
    have hdeg := S.degree_P h hU hG hm
    rw [S.P_spec h hU hm,ul1_eq_range hdeg,ul1_eq_range ((natDegree_C_mul_le _ _).trans_lt hdeg)]
    apply sum_le_sum
    intro j _
    rw [coeff_C_mul,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (G:ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hG)
  have hg := grid_bound 0 m
  rw [Nat.cast_zero,add_zero] at hg
  exact (hp.trans ((le_add_of_nonneg_left (ul1_nonneg _)).trans hd)).trans
    (by gcongr)

end Star

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2)

def logLoss : ℝ := ((k:ℝ)+1) * D.r * Real.log (D.ℓ j) / D.U i
def radius : ℝ := (1+3*(D.U i:ℝ))^2 * (1+k) * Real.exp (D.logLoss j i)

theorem logLoss_nonneg : 0 ≤ D.logLoss j i := by
  have h : 0 ≤ Real.log (D.ℓ j) := Real.log_nonneg (by exact_mod_cast (D.hp j).one_lt.le)
  unfold logLoss
  positivity

theorem radius_ge : 1 + (3*(D.U i:ℝ))*(3*D.U i) ≤ D.radius j i := by
  have hh := Real.one_le_exp_iff.mpr (D.logLoss_nonneg j i)
  exact ((show 1 + (3*(D.U i:ℝ))*(3*D.U i) ≤ (1+3*(D.U i:ℝ))^2 by
      nlinarith [Nat.cast_nonneg (α:=ℝ) (D.U i)]).trans
      (le_mul_of_one_le_right (by positivity) (show 1 ≤ (1:ℝ)+k by simp))).trans
    (le_mul_of_one_le_right (by positivity) hh)

theorem one_le_radius : 1 ≤ D.radius j i :=
  le_trans (le_add_of_nonneg_right (by positivity)) (D.radius_ge j i)

theorem GM_le : (D.G j:ℝ) * D.M j ≤ D.radius j i ^ D.U i := by
  have hU : 0 < (D.U i:ℝ) := by exact_mod_cast D.hU i
  have hℓ : 0 < (D.ℓ j:ℝ) := by exact_mod_cast (D.hp j).pos
  have hG : (D.G j:ℝ) ≤ k * (D.M j:ℝ)^k := by exact_mod_cast D.G_le j
  have hpow : Real.exp (D.logLoss j i) ^ D.U i = (D.M j:ℝ)^(k+1) := by
    rw [←Real.exp_nat_mul,logLoss,mul_div_cancel₀ _ hU.ne',mul_assoc,←Nat.cast_succ,
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hℓ,M,Nat.cast_pow]
  have hb : 1+(k:ℝ) ≤ (1+3*(D.U i:ℝ))^2 * (1+k) :=
    le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  rw [radius,mul_pow,hpow,pow_succ (D.M j:ℝ) k,←mul_assoc]
  refine mul_le_mul_of_nonneg_right (hG.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (((le_add_of_nonneg_left zero_le_one).trans hb).trans
      (le_self_pow₀ ((le_add_of_nonneg_right (by positivity)).trans hb) (D.hU i).ne')) (by positivity)

theorem radius_log : Real.log (D.radius j i) =
    2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) + D.logLoss j i := by
  rw [radius,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_exp,Real.log_pow,Nat.cast_ofNat]

variable {K : Type*} [Field K] [NumberField K]

theorem xi_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    ‖σ (D.xi w i)‖ ≤ 6 * D.U i * D.radius w.1 i := by
  let : NeZero (D.M w.1) := ⟨(D.M_pos w.1).ne'⟩
  apply (D.S i).norm_sim_root (D.coprime w.1) (D.hU i) (D.G_pos w.1)
    (D.radius_ge w.1 i) (D.GM_le w.1 i)
  have h := congrArg σ (D.eval_zero w i)
  rw [← eval_map_apply,Polynomial.map_map,map_zero,
    RingHom.ext_int (σ.comp (Int.castRingHom (𝓞 K))) φ] at h
  exact h

theorem log_xi (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    Real.log (2 + ‖σ (D.xi w i)‖) ≤ Real.log (2+6*(D.U i:ℝ)) +
       (2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) + D.logLoss w.1 i) := by
  have hr := D.one_le_radius w.1 i
  rw [← D.radius_log,←Real.log_mul (by positivity) (by linarith)]
  apply Real.log_le_log (by positivity)
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) hr) (D.xi_bound i w σ)

theorem yi_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    ‖σ (D.yi w i)‖ ≤ (‖σ (D.xi w i)‖ + ((D.l i + D.U i:ℕ):ℝ))^(D.l i + D.U i) := by
  let m := D.l i + D.U i
  have hg : 1 ≤ (D.G w.1:ℝ) := by exact_mod_cast D.G_pos w.1
  have he := congrArg (fun z => ‖σ z‖) (D.equation w i)
  simp only [_root_.map_prod,map_sub,map_natCast,map_mul,norm_mul,Complex.norm_natCast,
    norm_prod] at he
  apply (le_mul_of_one_le_left (norm_nonneg _) hg).trans
  rw [← he]
  have haux (b : Fin m) (_ : b ∈ (univ : Finset (Fin m))) :
      ‖σ (D.xi w i) - (b.val:ℂ)‖ ≤ ‖σ (D.xi w i)‖ + (m:ℝ) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_natCast]
    exact add_le_add_right (by exact_mod_cast b.isLt.le) _
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) haux).trans_eq (by simp [m])

theorem P_bound :
    ul1 (D.P j i) ≤ (1+((D.l i+D.U i:ℕ):ℝ))^(D.l i+D.U i) *
      (2*D.radius j i)^(D.l i+D.U i) * (((D.l i+D.U i:ℕ):ℝ)+1) * 3^(D.l i+D.U i) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  exact (D.S i).bound_P (D.coprime j) (D.hU i) (D.G_pos j)
    (D.radius_ge j i) (D.GM_le j i) (D.hm i)


theorem log_yi (w : D.Label K) (σ : 𝓞 K →+* ℂ) :
    Real.log (2 + ‖σ (D.yi w i)‖) ≤
      Real.log 3 + ((D.l i + D.U i:ℕ):ℝ) *
      (Real.log (1+6*(D.U i:ℝ)+(D.l i+D.U i:ℕ)) +
       (2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) + D.logLoss w.1 i)) := by
  let m := D.l i + D.U i
  let b := 1+6*(D.U i:ℝ)+(m:ℝ)
  have hr := D.one_le_radius w.1 i
  have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α:=ℝ) (D.U i),Nat.cast_nonneg (α:=ℝ) m]
  have hbp := zero_lt_one.trans_le hb
  have hrp := zero_lt_one.trans_le hr
  have hbr : 1 ≤ (b * D.radius w.1 i)^m := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb hr)
  rw [← D.radius_log,←Real.log_mul (by exact hbp.ne') hrp.ne',← Real.log_pow,
    ←Real.log_mul (by norm_num) (by exact (zero_lt_one.trans_le hbr).ne')]
  apply Real.log_le_log (by positivity)
  have hs : ‖σ (D.xi w i)‖ + (m:ℝ) ≤ b * D.radius w.1 i := by
    unfold b
    rw [add_mul,add_mul,one_mul]
    exact add_le_add ((D.xi_bound i w σ).trans (le_add_of_nonneg_left hrp.le))
      (le_mul_of_one_le_right (by positivity) hr)
  have hy : ‖σ (D.yi w i)‖ ≤ (b * D.radius w.1 i)^m :=
    (D.yi_bound i w σ).trans (pow_le_pow_left₀ (by positivity) hs m)
  change 2 + ‖σ (D.yi w i)‖ ≤ 3 * (b * D.radius w.1 i)^m
  linarith

omit [NumberField K] in
theorem log_small {n : ℕ} (hn : n < D.M j) (σ : 𝓞 K →+* ℂ) :
    Real.log (2 + ‖σ n‖) ≤ Real.log 3 + D.r * Real.log (D.ℓ j) := by
  have hM : 1 ≤ (D.M j:ℝ) := by exact_mod_cast (D.M_gt j).le
  have hn' : (n:ℝ) ≤ D.M j := by exact_mod_cast hn.le
  rw [map_natCast,Complex.norm_natCast, ← Real.log_pow,← Nat.cast_pow,
    ← Real.log_mul (by norm_num) (by exact (zero_lt_one.trans_le hM).ne')]
  apply Real.log_le_log (by positivity)
  change 2 + (n:ℝ) ≤ 3 * (D.M j:ℝ)
  linarith

end Plan

end Singmaster.Growing.Roots
