import Growing07.Transport.Storage

/-!
# Eventual margins for the nested choices of B, X and H
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Filter
open scoped Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j : ℕ} [NeZero s]
  {Gm : Geometry σ s} {a κ X A B C D Y Z : ℝ}

theorem scale_ge (C : ℝ) (hA : 0 < A) : ∀ᶠ x : ℝ in atTop, C ≤ A*x := by
  filter_upwards [eventually_ge_atTop (C/A)] with x hx
  exact (div_le_iff₀' hA).mp hx

theorem exp_gain (C : ℝ) (h : Y < Z) :
    ∀ᶠ x : ℝ in atTop, C * exp (Y*x) ≤ exp (Z*x) := by
  filter_upwards [scale_ge C (sub_pos.mpr h)] with x hx
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub, ← sub_mul]
  exact hx.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem radius_gain (C : ℕ) (hY : 0 ≤ Y) (h : Y < Z) :
    ∀ᶠ x : ℝ in atTop, ((C*radius (Y*x):ℕ):ℝ) ≤ exp (Z*x) := by
  filter_upwards [eventually_ge_atTop (0:ℝ), exp_gain ((C:ℝ)*exp 1) h] with x hx he
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (radius_le (mul_nonneg hY hx)) (Nat.cast_nonneg C)).trans
  rwa [exp_add,← mul_assoc]

theorem radius_reserve (C : ℕ) (hY : 0 ≤ Y) (h : Y < Z) :
    ∀ᶠ x : ℝ in atTop, C*radius (Y*x) ≤ radius (Z*x) := by
  filter_upwards [radius_gain C hY h] with x hx
  exact_mod_cast hx.trans (exp_le_radius _)

theorem slow_fade (C D : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, (C + D*x) * exp (-x) ≤ A := by
  have h₀ := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D
  filter_upwards [(h₀.add h₁).eventually_lt_const
    (show C*0 + D*0 < A by simpa using hA)] with x hx
  simp only [pow_one] at hx
  linarith only [hx]

theorem fast_fade (C : ℝ) (hD : 0 < D) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, C*exp (-D*x) ≤ A := by
  have h : Tendsto (fun x => D*x) atTop atTop :=
    Tendsto.const_mul_atTop hD (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hh : ∀ᶠ x : ℝ in atTop, C*exp (-x) ≤ A := by
    simpa using slow_fade C 0 hA
  simpa only [neg_mul] using h.eventually hh

theorem ample_eventually (Gm : Geometry σ s) (ha : 0 < a) :
    ∀ᶠ B : ℝ in atTop, Ample Gm a (lo σ s B) := by
  have hw : (0:ℝ) < W₀ σ s := zero_lt_one.trans_le (w_ge _ _)
  have hs := nat_pos s
  let D := (2*(W₀ σ s:ℝ))⁻¹
  have hd : 0 < D := by unfold D; positivity
  have hf : 0 < D / (32*s) := by positivity
  filter_upwards [scale_ge (32*(s:ℝ)) hd,scale_ge (1+log Gm.A) hd,
    scale_ge (4*nodesLog s) hd,fast_fade 3 hf one_pos,
    fast_fade (4*W₀ σ s*3) hf ha] with B h₀ h₁ h₂ h₃ h₄
  have he : lo σ s B = D*B := by unfold lo D; ring
  have he' : headroom s (D*B) = exp (-(D/(32*s))*B) := by unfold headroom; congr 1; ring
  rw [he]
  exact ⟨h₀,h₁,h₂,by rwa [he'],by rwa [he',← mul_assoc]⟩

omit [DecidableEq σ] in
theorem alpha_bound (σ : Type) [Fintype σ] (s : ℕ) [NeZero s]
    (hB : 0 ≤ B) :
    headroom s (lo σ s B) ≤ exp ((-(2*lambda σ s))*B) := by
  have hw : (0:ℝ) < W₀ σ s := zero_lt_one.trans_le (w_ge _ _)
  have hs := nat_pos s
  apply exp_monotone
  unfold lo lambda
  field_simp
  linarith

omit [DecidableEq σ] in
theorem beta_bound (hk : 0 < κ) (hj : 2*(κ+1) ≤ ratio s^j * lambda σ s)
    (hB : 0 ≤ B) : headroom s (hi σ s j B) ≤ exp ((-(κ+1))*B) := by
  have hr := pow_pos (ratio_pos s) j
  have h₀ := (exp_le_exp.mp (alpha_bound σ s hB))
  apply exp_monotone
  calc
    _ = ratio s^j * (-lo σ s B/(32*s)) := by unfold hi; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₀ hr.le
    _ = -(2*(ratio s^j*lambda σ s))*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk,hj]) hB

structure Policy (Gm : Geometry σ s) (a κ : ℝ) (j : ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  room : Ample Gm a (lo σ s B)
  shared : lossCoeff Gm a * packet s (lo σ s B) 0 j ≤ exp (-lambda σ s * B)
  usual : lossCoeff Gm a * (headroom s (hi σ s j B) * (2*extent s)) ≤ exp (-κ*B)/16
  special : extraLoss Gm a * (headroom s (hi σ s j B) * (2*extent s)) ≤ exp (-κ*B)/16

omit [DecidableEq σ] in
theorem fee_margin (hκ : 0 < κ) (hj : 2*(κ+1) ≤ ratio s^j * lambda σ s)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop,
      C*(headroom s (hi σ s j B) * (2*extent s)) ≤ exp (-κ*B)/16 := by
  have hs := extent_pos s
  filter_upwards [eventually_ge_atTop (0:ℝ),
    exp_gain (16*C*(2*extent s)) (show -(κ+1) < -κ by linarith)] with B hB hu
  have hx := mul_le_mul_of_nonneg_left (beta_bound hκ hj hB)
    (by positivity : 0 ≤ 16*C*(2*extent s))
  linarith only [hx,hu]

theorem policy (Gm : Geometry σ s) (ha : 0 < a) (hκ : 0 < κ)
    (hj : 2*(κ+1) ≤ ratio s^j * lambda σ s) :
    ∀ᶠ B : ℝ in atTop, Policy Gm a κ j B := by
  have hc := lossCoeff_nonneg Gm ha
  have hd := extraLoss_nonneg Gm ha
  have hs := extent_pos s
  have he : -(2*lambda σ s) < -lambda σ s := by linarith only [lambda_pos σ s]
  filter_upwards [eventually_gt_atTop (0:ℝ),ample_eventually Gm ha,
    exp_gain (lossCoeff Gm a * (2*extent s)) he,fee_margin hκ hj hc,fee_margin hκ hj hd]
    with B hB hu h₀ h₁ h₂
  refine ⟨hB,hu,?_,h₁,h₂⟩
  simp only [packet,mul_zero,add_zero]
  have h := mul_le_mul_of_nonneg_left (alpha_bound σ s hB.le) (by positivity :
    0 ≤ lossCoeff Gm a * (2*extent s))
  linarith only [h,h₀]

theorem Policy.low_high (d : Policy Gm a κ j B) : lo σ s B ≤ hi σ s j B :=
  le_mul_of_one_le_left d.room.nonneg (one_le_pow₀ (ratio_gt s).le)

theorem Policy.high (d : Policy Gm a κ j B) : Ample Gm a (hi σ s j B) :=
  d.room.up d.low_high

end Singmaster.Growing.Transport.Schedule
