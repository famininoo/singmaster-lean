import Growing07.Transport.Margin

/-!
# A long channel horizon absorbs all simulation overhead
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j n q : ℕ} [NeZero s]
  {Gm : Geometry σ s} {a κ μ X U B H W : ℝ}

def shrink (d X H : ℝ) := exp (-d*X)*H

structure Horizon (Gm : Geometry σ s) (a κ B U μ X : ℝ) : Prop where
  x : 1 ≤ X
  xlarge : 2*(s:ℝ) ≤ X
  pos : 0 < μ
  small : μ ≤ 1
  floor : exp (-X) ≤ headroom s U
  near : exp (-X) ≤ μ
  height : (2*feeRate Gm U + 2*fillCost Gm + extraCost Gm*stepsCoeff s*X) * exp (-X) ≤ μ
  loss : (2*rimCoeff Gm + 2*fillLoss Gm a + extraLoss Gm a*stepsCoeff s*X) * exp (-X) ≤
    exp (-κ*B)/8

theorem horizon (Gm : Geometry σ s) (a κ B U : ℝ) (hp : 0 < μ) (hu : μ ≤ 1) :
    ∀ᶠ X : ℝ in atTop, Horizon Gm a κ B U μ X := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(s:ℝ)),
    tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (show 0 < headroom s U from exp_pos _),
    tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hp,
    slow_fade (2*feeRate Gm U+2*fillCost Gm) (extraCost Gm*stepsCoeff s) hp,
    slow_fade (2*rimCoeff Gm+2*fillLoss Gm a) (extraLoss Gm a*stepsCoeff s)
      (show 0 < exp (-κ*B)/8 from by positivity)] with X h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₀,h₁,hp,hu,h₂.le,h₃.le,h₄,h₅⟩

theorem shrink_pos (d X : ℝ) (h : 0 < H) : 0 < shrink d X H := mul_pos (exp_pos _) h
theorem shrink_le {d d' : ℝ} (hx : 0 ≤ X) (h : 0 ≤ H) (hd : d' ≤ d) :
    shrink d X H ≤ shrink d' X H :=
  mul_le_mul_of_nonneg_right (exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg hd) hx)) h

theorem shrink_le_self {d : ℝ} (hx : 0 ≤ X) (h : 0 ≤ H) (hd : 0 ≤ d) :
    shrink d X H ≤ H :=
  mul_le_of_le_one_left h (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hx))

theorem narrow {d d' : ℝ} (hx : 0 < X) (hd : d' < d) : exp (-d*X) < exp (-d'*X) :=
  exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hd) hx)

namespace Horizon
variable (d : Horizon Gm a κ B U μ X)
include d

theorem x_pos : 0 < X := zero_lt_one.trans_le d.x

theorem gap (hH : 0 < H) : 2*shrink 388 X H ≤ shrink 300 X H := by
  have he : (2:ℝ) ≤ exp (88*X) := by linarith only [d.x,add_one_le_exp (88*X)]
  rw [shrink,shrink,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hH.le
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,show 88*X + -388*X = -300*X by ring]

theorem start (hH : 0 < H) : shrink 388 X H ≤ μ*H :=
  mul_le_mul_of_nonneg_right
    ((exp_monotone (show -388*X ≤ -X by linarith only [d.x])).trans d.near) hH.le

theorem modulus : (↑(2*s-1:ℕ):ℝ) * exp (-399*X) < exp (-380*X) := by
  have hs : (↑(2*s-1:ℕ):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast Nat.sub_le (2*s) 1
  rw [← lt_div_iff₀ (exp_pos _),← exp_sub]
  linarith only [hs,d.x,d.xlarge,add_one_le_exp (-380*X - -399*X)]

theorem room_cost (hH : 0 < H) (q : ℕ) :
    baseCost q (shrink 350 X H) X ≤ exp (-X)*(exp (-200*X)*q*H) := by
  have h : exp (-350*X) / exp (-X) ≤ exp (-X) * exp (-200*X) := by
    rw [← exp_sub, ← exp_add]
    exact exp_monotone (by linarith only [d.x])
  have h₀ := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Nat.cast_nonneg q) hH.le)
  unfold baseCost shrink
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [h₀]

theorem common_cost (hH : 0 < H) (hw : W ≤ 2*shrink 300 X H) (q : ℕ) :
    feeRate Gm U * q * W ≤ 2*feeRate Gm U * exp (-X)*(exp (-200*X)*q*H) := by
  have h : exp (-300*X) ≤ exp (-X) * exp (-200*X) := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [d.x])
  have h' := hw.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h hH.le) (show (0:ℝ) ≤ 2 by norm_num))
  have h₀ := mul_le_mul_of_nonneg_left h'
    (mul_nonneg (feeRate_nonneg Gm U) (Nat.cast_nonneg q))
  linarith only [h₀]

theorem total_cost (hH : 0 < H) (hW : W ≤ 2*shrink 300 X H) (hn : (n:ℝ) ≤ stepsCoeff s * X)
    {c : ℝ} (hc : c ≤ fillCost Gm * baseCost q (shrink 350 X H) X) :
    feeRate Gm U * q * W + (c + n * (extraCost Gm * baseCost q (shrink 350 X H) X) + c) ≤
      μ * (exp (-200*X)*q*H) := by
  have h₀ := d.room_cost hH q
  have h₁ := d.common_cost hH hW q
  have h₂ := hc.trans (mul_le_mul_of_nonneg_left h₀ (fillCost_nonneg Gm))
  have h₃ := mul_le_mul hn (mul_le_mul_of_nonneg_left h₀ (extraCost_nonneg Gm))
    (mul_nonneg (extraCost_nonneg Gm) (baseCost_nonneg q X (shrink_pos _ X hH).le))
    (mul_nonneg (steps_pos s).le d.x_pos.le)
  have h₄ := mul_le_mul_of_nonneg_right d.height
    (mul_nonneg (mul_nonneg (exp_pos (-200*X)).le (Nat.cast_nonneg q)) hH.le)
  linarith only [h₁,h₂,h₃,h₄]

theorem total_loss (ha : 0 < a) (hn : (n:ℝ) ≤ stepsCoeff s*X)
    {c r t : ℝ} (hc : c ≤ fillLoss Gm a * exp (-X))
    (hr : r ≤ rimCoeff Gm * exp (-X)) (ht : t ≤ rimCoeff Gm * exp (-X)) :
    r + c + extraLoss Gm a * (n*exp (-X)) + (t+c) ≤ exp (-κ*B)/8 := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (exp_pos (-X)).le)
    (extraLoss_nonneg Gm ha)
  linarith only [hc,hr,ht,h₁,d.loss]

theorem storage :
    ∀ᶠ H : ℝ in atTop, ∀ (W : ℝ), shrink 300 X H ≤ W →
      ∀ (I : Type) (ℓ : I → ℕ), (∀ i, 0 < ℓ i) → (∀ i, (ℓ i).Coprime Gm.c₀) →
        (∀ i, log (ℓ i) ≤ shrink 399 X H) →
        Storage Gm ℓ X W (shrink 350 X H) (radius (shrink 370 X H)) (radius (shrink 380 X H)) := by
  let μ₀ := (↑(2*s-1:ℕ):ℝ) * exp (-399*X)
  have hμ : 0 < μ₀ := by
    have : 0 < 2*s-1 := by have := NeZero.pos s; omega
    unfold μ₀; positivity
  have h₁ := narrow d.x_pos (show (300:ℝ) < 370 by norm_num)
  have h₂ := narrow d.x_pos (show (350:ℝ) < 370 by norm_num)
  have h₃ := narrow d.x_pos (show (370:ℝ) < 380 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    scale_ge (2*(nodesLog s+2*X)) (exp_pos (-300*X)),
    scale_ge (nodesLog s+2*X) (exp_pos (-350*X)),
    scale_ge (nodesLog s+2*X) hμ,
    radius_reserve (gain σ s*((gain σ s+1)*Gm.Ar)) (exp_pos _).le h₁,
    radius_gain Gm.Ar (exp_pos _).le h₂,
    exp_gain 2 d.modulus,
    radius_reserve ((gain σ s+1)*(Gm.c₀+1)) (exp_pos _).le h₃]
    with H hp ha ht hm hh he hf hg
  intro W hw I ℓ hl hcop hlog
  have hW : nodesLog s+2*X ≤ W/2 := by unfold shrink at hw; linarith only [ha,hw]
  have hT : 1 ≤ shrink 350 X H := by
    unfold shrink; linarith only [d.x,ht,nodesLog_nonneg s]
  have hk (i : I) : (Window.modulus s (ℓ i) : ℝ) + exp (nodesLog s + 2*X) ≤
      radius (shrink 380 X H) := by
    have hl' : (0:ℝ) < ℓ i := by exact_mod_cast hl i
    have hm' : (Window.modulus s (ℓ i) : ℝ) ≤ exp (μ₀*H) := by
      rw [Window.modulus,Nat.cast_pow,← exp_log hl',← exp_nat_mul]
      apply exp_monotone
      unfold μ₀; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlog i) (Nat.cast_nonneg _)
    have hi : exp (nodesLog s + 2*X) ≤ exp (μ₀*H) := exp_monotone hm
    have hx : 2*exp (μ₀*H) ≤ exp (shrink 380 X H) := hf
    exact (by linarith only [hm',hi] : _ ≤ 2*exp (μ₀*H)).trans (hx.trans (exp_le_radius _))
  refine ⟨d.x,hT,hW,ht,radius_pos _,?_,he,hl,hcop,?_,hk,?_⟩
  · simpa only [mul_assoc,shrink] using hh.trans (radius_mono hw)
  · exact fun i => (hlog i).trans (shrink_le d.x_pos.le hp.le (by norm_num))
  · intro i
    have h₀ : Window.modulus s (ℓ i) ≤ radius (shrink 380 X H) := by
      exact_mod_cast (le_add_of_nonneg_right (exp_pos _).le).trans (hk i)
    have he : Gm.c₀*Window.modulus s (ℓ i) + radius (shrink 380 X H) ≤
        (Gm.c₀+1)*radius (shrink 380 X H) := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h₀) _
    apply (Nat.mul_le_mul_left _ he).trans
    rw [← mul_assoc]
    exact hg

end Horizon
end Singmaster.Growing.Transport.Schedule
