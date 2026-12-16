import Growing07.Transport.Horizon

/-!
# Simultaneous pricing at a common physical length H
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Filter

variable {σ I : Type} [Fintype σ] [DecidableEq σ] {s j n b : ℕ} [NeZero s]
  {P : Profile σ s} {Gm : Geometry σ s} {ℓ : I → ℕ}
  {a κ μ X U B H W Z Aq : ℝ}

def facility (Gm : Geometry σ s) (U : ℝ) := 1+2*feeRate Gm U
def digits (σ : Type) [Fintype σ] (s : ℕ) (Aq : ℝ) :=
  6*cardRate σ s + 4*Aq + 2*cardCoeff σ s

theorem facility_pos (Gm : Geometry σ s) (U : ℝ) : 0 < facility Gm U :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (feeRate_nonneg _ _))

theorem digits_pos (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] {Aq : ℝ} (ha : 1 ≤ Aq) :
    0 < digits σ s Aq := by
  unfold digits
  linarith only [ha,cardCoeff_nonneg σ s,cardRate_nonneg σ s]

def charge (Gm : Geometry σ s) (q n : ℕ) (X H : ℝ) :=
  n * (extraCost Gm * baseCost q (shrink 350 X H) X)
def balance (Gm : Geometry σ s) (q n : ℕ) (U X H Z : ℝ) : ℝ × ℝ :=
  (feeRate Gm U * q * Z + charge Gm q n X H,charge Gm q n X H)

structure Position (Gm : Geometry σ s) (P : Profile σ s) (κ μ X B Aq H W Z : ℝ)
    (j n : ℕ) : Prop where
  plan : Policy Gm P.a κ j B
  hor : Horizon Gm P.a κ B (hi σ s j B) μ X
  pos : 0 < H
  aq : (P.q:ℝ) ≤ Aq*H
  hi_small : hi σ s j B ≤ H
  early : feeRate Gm (lo σ s B) * hi σ s j B ≤ shrink 200 X H
  buffer : shrink 300 X H ≤ W
  buffer' : W ≤ 2*shrink 300 X H
  late : μ*H ≤ Z
  late' : Z ≤ 2*(μ*H)
  cutoff : X ≤ μ*H/2
  layers : (n:ℝ) ≤ stepsCoeff s*X

namespace Position
variable (d : Position Gm P κ μ X B Aq H W Z j n)

include d

theorem start : shrink 388 X H ≤ W :=
  (shrink_le d.hor.x_pos.le d.pos.le (by norm_num : (300:ℝ) ≤ 388)).trans d.buffer

theorem insert : μ*H/2 ≤ Z := (half_le_self (mul_nonneg d.hor.pos.le d.pos.le)).trans d.late

theorem small_w : W ≤ 2*H := d.buffer'.trans (mul_le_mul_of_nonneg_left
  (shrink_le_self d.hor.x_pos.le d.pos.le (by norm_num)) (by norm_num))

theorem small_z : Z ≤ 2*H := d.late'.trans (mul_le_mul_of_nonneg_left
  (mul_le_of_le_one_left d.pos.le d.hor.small) (by norm_num))

theorem prefix_cost :
    feeRate Gm (lo σ s B) * P.q * hi σ s j B ≤ exp (-200*X)*P.q*H := by
  have ht := mul_le_mul_of_nonneg_right d.early (Nat.cast_nonneg P.q)
  unfold shrink at ht
  linarith only [ht]

theorem digits_bound :
    (cardRate σ s * hi σ s j B + P.q) + (cardRate σ s * W + P.q) +
        (cardRate σ s * Z + P.q) + (cardCoeff σ s * W + log P.q) ≤ digits σ s Aq * H := by
  have h₀ := cardRate_nonneg σ s
  have h₁ := mul_le_mul_of_nonneg_left d.hi_small h₀
  have h₂ := mul_le_mul_of_nonneg_left d.small_w h₀
  have h₃ := mul_le_mul_of_nonneg_left d.small_z h₀
  have h₄ := mul_le_mul_of_nonneg_left d.small_w (cardCoeff_nonneg σ s)
  have h₅ := log_le_sub_one_of_pos (show (0:ℝ) < P.q by exact_mod_cast q_ge P)
  unfold digits
  linarith only [h₁,h₂,h₃,h₄,h₅,d.aq,mul_nonneg h₀ d.pos.le]

variable (v : Storage Gm ℓ X W (shrink 350 X H)
  (radius (shrink 370 X H)) (radius (shrink 380 X H)))
  (f : Thin P (exp (-X))) (hb : 0 < b) (hb' : (b:ℝ) ≤ exp (-9*X)*P.q)
local notation "wnd" => v.window f hb hb'
local notation "end₀" => hi σ s j B

theorem price :
    (wnd).price (feeRate Gm end₀ * P.q * W) (balance Gm P.q n end₀ X H Z) ≤
      (facility Gm end₀ * μ * P.q * H, exp (-200*X)*P.q*H) := by
  have hc := d.hor.total_cost d.pos d.buffer' d.layers (v.reserve f hb hb').fee
  have hq := (Nat.cast_nonneg P.q : (0:ℝ) ≤ P.q)
  have hd := mul_le_mul_of_nonneg_left d.late' (mul_nonneg (feeRate_nonneg Gm end₀) hq)
  have he₀ : exp (-200*X) ≤ 1 := exp_le_one_iff.mpr (by linarith only [d.hor.x])
  have he₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he₀ (mul_nonneg hq d.pos.le)) d.hor.pos.le
  have he₂ := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (exp_pos (-200*X)).le hq) d.pos.le) d.hor.small
  constructor
  · simp only [Window.price,Window.arm,Window.mouth,zero_add,Prod.fst_add,balance,charge,facility]
    linarith only [hc,hd,he₁]
  · simp only [Window.price,Window.arm,Window.mouth,zero_add,Prod.snd_add,balance,charge]
    exact hc.trans he₂

theorem leakage (m : ℕ) :
    (wnd).leak (lossCoeff Gm P.a * packet s end₀ 0 m) (shrink 388 X H) (μ*H/2) Z
      (extraLoss Gm P.a * packet s end₀ (exp (-X)) n) ≤ exp (-κ*B)/4 := by
  have hr : (wnd).rim (shrink 388 X H) W ≤ rimCoeff Gm * exp (-X) := by
    have h₀ : shrink 388 X H - W ≤ -X := by
      linarith only [d.hor.gap d.pos, d.buffer, v.ample, nodesLog_nonneg s,v.x]
    exact mul_le_mul_of_nonneg_left (exp_monotone h₀) (rimCoeff_nonneg Gm)
  have ht : (wnd).rim (μ*H/2) Z ≤ rimCoeff Gm * exp (-X) :=
    mul_le_mul_of_nonneg_left (exp_monotone (by linarith only [d.late,d.cutoff]))
      (rimCoeff_nonneg Gm)
  have hl := d.hor.total_loss P.pos d.layers (v.reserve f hb hb').leak hr ht
  change lossCoeff Gm P.a * packet s end₀ 0 m +
    ((wnd).rim (shrink 388 X H) W + (wnd).err +
      extraLoss Gm P.a * packet s end₀ (exp (-X)) n + ((wnd).rim (μ*H/2) Z + (wnd).err)) ≤ _
  simp only [packet,mul_zero,add_zero]
  linarith only [hl,d.plan.usual,d.plan.special]

end Position

theorem commit {m : ℕ}
    (d : Position Gm P κ μ X B Aq H (level s (hi σ s j B) m)
      (level s (shrink 388 X H) n) j n)
    (v : Storage Gm ℓ X (level s (hi σ s j B) m) (shrink 350 X H)
      (radius (shrink 370 X H)) (radius (shrink 380 X H)))
    (f : Thin P (exp (-X))) (hb : 0 < b) (hb' : (b:ℝ) ≤ exp (-9*X)*P.q)
    (h₀ : Account Gm P (lo σ s B) (lo σ s B) 0 j)
    (h₁ : Account Gm P (hi σ s j B) (hi σ s j B) 0 m)
    (h₂ : Account Gm P (hi σ s j B) (shrink 388 X H) (exp (-X)) n)
    (R D : Type) [CommRing R] [IsDomain R] [CharZero R] [Fintype D] [Nonempty D] :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U),
      log (Fintype.card U) ≤ digits σ s Aq * H + log (Fintype.card D) ∧
      Nonempty (Frame R P D U ℓ b (lo σ s B) (hi σ s j B)
        (μ * H / 2) (radius (exp (-380 * X) * H))
        (exp (-200*X) * P.q * H) (exp (-lambda σ s * B))
        (facility Gm (hi σ s j B) * μ * P.q * H, exp (-200*X) * P.q * H) (exp (-κ*B)/4)) := by
  have c := v.reserve f hb hb'
  obtain ⟨_,hd₀,p₀⟩ := h₀.ordinary (R:=R)
  obtain ⟨_,hd₁,p₁⟩ := h₁.ordinary (R:=R)
  obtain ⟨_,hd₂,p₂⟩ := c.folded (R:=R) h₂
  have hs : radius (shrink 388 X H) ≤ radius (shrink 370 X H) :=
    radius_mono (shrink_le d.hor.x_pos.le d.pos.le (by norm_num))
  have hu := (add_le_add (add_le_add (add_le_add hd₀ hd₁) hd₂)
    (v.log_pad f hb hb')).trans d.digits_bound
  exact Window.budget D c.room (shrink_pos _ _ d.pos).le d.start hs
    (half_pos (mul_pos d.hor.pos d.pos)).le d.insert p₀ p₁ p₂ hu d.prefix_cost d.plan.shared
    (d.price v f hb hb') (d.leakage v f hb hb' m)

end Singmaster.Growing.Transport.Schedule
