import Growing07.Transport.Position

/-!
# The transport schedule theorem

This discharges the eventual parameter choices without varying the
geometric data after a prime is chosen. The label shifts and the graph
blocks themselves remain the input of the Frame API.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j : ℕ} [NeZero s]
  {Gm : Geometry σ s} {a κ μ X B Aq : ℝ}

theorem eventual_q (hA : 1 ≤ Aq) {C : ℝ} (hc : 0 < C) (M : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ q : ℕ, H/Aq ≤ q → M ≤ C*q := by
  have hp := zero_lt_one.trans_le hA
  filter_upwards [scale_ge M (div_pos hc hp)] with H h
  intro q hq
  apply h.trans
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hq hc.le

theorem available (p : Policy Gm a κ j B) (d : Horizon Gm a κ B (hi σ s j B) μ X)
    (hA : 1 ≤ Aq) :
    ∀ᶠ H : ℝ in atTop, Available Gm a κ j B (facility Gm (hi σ s j B)) μ X Aq
      (digits σ s Aq) H := by
  have hAq : 0 < Aq := zero_lt_one.trans_le hA
  let U := hi σ s j B
  let S := lo σ s B
  have hu : 0 < U := zero_lt_one.trans_le p.high.one
  have h₀ : 0 < headroom s S ^ 2 := pow_pos (exp_pos _) _
  have h₁ : 0 < headroom s U ^ 2 := pow_pos (exp_pos _) _
  let need := (2*Aq)*(2*(W₀ σ s:ℝ))^2
  filter_upwards [eventually_gt_atTop (0:ℝ),
    scale_ge U (exp_pos (-388*X)),
    scale_ge (feeRate Gm S * U) (exp_pos (-200*X)),
    scale_ge (2*X) d.pos,
    eventual_q hA h₀ need,
    eventual_q hA h₁ need,
    eventual_q hA (exp_pos (-X)) (2*W₀ σ s),
    d.storage]
    with H hH hsmall hearly hcut hq₀ hq₁ hq₂ hs
  have hw : U ≤ shrink 300 X H := hsmall.trans
    (shrink_le d.x_pos.le hH.le (by norm_num : (300:ℝ) ≤ 388))
  obtain ⟨m,hm,hm'⟩ := exists_level s hu hw
  obtain ⟨n,hn,hn'⟩ := exists_level s (shrink_pos 388 X hH) (d.start hH)
  have hW := hm'.trans (mul_le_mul_of_nonneg_right (ratio_le s) (shrink_pos 300 X hH).le)
  have hZ := hn'.trans (mul_le_mul_of_nonneg_right (ratio_le s) (mul_pos d.pos hH).le)
  have hZ' := hZ.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hH.le d.small) (by norm_num))
  have hU : U ≤ H := hw.trans (shrink_le_self d.x_pos.le hH.le (by norm_num))
  intro P ha hq hq' b hb hb' R D I _ _ _ _ _ ℓ hl hcop hlog
  have pp : Policy Gm P.a κ j B := ha ▸ p
  have dd : Horizon Gm P.a κ B U μ X := ha ▸ d
  have pos : Position Gm P κ μ X B Aq H (level s U m)
      (level s (shrink 388 X H) n) j n :=
    ⟨pp,dd,hH,hq',hU,hearly,hm,hW,hn,hZ,by linarith only [hcut],tail_steps d.x hH hZ'⟩
  have hmesh : Thin P (exp (-X)) := by
    have hn' : exp (-X) ≤ 3 * headroom s U := by linarith only [d.floor,exp_pos (-X)]
    exact ⟨exp_pos _,hn'.trans pp.high.small,
      (mul_le_mul_of_nonneg_left hn' (by positivity)).trans pp.high.thin,hq₂ P.q hq⟩
  have cq : 2*H ≤ 2*Aq*P.q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hAq).mp hq) (by norm_num)
  have c₀ : level s S j ≤ 2*Aq*P.q :=
    (hU.trans (show H ≤ 2*H by linarith only [hH])).trans cq
  have c₁ : level s U m ≤ 2*Aq*P.q :=
    (hW.trans (mul_le_mul_of_nonneg_left
      (shrink_le_self d.x_pos.le hH.le (by norm_num)) (by norm_num))).trans cq
  have hc : 0 < 2*Aq := by positivity
  exact commit pos (hs _ hm I ℓ hl hcop hlog) hmesh hb hb'
    (Account.make pp.room le_rfl le_rfl (exp_pos _).le hc c₀ (hq₀ _ hq))
    (Account.make pp.high le_rfl le_rfl (exp_pos _).le hc c₁ (hq₁ _ hq))
    (Account.make pp.high hsmall (exp_pos _).le d.floor hc (hZ'.trans cq) (hq₁ _ hq))
    R D

theorem ready (Gm : Geometry σ s) {a κ : ℝ} {j : ℕ} (ha : 0 < a) (_ha' : a ≤ 1/4)
    (hk : 0 < κ) (hj : 2*(κ+1) ≤ ratio s ^ j * lambda σ s) :
    ∀ᶠ B : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ Ready Gm a κ j B C := by
  filter_upwards [policy Gm ha hk hj] with B hB
  refine ⟨facility Gm (hi σ s j B),facility_pos _ _,?_⟩
  intro μ hp hu
  filter_upwards [horizon Gm a κ B (hi σ s j B) hp hu] with X hx
  intro Aq hA
  exact ⟨digits σ s Aq,digits_pos σ s hA,available hB hx hA⟩

end Singmaster.Growing.Transport.Schedule
