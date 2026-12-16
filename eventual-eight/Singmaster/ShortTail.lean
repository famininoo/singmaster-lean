import Singmaster.ShortPort
import Singmaster.SharpConditional
import Singmaster.Roots.PrimeSetup
import Singmaster.Roots.GearReady
import Singmaster.Transport.Supply

/-! Final quantifier order for the outer theorem.

The price geometry, growth rates and shape are selected first. The roots
and transport bounds have only tail conditions on the number of channels
and then on log N; the sign decoder needs an arithmetic progression for
the channel count. The collision itself is selected last. -/

set_option autoImplicit false
namespace Singmaster
open Roots.Timing Probes Graph Transport Filter Real

theorem eventually_multiple {d : ℕ} (hd : 0 < d) {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n) : ∃ n, d ∣ n ∧ P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact ⟨m*d,dvd_mul_left _ _,hm _ (Nat.le_mul_of_pos_right m hd)⟩


set_option maxHeartbeats 1200000 in
theorem short_outer_of {s q : ℕ} (hs : WittScale s q) (hsource : NarrowScale s q) :
    ∀ d, 2 ≤ d → ¬ Nonempty (Roots.FixedSequence d) := by
  rintro d hd ⟨F⟩
  let : NeZero s := ⟨by have := hs.hs;omega⟩
  let t := 2*(200*q)+10*cost (wElimCost s q)+1+5000*q*(d+1)+d
  obtain ⟨Gm⟩ := exists_geometry (Fin 4) s
  obtain ⟨ρ,γ,a,hρ,hr,hc⟩ := calibrated_small (budget (D₀ q t) (wProbeCost s q t))
    (by unfold budget; positivity)
  obtain ⟨j,κ,B,τ,C,z⟩ := first_of_scale (t:=t) hs (by unfold t;omega)
    (by unfold t;omega) hρ hr hc Gm
  let E := wReserve s q t
  have he : 1 ≤ E := by
    apply Nat.succ_le_of_lt
    unfold E wReserve
    positivity
  let μ := min 1 (γ/1000/C)
  have hg := z.cal.gamma_pos
  have hC := z.hC
  have hμ : 0 < μ := by unfold μ; positivity
  have hm : C*μ ≤ γ/1000 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨g⟩ := Gear.exists_gear (s:=s) κ B z.cal.aperture_pos z.cal.aperture_le
  have hkg := g.admits Gm.c₀ z.hB hg hμ
  let k₀ := 12+2*(d+230)+100*E+t+Roots.Packed.layoutCut E (t-200*q)
  obtain ⟨k,hk,η₀,hη₀,hηk⟩ := ((eventually_ge_atTop k₀).and hkg).exists
  unfold k₀ at hk
  let η := min (min η₀ (1/(8*((E:ℝ)+1)))) (min (1/4) (1/(16*((t:ℝ)+1))))
  have hηE : η*((E:ℝ)) ≤ 1/8 := by
    have ha : η ≤ 1/(8*((E:ℝ)+1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hb := (le_div_iff₀ (show (0:ℝ)<8*(E+1) by positivity)).mp ha
    have : 0 < η := by unfold η; positivity
    linarith only [hb,this]
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηt : η*t ≤ 1/16 := by
    have h : η ≤ 1/(16*((t:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show (0:ℝ) < 16*(t+1) by positivity)).mp h
    linarith only [h',hη]
  have fixed := z.fixed (by omega : 0 < k) hη hη' hηt
  have hng := hηk η hη ((min_le_left _ _).trans (min_le_left _ _))
  have hns := fixed.eventually_schedule (breadth s j τ) (W₀ (Fin 4) s)
  have hnx := (volume_atTop z.hB).eventually (z.ready μ hμ (min_le_left _ _))
  have hne : ∀ᶠ n : ℕ in atTop, 1000*exp (-20*volume n B) ≤ γ :=
    (volume_atTop z.hB).eventually (exp_shrinks (by norm_num) hg 1000)
  have hlog : ∀ᶠ n : ℕ in atTop, ((data k:ℝ)+5)*log 4 ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n,hdn,hn,hX,hr,hf,bulk,Aq,hAq,hclock⟩ :=
    eventually_multiple (d:=(2^(data k+5))^2) (by positivity)
      (hlog.and (hne.and (hnx.and (hng.and hns))))
  obtain ⟨Cgear,_,hfits⟩ := hf Aq hAq
  obtain ⟨C',_,hav⟩ := hr Aq hAq
  let fees := 1600*(words (volume n B):ℝ)*(1+Price.fmtSlope k (D₀ q t)
    (wProbeCost s q t) (volume n B) (rangeG s j) ((n:ℝ)*(C'+Cgear)))
  have hE : ∀ᶠ H : ℝ in atTop, fees ≤ top H := by
    filter_upwards [eventually_ge_atTop fees] with H hH
    exact hH.trans (Nat.le_ceil _)
  have htq : 0 < t-200*q := by have := hs.hq; have := z.ht; omega
  obtain ⟨D,u,⟨hfit,hav',hT⟩,hl₀,code,htrue,haux⟩ :=
    bulk.instantiate hclock F (by omega) (by omega) (by omega) (E:=E) (by omega)
      (by omega) (Nat.mul_pos htq (by omega)) (by omega) (hfits.and (hav.and hE))
        (230+E+d+wElimCost s q*d+1)
  obtain ⟨K,hK,hNK,_,_,hspl⟩ := D.exists_field
  have ho := u.window.sorted
  have rates : Rates d k E (D.l 1+D.U 1) D.l η :=
    ⟨hd,he,by omega,by omega,u.window.shape.bound 1,by omega,by omega,
      hη.le,u.window.shape.hη',hηE⟩
  have sites : ∀ᶠ p : ℕ in atTop, Site d k E (D.l 1+D.U 1) D.l η p s q t := by
    filter_upwards [eventually_gt_atTop (10*(D.l 1+D.U 1)^2),eventually_gt_atTop (wElimCost s q)]
      with p hp hp'
    exact ⟨rates,hs,z.ht,by unfold t; omega,by unfold t; omega,rfl,by omega,by omega,
      by omega,hp,hp'⟩
  have hcw := certify D code K hsource u.window.shape sites u.clock.probes htrue haux
  have rd := g.ready Gm hfit u
  exact Cuts.exclude_supply u (z.scales n bulk.hn) (rangeG_pos s j) hn hdn hT
    (z.loss n bulk.hn) hspl hcw (fun A hA => Transport.supply u rd hav' z.hW hm hX A hA hspl)

theorem sharp_from_scale
    (h : ∃ s q : ℕ, WittScale s q ∧ NarrowScale s q)
    (hG : Outer) (hBST : FixedPairFinite) (hin : PublishedInner) :
    ∃ T, 2 ≤ T ∧ ∀ t ≥ T, (solutions t).ncard ≤ 8 ∧ N t ≤ 8 := by
  obtain ⟨s,q,hs,hsource⟩ := h
  exact eventual_sharp8_of hG (short_outer_of hs hsource) hBST hin

end Singmaster
