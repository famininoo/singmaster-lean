import Growing07.CutOffer
import Singmaster.InteriorBridge
import Growing07.Roots.PrimeSetup
import Growing07.Roots.GearReady
import Growing07.Transport.Supply

/-! Final quantifier order for the outer theorem.

The price geometry, growth rates and shape are selected first. The roots
and transport bounds have only tail conditions on the number of channels
and then on log N; the sign decoder needs an arithmetic progression for
the channel count. The collision itself is selected last. -/

set_option autoImplicit false
namespace Singmaster.Growing
open Roots.Timing Probes Graph Transport Filter Real

theorem eventually_multiple {d : ℕ} (hd : 0 < d) {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n) : ∃ n, d ∣ n ∧ P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact ⟨m*d,dvd_mul_left _ _,hm _ (Nat.le_mul_of_pos_right m hd)⟩

/-- There is an absolute cutoff m excluding every pair of left-half
representations of the same N with m+2 ≤ k₁ < K and K^(m K) ≤ N. -/
theorem outer : Outer := by
  by_contra ho
  obtain ⟨s,q,t,j,ρ,γ,a,κ,B,τ,C,ns,Gm,z⟩ := Roots.Timing.first
  let μ := min 1 (γ/1000/C)
  have hg := z.cal.gamma_pos
  have hC := z.hC
  have hμ : 0 < μ := by unfold μ; positivity
  have hm : C*μ ≤ γ/1000 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨g⟩ := Gear.exists_gear (s:=s) κ B z.cal.aperture_pos z.cal.aperture_le
  have hkg := g.admits Gm.c₀ z.hB hg hμ
  obtain ⟨k,hk,η₀,hη₀,hηk⟩ := ((eventually_gt_atTop (0:ℕ)).and hkg).exists
  let η := min η₀ (min (1/4) (1/(16*((t:ℝ)+1))))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηt : η*t ≤ 1/16 := by
    have h : η ≤ 1/(16*((t:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show (0:ℝ) < 16*(t+1) by positivity)).mp h
    linarith only [h',hη]
  have fixed := z.fixed hk hη hη' hηt
  have hng := hηk η hη (min_le_left _ _)
  have hns := fixed.eventually_schedule (breadth s j τ) (W₀ (Fin 4) s)
  have hnx := (volume_atTop z.hB).eventually (z.ready μ hμ (min_le_left _ _))
  have hne : ∀ᶠ n : ℕ in atTop, 1000*exp (-20*volume n B) ≤ γ :=
    (volume_atTop z.hB).eventually (exp_shrinks (by norm_num) hg 1000)
  have hlog : ∀ᶠ n : ℕ in atTop, ((k:ℝ)+5)*log 4 ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n,hd,hn,hX,hr,hf,bulk,Aq,hAq,hclock⟩ :=
    eventually_multiple (d:=(2^(k+5))^2) (by positivity)
      (hlog.and (hne.and (hnx.and (hng.and hns))))
  obtain ⟨Cgear,_,hfits⟩ := hf Aq hAq
  obtain ⟨C',_,hav⟩ := hr Aq hAq
  let E := 1600*(words (volume n B):ℝ)*(1+Price.fmtSlope k (D₀ q t)
    (wProbeCost s q t) (volume n B) (rangeG s j) ((n:ℝ)*(C'+Cgear)))
  have hE : ∀ᶠ H : ℝ in atTop, E ≤ top H := by
    filter_upwards [eventually_ge_atTop E] with H hH
    exact hH.trans (Nat.le_ceil _)
  obtain ⟨D,u,⟨hfit,hav',hT⟩,_⟩ := bulk.instantiate hclock ho (hfits.and (hav.and hE)) 0
  obtain ⟨K,hK,hNK,_,_,hs⟩ := D.exists_field
  have rd := g.ready Gm hfit u
  exact Cuts.exclude_supply u (z.scales n bulk.hn) (rangeG_pos s j) hn hd hT
    (z.loss n bulk.hn) hs (fun A hA => Transport.supply u rd hav' z.hW hm hX A hA hs)

/-- Singmaster's conjecture relative only to the interior theorem. -/
theorem singmaster_of_inner (hi : InteriorInput) : Statement :=
  of_conflict_and_interior outer hi

open Topology in
theorem asymptotic_of_outer (ho : Outer) : OuterAsymptotic := by
  obtain ⟨m, hm⟩ := outer_iff_cutoff.mp ho
  intro t u v hu hv hlt h₁ h₂ h₃
  have hp : 0 < (m:ℝ)+1 := by positivity
  obtain ⟨n, hu', ht, hr⟩ := ((h₁.eventually (eventually_ge_atTop (m+2))).and
    ((h₂.eventually (eventually_gt_atTop 0)).and
      (h₃.eventually (gt_mem_nhds (one_div_pos.mpr hp))))).exists
  refine hm (t n) (u n) (v n) ⟨hu n,hv n,hu',hlt n,?_⟩
  have hv' : (1:ℝ) ≤ (v n).2 := by exact_mod_cast (hv n).1
  have ht' : 0 < (t n:ℝ) := by
    obtain ⟨hk,ha,he⟩ := hv n
    have := row_le_choose hk ha
    exact_mod_cast (by omega : 0 < t n)
  have hr' := (div_lt_div_iff₀ ht hp).mp hr
  have hnn := mul_nonneg (Nat.cast_nonneg ((v n).2)) (Real.log_nonneg hv')
  have hpow : ((v n).2:ℝ)^(m*(v n).2) ≤ (t n:ℝ) := by
    apply (Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hv') _) ht').mp
    rw [Real.log_pow,Nat.cast_mul]
    linarith only [hr',hnn]
  exact_mod_cast hpow

theorem outer_asymptotic : OuterAsymptotic := asymptotic_of_outer outer

theorem outer_uniform : ∃ m : ℕ, ∀ t : ℕ, (outside t m).ncard ≤ 1 := by
  obtain ⟨m, hm⟩ := outer_iff_cutoff.mp outer
  exact ⟨m,outside_unique hm⟩

end Singmaster.Growing
