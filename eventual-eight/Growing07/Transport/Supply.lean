import Growing07.Transport.Landing

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Witt
open Singmaster.Growing.Cuts Singmaster.Growing.Graph Singmaster.Growing.Probes Singmaster.Growing.Roots.Timing
open Real (log exp)
open scoped Classical
open Filter

/-!
# Integral transport data on the common schedule

The same fixed characteristic-zero frame works for all channels,
true labels and auxiliary labels. Its two leakage estimates hold
after reduction for every sufficiently large prime.
-/

private theorem shipping {n Q T : ℕ} {X γ C μ H : ℝ}
    (hγ : 0 < γ) (h : (n:ℝ)*Q ≤ (T:ℝ)/γ) (hH : 0 ≤ H) (hX₀ : 0 ≤ X)
    (hμ : C*μ ≤ γ/1000) (hX : 1000*exp (-20*X) ≤ γ) :
    (n:ℝ)*(exp (-200*X)*Q*H+(C*μ*Q*H+γ/1000*Q*H+C*μ*Q*H)) ≤ T*H/100 ∧
    (n:ℝ)*(exp (-200*X)*Q*H+(exp (-200*X)*Q*H+exp (-200*X)*Q*H+exp (-200*X)*Q*H)) ≤
       exp (-180*X)*(T*H) := by
  have h₁ : exp (-200*X) ≤ γ/1000 * exp (-180*X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show exp (-20*X) ≤ γ/1000 by linarith)
      (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  have h₂ : exp (-200*X) ≤ γ/1000 :=
    h₁.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith)))
  have hqt := (le_div_iff₀ hγ).mp h
  have hq := mul_le_mul_of_nonneg_right hqt hH
  have loc {x y : ℝ} (hxy : x ≤ y) :
      (n:ℝ)*(x*Q*H) ≤ (n:ℝ)*(y*Q*H) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg Q)) hH)
      (Nat.cast_nonneg n)
  constructor
  · linarith only [loc h₂,loc hμ,hq,mul_nonneg (Nat.cast_nonneg T) hH]
  · have hq' := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-180*X)).le
    have h0 : 0 ≤ exp (-180*X)*(T*H) := by positivity
    linarith only [loc h₁,hq',h0]

variable {K : Type} [Field K] [NumberField K]
  {s q t k n j : ℕ} [NeZero s]
  {η ρ γ a κ B w Aq μ C C' Cgear : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
  {Gm : Geometry (Fin 4) s} {g : Gear s a κ B}
local notation "X₀" => volume n B
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "b₀" => bits X₀ T₀
local notation "m₀" => g.m D
local notation "ν₀" => g.ν Q₀

theorem supply
    (u : Run s q t k Gm.c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
    (r : g.Ready Gm D γ μ η Cgear)
    (hav : Schedule.Available Gm a κ j B C μ X₀ Aq C' D.L)
    (hB : 2*(W₀ (Fin 4) s:ℝ) ≤ B)
    (hμ : C*μ ≤ γ/1000)
    (hX : 1000*exp (-20*X₀) ≤ γ)
    (A : Fin n → Vars k → ℤ) (hA : ∀ i, Roots.Plan.Signs (A i))
    (hs : D.Splits K) :
    Cuts.Supply s Gm.c₀ γ a (2*Schedule.ratio s^j) ((n:ℝ)*(C'+Cgear))
      (Schedule.lambda (Fin 4) s*B) (κ*B) A hs := by
  let P : Profile (Fin 4) s := ⟨Q₀,a,u.clock.many,g.a_pos,g.a_small⟩
  let : Nonempty (Relay.Slots m₀ ν₀ g.M) :=
    ⟨fun _ => 0,fun i => ⟨⟨0,r.nm i⟩,⟨0,r.pos⟩⟩⟩
  obtain ⟨U,fU,nU,hU,⟨F⟩⟩ := hav P rfl u.clock.lower u.clock.upper
    b₀ u.clock.bpos u.clock.bmax (𝓞 K) (Relay.Slots m₀ ν₀ g.M) _ D.ℓ
    (fun i => (D.hp i).pos) u.window.coprime₀ (fun i => (u.window.interval i).2)
  let c (i : Fin n) : Landing.Canal D F A Gm.c₀ i :=
    Classical.choice (F.enclose (r.masks (A i) (hA i)))
  refine ⟨Landing.listing D F A c,?_,?_⟩
  · obtain ⟨hlo,hhi⟩ := Schedule.alphabet hB j
    obtain ⟨hp,hp'⟩ := shipping u.bulk.fixed.cal.gamma_pos u.clock.total u.Hpos.le
      (zero_le_one.trans u.bulk.hX) hμ hX
    refine Landing.lifts D F A c (k₁:=γ/1000*Q₀*D.L) (k₂:=exp (-200*X₀)*Q₀*D.L)
      hlo ?_ ?_ ?_ ?_ hp hp' rfl hs
    · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hhi
    · rw [add_mul]
      exact hU.trans (add_le_add le_rfl r.slots)
    · intro u'
      exact (Journey.base_design D (s:=s) r.baseCeil u' r.baseCap).mono r.baseCost
    · intro w'
      exact (Journey.aux_design D (s:=s) r.auxCeil w' (r.auxCap w'.1)
        u.clock.bpos r.limit).mono (r.auxCost w'.1)
  · refine Landing.splits D F A c u.bulk.fixed.hc₀ r.drive
      (fun i => r.baseDegree (A i) (hA i)) (fun i => r.auxDegree (A i) (hA i))
      r.eps ?_ ?_ ?_
    · rw [neg_mul]
    · rw [neg_mul]
    · rw [← neg_mul]
      exact g.good

end Singmaster.Growing.Transport
