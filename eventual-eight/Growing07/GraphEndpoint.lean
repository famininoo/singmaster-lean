import Growing07.GraphCeiling
import Growing07.Price.WittLift

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ABC.Witt
open Singmaster.Growing.Graph Singmaster.Growing.Transport
open Singmaster.Growing.Roots (Plan)
open Singmaster.Growing.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}
open OAI.NumberTheory.ABC Probes Filter
variable {s p c₀ : ℕ} [NeZero s] [Fact p.Prime]

omit [NumberField K] in
theorem eventually_unit {x : 𝓞 K} (s : ℕ) [NeZero s] (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (F : 𝓞 K →+* Relay.Wp p s), IsUnit (F x) := by
  filter_upwards [Price.eventually_red_ne_zero hx] with p hp _ F
  rw [W.isUnit_iff]
  exact isUnit_iff_ne_zero.mpr (hp (W.base.comp F))

structure Regular (c₀ : ℕ) (m : Fin 4 → ℕ) (F : 𝓞 K →+* Relay.Wp p s) : Prop where
  central : IsUnit ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))
  nodes : ∀ i, m i ≤ p
  true : ∀ u i, IsUnit (F (baseDen D K u i))
  aux : ∀ w i, IsUnit (F (D.den w i))

theorem eventually_regular [Fintype ι] (K : Type) [Field K] [NumberField K]
    (s : ℕ) [NeZero s] (m : Fin 4 → ℕ) (hc : 0 < c₀) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (F : 𝓞 K →+* Relay.Wp p s), Regular D c₀ m F := by
  have hx : (c₀:𝓞 K) * D.c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Int.cast_ne_zero.mpr D.c_pos.ne')
  have hu (u : Labels D.U) (i : Fin 2) : baseDen D K u i ≠ 0 :=
    Int.cast_ne_zero.mpr (D.trueDen_ne u i)
  filter_upwards [eventually_unit s hx,
    eventually_all.mpr (fun i => eventually_ge_atTop (m i)),
    eventually_all.mpr (fun u => eventually_all.mpr (fun i => eventually_unit s (hu u i))),
    eventually_all.mpr (fun w : D.Label K => eventually_all.mpr
      (fun i => eventually_unit s (D.den_ne w i)))] with p h₁ h₂ h₃ h₄ _ F
  exact ⟨by simpa only [map_mul,map_natCast,map_intCast] using h₁ F,h₂,
    fun u i => h₃ u i F, fun w i => h₄ w i F⟩

omit [NeZero s] in
theorem center_aux (F : 𝓞 K →+* Relay.Wp p s) (w : D.Label K) :
    F ∘ D.point w ∈ wThrough (substitute (ZMod p) p s k) ⁻¹'
      wCenters p s (ZMod p) sx sg sy (lengths D.l D.U) := by
  rw [Set.mem_preimage,Plan.point,point_map]
  exact wThrough_point_mem_wCenters_of_map F _ _ _ _ _ _ (D.digit_eq w) (D.equation w)

omit [NumberField K] in
theorem shift_eq {I : Type} (F : 𝓞 K →+* Relay.Wp p s)
    (A : I → Vars k → ℤ) (z : Vars k → 𝓞 K) (g : I → Relay.GG p s) :
    (fun i => g i * tau (shift D c₀ (A i) F z)) =
      shifted ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s)) g (polarCenter A (F ∘ z)) := by
  funext i
  simp only [shift,shifted,polarCenter,mul_assoc,Function.comp_apply]
  exact (tau_commute _ _).eq.symm

omit [NumberField K] in
theorem shift_true_eq {I : Type} (F : 𝓞 K →+* Relay.Wp p s)
    (A : I → Vars k → ℤ) (u : Labels D.U) (g : I → Relay.GG p s) :
    (fun i => g i * tau (shift D c₀ (A i) F (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u))) =
      shifted ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s)) g
        (polarCenter A (truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d u)) := by
  rw [shift_eq,truePoint_map]

end Singmaster.Growing.Journey
