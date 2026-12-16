import Growing07.Transport.Bundle
import Growing07.Roots.Gear
import Growing07.Transport.Ready

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Witt
open Singmaster.Growing.Cuts Singmaster.Growing.Graph Singmaster.Growing.Probes Singmaster.Growing.Roots.Timing
open Real (log exp)
open scoped Classical
open Filter

namespace Landing

variable {K : Type} [Field K] [NumberField K]
  {s c₀ k n b M ν d : ℕ} [NeZero s] {B lo hi Y hp ep e : ℝ} {h : ℝ × ℝ}
  {P : Profile (Fin 4) s} {m : Fin 4 → ℕ} {U : Type} [Fintype U] [Nonempty U]
  (D : Roots.Plan (Fin (count (volume n B))) k)
  (F : Frame (𝓞 K) P (Relay.Slots m ν M) U D.ℓ b lo hi Y d hp ep h e)
  (A : Fin n → Vars k → ℤ)
local notation "X₀" => volume n B
local notation "T₀" => top D.L

abbrev Canal (c₀ : ℕ) (i : Fin n) :=
  Encloses (𝓞 K) P F.dst D.ℓ b
    (Relay.masks (m:=m) (ν:=ν) (M:=M) s c₀ (D.baseChannel (A i) s))
    (fun j => Relay.masks s c₀ (D.auxChannel j (A i) s)) h e

variable (c : ∀ i, Canal D F A c₀ i)

def listing : Listing K s n D where
  E := U
  α := Level (Fin 4) s lo
  δ := Level (Fin 4) s hi
  f := F.source
  g := F.target
  x := Box.val
  y := Box.val
  truth u i := F.truth (c i) (Journey.base D K m ν M) u
  aux w i := F.auxiliary (c i) (fun w : D.Label K => w.1) (Journey.aux D m ν M b) w


theorem lifts {G C k₁ k₂ : ℝ}
    (hlo : log (Fintype.card (Level (Fin 4) s lo)) ≤ B)
    (hhi : log (Fintype.card (Level (Fin 4) s hi)) ≤ G/2*B)
    (hu : log (Fintype.card U) ≤ C*D.L)
    (ht : ∀ u, Design (Journey.base D K m ν M u) k₁)
    (ha : ∀ w : D.Label K, Design (Journey.aux D m ν M b w) k₂)
    (h₁ : (n:ℝ)*(hp+(h.1+k₁+h.1)) ≤ T₀*D.L/100)
    (h₂ : (n:ℝ)*(hp+(h.2+k₂+h.2)) ≤ exp (-180*X₀)*(T₀*D.L))
    (hb : b = bits X₀ T₀) (hs : D.Splits K) :
    (listing D F A c).lifts G (n*C) hs := by
  have hbase (u i) : Design ((listing D F A c).truth u i) (hp+(h.1+k₁+h.1)) :=
    F.truth_design (c i) (Journey.base D K m ν M) ht u
  have haux (w i) : Design ((listing D F A c).aux w i) (hp+(h.2+k₂+h.2)) :=
    F.auxiliary_design (c i) (fun w : D.Label K => w.1) (Journey.aux D m ν M b) ha w
  refine ⟨place_balanced (I:=Fin n) F.source_even,place_balanced (I:=Fin n) F.target_even,log_tuple (n:=n) hlo,
    (log_tuple (n:=n) hhi).trans_eq ?_,(log_tuple (n:=n) hu).trans_eq ?_,
    fun u => bundle_inv (W:=(listing D F A c).truth) (u:=u) (hbase u),fun v u => bundle_arch (W:=(listing D F A c).truth) (u:=u) (hbase u) h₁ v,
    fun v w => bundle_arch (W:=(listing D F A c).aux) (u:=w) (haux w) h₂ v,?_⟩
  · unfold volume; rw [mul_left_comm]
  · rw [mul_assoc]
  · intro j v hv u
    rw [← hb]
    let f := Ideal.Quotient.mk ((v.asIdeal^v.e)^b)
    have hker : (v.asIdeal^v.e)^b ≤ RingHom.ker f := by unfold f; rw [Ideal.mk_ker]
    refine Models.lift (J:=(v.asIdeal^v.e)^b)
      (bundle_model (W:=(listing D F A c).truth) (W':=(listing D F A c).aux)
        (u:=u) (v:=D.matchAt j hs v hv u) (f:=f) ?_)
    intro i
    exact F.comparison (c i) (fun w : D.Label K => w.1)
      (Journey.base D K m ν M) (Journey.aux D m ν M b)
      (j:=u) (j':=D.matchAt j hs v hv u) (f:=f) (place_pow_zero v hv b)
      (Journey.model D j hs v hv u f hker)

private theorem left_rate (E V : Type) [Fintype E] [Fintype V] (l : ℝ) :
    exp (-l)*(Fintype.card E:ℝ)*Fintype.card V =
      (Fintype.card (E × V):ℝ)*exp (-l) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_comm]

private theorem right_rate (E V : Type) [Fintype E] [Fintype V] (r : ℝ) :
    (exp (-r)/4 + exp (-r)/2 + exp (-r)/4)*(Fintype.card E:ℝ)*Fintype.card V =
      (Fintype.card (E × V):ℝ)*exp (-r) := by
  rw [show exp (-r)/4 + exp (-r)/2 + exp (-r)/4 = exp (-r) by ring]
  exact left_rate _ _ _

omit [Nonempty U] [Fintype U] in
private theorem view_one {p : ℕ} [Fact p.Prime] (P : Profile (Fin 4) s)
    (x : U → G (Fin 4) s ℤ) :
    P.view (p:=p) 1 x = fun j => sectionAt P.q P.a (castMask p (x j)) := by
  funext j
  rw [Profile.view,one_mul]

theorem splits {l r ω ε δ : ℝ} {E : Fin 4 → ℕ}
    (hc : 0 < c₀) (hdr : Journey.Drive s P.q E m ν M P.a ω ε δ)
    (ht : ∀ i j r, ((D.baseChannel (A i) s).R j).degreeOf r ≤ E (axis j r))
    (ha : ∀ i w j r, ((D.auxChannel w (A i) s).R j).degreeOf r ≤ E (axis j r))
    (hb : (b:ℝ) ≤ ε*ν)
    (hpc : ep = exp (-l)) (hper : e = exp (-r)/4)
    (hstep : Journey.bound s P.a ω ε δ ≤ exp (-r)/2) :
    (listing D F A c).splits P.q c₀ P.a l r A := by
  subst ep e
  filter_upwards [Journey.eventually_regular D K s m hc,
    eventually_all.mpr (fun i => F.truth_splits (c i) (Journey.base D K m ν M)),
    eventually_all.mpr (fun i => F.auxiliary_splits (c i) (fun w : D.Label K => w.1)
      (Journey.aux D m ν M b))] with p hR h₁ h₂ hp' f
  have hr := hR f
  constructor
  · intro i
    let z (u : Labels D.U) := Journey.shift D c₀ (A i) f
      (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u)
    have hx := h₁ i (W.base.comp f) 1 z (exp (-r)/2) (fun u g =>
      (Journey.base_sends D (c₀:=c₀) (A i) hdr hr.nodes f g u (ht i) (hr.true u)).mono hstep)
    rw [left_rate,right_rate] at hx
    simp only [view_one,one_mul] at hx
    exact hx
  · intro i
    let z (w : D.Label K) := Journey.shift D c₀ (A i) f (D.point w)
    have hx := h₂ i (W.base.comp f) 1 z (exp (-r)/2) (fun w g =>
      (Journey.aux_sends D (c₀:=c₀) (b:=b) (A i) hdr hr.nodes f g w (ha i w.1)
        (hr.aux w) hb).mono hstep)
    rw [left_rate,right_rate] at hx
    simp only [view_one,one_mul] at hx
    exact hx

end Landing
end Singmaster.Growing.Transport
