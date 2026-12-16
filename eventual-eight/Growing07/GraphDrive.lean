import Growing07.GraphTrips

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

variable (f : 𝓞 K →+* S)
def atShift (p : Probes.Vars k → 𝓞 K) (d : Fin 2 → 𝓞 K) : Fin 4 → S :=
  Graph.Array.join (fun i => f (p (Probes.x i))) (fun i => Ring.inverse (f (d i)))

omit [NumberField K] in
@[simp] theorem atShift_x (p : Probes.Vars k → 𝓞 K) (d : Fin 2 → 𝓞 K) (i : Fin 2) :
    atShift f p d (axis i 0) = f (p (Probes.x i)) := by
  simp [atShift, Graph.Array.join]

omit [NumberField K] in
@[simp] theorem atShift_w (p : Probes.Vars k → 𝓞 K) (d : Fin 2 → 𝓞 K) (i : Fin 2) :
    atShift f p d (axis i 1) = Ring.inverse (f (d i)) := by
  simp [atShift, Graph.Array.join]

local notation "TR" => Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d
def baseDen (K : Type) [Field K] (u : Labels D.U) (i : Fin 2) : 𝓞 K := D.trueDen u i

def Motion (A : ℤ → Fin 4 → Axis.Op (𝓞 K)) (z : Fin 4 → S) (b : ℕ) : Prop :=
  ∀ (e : ℤ) (i : Fin 4), f (A e i).num = f (A e i).den * ((e:S)*z i) ∧ (A e i).width = b

omit [NumberField K] in
theorem base_motion (u : Labels D.U) (hd : ∀ i, IsUnit (f (baseDen D K u i))) :
    Motion f (baseOp D K u) (atShift f (TR u) (baseDen D K u)) 1 := by
  intro e
  apply at_all
  · intro i
    rw [atShift_x,baseOp,pick_first]
    simp [Axis.Op.plain,Probes.truePoint,trueX,Roots.node]
  · intro i
    rw [atShift_w,baseOp,pick_second]
    constructor
    · simp only [Axis.Op.plain,map_intCast]
      have h := Ring.mul_inverse_cancel _ (hd i)
      unfold baseDen at *
      simp only [map_intCast] at h ⊢
      rw [mul_left_comm,h,mul_one]
    · rfl

theorem aux_motion (w : D.Label K) (b : ℕ) (hd : ∀ i, IsUnit (f (D.den w i))) :
    Motion f (auxOp D w b) (atShift f (D.point w) (D.den w)) b := by
  intro e
  apply at_all
  · intro i
    rw [atShift_x,auxOp,pick_first]
    simp [Plan.point]
  · intro i
    rw [atShift_w,auxOp,pick_second]
    constructor
    · simp only [map_intCast]
      rw [mul_left_comm,Ring.mul_inverse_cancel _ (hd i),mul_one]
    · rfl

variable {p s q c₀ : ℕ} [Fact p.Prime] [NeZero s] {E : Fin 4 → ℕ} {a ω ε δ : ℝ}

structure Drive (s q : ℕ) (E m : Fin 4 → ℕ) (ν M : ℕ) (a ω ε δ : ℝ) : Prop where
  fit : ∀ i, Fit (Fin 4) s (E i) q (m i) ν a ω
  many : W₀ (Fin 4) s ≤ q
  bad : 3 ≤ δ*(M+1)
  width : 1 ≤ ε*ν

def bound (s : ℕ) (a ω ε δ : ℝ) := 2*Grid.rate (Fin 4) s a ω ε + δ

omit [NumberField K] in
theorem Drive.sends (h : Drive s q E m ν M a ω ε δ) (hp : ∀ i, m i ≤ p)
    (F : 𝓞 K →+* Relay.Wp p s) (g : Relay.GG p s) {H : Roots.Channel}
    (hD : ∀ i r, (H.R i).degreeOf r ≤ E (axis i r))
    {z : Fin 4 → Relay.Wp p s} {c : Relay.Wp p s} (hc : Graph.Array.MappedSeam s c₀ m M H z c)
    {A : ℤ → Fin 4 → Axis.Op (𝓞 K)} (hz : Motion F A z b) (hb : b ≤ ε * ν) :
    Sends (W.base.comp F) (Relay.atEnd q c₀ a g H)
      (Relay.atEnd q c₀ a (g*tau (c₀*c)) H)
      (Relay.mat m ν M (A 1) (A (-1))) (bound s a ω ε δ) := by
  apply Relay.sends _ h.fit hp h.many h.bad g hD hc
  · intro i
    simpa only [RingHom.comp_apply,Int.cast_one,one_mul,map_mul] using
      congrArg W.base (hz 1 i).1
  · intro i
    simpa only [RingHom.comp_apply,Int.cast_neg,Int.cast_one,neg_one_mul,map_mul] using
      congrArg W.base (hz (-1) i).1
  · intro i
    rw [(hz 1 i).2]
    exact hb
  · intro i
    rw [(hz (-1) i).2]
    exact hb

def shift (c₀ : ℕ) (A : Probes.Vars k → ℤ) (F : 𝓞 K →+* S) (z : Probes.Vars k → 𝓞 K) :=
  (c₀:S)*((D.c:S)*∑ i, (A i:S)*F (z i))

variable (A : Probes.Vars k → ℤ) (h : Drive s q E m ν M a ω ε δ) (hp : ∀ i, m i ≤ p)
  (F : 𝓞 K →+* Relay.Wp p s) (g : Relay.GG p s)

omit [NumberField K] in
include h hp in
theorem base_sends (u : Labels D.U)
    (hD : ∀ i r, ((D.baseChannel A s).R i).degreeOf r ≤ E (axis i r))
    (hd : ∀ i, IsUnit (F (baseDen D K u i))) :
    Sends (W.base.comp F) (Relay.atEnd q c₀ a g (D.baseChannel A s))
      (Relay.atEnd q c₀ a (g*tau (shift D c₀ A F (TR u))) (D.baseChannel A s))
      (base D K m ν M u) (bound s a ω ε δ) := by
  exact h.sends hp F g hD
    (Graph.Array.base_seam D A F (fun i => Ring.inverse (F (baseDen D K u i))) u
      (fun i => Ring.mul_inverse_cancel _ (hd i))) (base_motion D F u hd)
    (by simpa using h.width)

include h hp in
theorem aux_sends (w : D.Label K)
    (hD : ∀ i r, ((D.auxChannel w.1 A s).R i).degreeOf r ≤ E (axis i r))
    (hd : ∀ i, IsUnit (F (D.den w i))) (hb : b ≤ ε * ν) :
    Sends (W.base.comp F) (Relay.atEnd q c₀ a g (D.auxChannel w.1 A s))
      (Relay.atEnd q c₀ a (g*tau (shift D c₀ A F (D.point w))) (D.auxChannel w.1 A s))
      (aux D m ν M b w) (bound s a ω ε δ) := by
  exact h.sends hp F g hD
    (Graph.Array.aux_seam D A F (fun i => Ring.inverse (F (D.den w i))) w
      (fun i => Ring.mul_inverse_cancel _ (hd i))) (aux_motion D F w b hd) hb

end Singmaster.Growing.Journey
