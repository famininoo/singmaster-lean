import Growing07.Transport.Relay
import Growing07.Roots.Corrected
import Growing07.GraphMagnitude

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Singmaster.Growing.Graph Singmaster.Growing.Transport
open Singmaster.Growing.Roots (Plan)
open Singmaster.Growing.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}

def pick {α : Type} (x y : Fin 2 → α) (t : Fin 4) : α :=
  ![x (axisInv t).1, y (axisInv t).1] (axisInv t).2

@[simp] theorem pick_first {α : Type} (x y : Fin 2 → α) (i : Fin 2) :
    pick x y (axis i 0) = x i := by simp [pick]

@[simp] theorem pick_second {α : Type} (x y : Fin 2 → α) (i : Fin 2) :
    pick x y (axis i 1) = y i := by simp [pick]

theorem at_all {P : Fin 4 → Prop}
    (h₀ : ∀ i, P (axis i 0)) (h₁ : ∀ i, P (axis i 1)) : ∀ t, P t := by
  intro t
  rw [← axis_axisInv t]
  have h : (axisInv t).2 = 0 ∨ (axisInv t).2 = 1 := by omega
  rcases h with ht|ht
  · rw [ht]; exact h₀ _
  · rw [ht]; exact h₁ _

def trueX (D : Plan ι k) (u : Labels D.U) (i : Fin 2) : ℤ :=
  Roots.node (D.a i) (u i).val

def baseOp (K : Type) [Field K] (u : Labels D.U) (e : ℤ) : Fin 4 → Axis.Op (𝓞 K) :=
  pick (fun i => Axis.Op.plain ((e:𝓞 K) * trueX D u i) 1)
    (fun i => Axis.Op.plain (e:𝓞 K) (D.trueDen u i))

def auxOp (w : D.Label K) (b : ℕ) (e : ℤ) : Fin 4 → Axis.Op (𝓞 K) :=
  pick (fun i => ⟨(e:𝓞 K)*D.xi w i,1,b,D.coeffX w i b e⟩)
    (fun i => ⟨(e:𝓞 K),D.den w i,b,D.coeffW w i b e⟩)

def base (K : Type) [Field K] (m : Fin 4 → ℕ) (ν M : ℕ) (u : Labels D.U) :=
  Relay.mat m ν M (baseOp D K u 1) (baseOp D K u (-1))

def aux (m : Fin 4 → ℕ) (ν M b : ℕ) (w : D.Label K) :=
  Relay.mat m ν M (auxOp D w b 1) (auxOp D w b (-1))

variable (j : ι) (hs : D.Splits K) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
  (u : Labels D.U) (f : 𝓞 K →+* S) (hf : (v.asIdeal^v.e)^b ≤ RingHom.ker f)
local notation "w₀" => D.matchAt j hs v hv u

include hf in
theorem model_axis (e : ℤ) :
    ∀ t : Fin 4, Models f ((auxOp D w₀ b e t).mat (m t) ν)
      ((baseOp D K u e t).mat (m t) ν) := by
  apply at_all
  · intro i
    rw [auxOp,baseOp,pick_first,pick_first]
    apply Axis.Op.simulate f (u:=(e:S)*f (D.xi w₀ i)) (v:=(e:S)*f (trueX D u i))
    · simp
    · simp
    · simp
    · simp
    · exact D.nil_shift_X j i hs v hv u b f hf e
    · exact fun l _ => D.weight_X j i hs v hv u b f hf e l
  · intro i
    have h₁ := D.units_true j i hs v hv u b f hf
    have h₂ := D.units_aux j i hs v hv u b f hf
    rw [auxOp,baseOp,pick_second,pick_second]
    apply Axis.Op.simulate f (u:=(e:S)*Ring.inverse (f (D.den w₀ i)))
      (v:=(e:S)*Ring.inverse (f (D.trueDen u i)))
    · rw [map_intCast,mul_left_comm,Ring.mul_inverse_cancel _ h₂,mul_one]
    · rw [map_intCast,mul_left_comm,Ring.mul_inverse_cancel _ h₁,mul_one]
    · exact h₁
    · exact h₂
    · exact D.nil_shift_W j i hs v hv u b f hf e
    · exact fun l _ => D.weight_W j i hs v hv u b f hf e l

include hf in
theorem model : Models f (aux D m ν M b w₀) (base D K m ν M u) :=
  Relay.models f (model_axis D j hs v hv u f hf 1) (model_axis D j hs v hv u f hf (-1))

end Singmaster.Growing.Journey
