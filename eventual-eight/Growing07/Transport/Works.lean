import Growing07.Transport.Axis
import Growing07.Transport.Perm
import Growing07.Transport.Scales

/-!
# Integer-mask transports uniform over all large primes and left translations

The ring of matrix entries R remains fixed before p is selected. This is
a number-field version of the invariant used by ABC.Transport.Good.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt Filter

structure Profile (σ : Type) [Fintype σ] (s : ℕ) where
  q : ℕ
  a : ℝ
  enough : W₀ σ s ≤ q
  pos : 0 < a
  small : a ≤ 1/4

variable {R D E σ : Type} [CommRing R] [Fintype σ] {s p : ℕ} [NeZero s]
  [Fact p.Prime] {P : Profile σ s} [Fintype D] [Fintype E]

abbrev Wig (σ : Type) (s p : ℕ) [NeZero s] [Fact p.Prime] :=
  G σ s (W p s (ZMod p))

def castMask (p : ℕ) [Fact p.Prime] : G σ s ℤ →* Wig σ s p :=
  Graph.map (Int.castRingHom _)

/-- Move the entire list before forming packets, not just their centres. -/
def Profile.view (P : Profile σ s) (g : Wig σ s p) (x : D → G σ s ℤ) (j : D) :=
  sectionAt P.q P.a (g * castMask p (x j))

structure Works (P : Profile σ s) (x y : D → G σ s ℤ)
    (A : Matrix D D R) (h r : ℝ) : Prop extends Design A h where
  sends : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p) (g : Wig σ s p),
    Sends f (P.view g x) (P.view g y) A r

namespace Works
variable {h k r t : ℝ} {x y z : D → G σ s ℤ} {A C : Matrix D D R}

theorem mono (w : Works P x y A h r) (hc : h ≤ k) (hl : r ≤ t) :
    Works P x y A k t := by
  refine ⟨w.toDesign.mono hc, ?_⟩
  filter_upwards [w.sends] with p hp
  intro _ f g
  exact (hp f g).mono hl

theorem trans [IsDomain R] (w : Works P x y A h r) (v : Works P y z C k t) :
    Works P x z (C*A) (h+k) (r+t) := by
  refine ⟨w.toDesign.trans v.toDesign, ?_⟩
  filter_upwards [w.sends,v.sends] with p hw hv
  intro _ f g
  exact (hw f g).trans (hv f g)

theorem reindex [IsDomain R] (w : Works P x y A h r) (e e' : E ≃ D) :
    Works P (x ∘ e) (y ∘ e') (A.submatrix e' e) h r := by
  refine ⟨w.toDesign.reindex e e', ?_⟩
  filter_upwards [w.sends] with p hw
  intro _ f g
  exact (hw f g).reindex e e'

theorem left (w : Works P x y A h r) (a : G σ s ℤ) :
    Works P (fun i => a * x i) (fun i => a * y i) A h r := by
  refine ⟨w.toDesign, ?_⟩
  filter_upwards [w.sends] with p hw
  intro _ f g
  have e (x : D → G σ s ℤ) :
      P.view g (fun i => a*x i) = P.view (g * castMask p a) x := by
    funext i
    simp only [Profile.view,map_mul,mul_assoc]
  rw [e x,e y]
  exact hw f _

theorem block [IsDomain R] [DecidableEq E] {M : E → Matrix D D R}
    {x y : D × E → G σ s ℤ}
    (w : ∀ e, Works P (fun j => x (j,e)) (fun j => y (j,e)) (M e) h r) :
    Works P x y (Matrix.blockDiagonal M) h r := by
  refine ⟨Design.block fun e => (w e).toDesign, ?_⟩
  filter_upwards [eventually_all.mpr fun e => (w e).sends] with p hp
  intro _ f g
  exact Sends.block (x:=P.view g x) (y:=P.view g y) (Q:=M) (fun e => hp e f g)

theorem first [IsDomain R] [DecidableEq E] {M : E → Matrix D D R}
    {x y : E × D → G σ s ℤ}
    (w : ∀ e, Works P (fun j => x (e,j)) (fun j => y (e,j)) (M e) h r) :
    Works P x y (firstBlock M) h r := by
  refine ⟨Design.first fun e => (w e).toDesign, ?_⟩
  filter_upwards [eventually_all.mpr fun e => (w e).sends] with p hp
  intro _ f g
  exact Sends.first (x:=P.view g x) (y:=P.view g y) (A:=M) (fun e => hp e f g)

/-- Bad blocks can be paid by their fraction, independently of their internal loss. -/
theorem except [Nontrivial R] [DecidableEq D] (P : Profile σ s) (bad : D → Prop)
    (he : ∀ j, ¬ bad j → x j = y j)
    (hb : (Nat.card {j // bad j}:ℝ) ≤ r * Fintype.card D) :
    Works P x y (1 : Matrix D D R) 0 r := by
  refine ⟨Design.one,Eventually.of_forall fun p _ f g => ?_⟩
  apply Sends.except f bad _ hb
  intro j hj
  simp only [Profile.view,he j hj]

theorem one [Nontrivial R] [DecidableEq D] (P : Profile σ s) (x : D → G σ s ℤ) :
    Works P x x (1 : Matrix D D R) 0 0 :=
  except P (fun _ => False) (fun _ _ => rfl) (by simp)

theorem perm [IsDomain R] [DecidableEq D] (P : Profile σ s) (e : Equiv.Perm D)
    (h : (Nat.card {j // x j ≠ y (e j)}:ℝ) ≤ r * Fintype.card D) :
    Works P x y (shuffle R e) 0 r := by
  refine ⟨shuffle_design e,Eventually.of_forall fun p _ f g => ?_⟩
  apply shuffle_sends f e _ _ h
  intro j hj
  simp only [Profile.view,not_not.mp hj]

end Works
end Singmaster.Growing.Transport
