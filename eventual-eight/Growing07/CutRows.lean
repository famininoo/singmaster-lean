import Growing07.CutAction
import Growing07.CutBox
import Growing07.Price.JetStack

/-! Realize the two tagged test arrays and their respective errors.
The same encoder/decoder is used for the two arrays. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

open OAI.NumberTheory.Transcendence.Tensor
variable {σ K I T D V B J A R O C : Type} [Field K]
variable {α H U : Type}
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

variable (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
  (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
  (z : T → σ → K) (ord : H → Ord σ)

def rightBoard (U : Type) :
    Board σ K I T D V B J A R O (Price.Tag U (T × H)) :=
  ⟨fun c => match c with
     | some (.inr ah) => some (ah.1,ord ah.2)
     | _ => none,
    z,v,p,g,G⟩

def leftBoard (U : Type) :
    Board σ K I T D V B J A R O (Price.Tag (T × H) U) :=
  ⟨fun c => match c with
     | some (.inl ah) => some (ah.1,ord ah.2)
     | _ => none,
    z,v,p,g,G⟩

variable (f : D → α) (W : T → I → Matrix D D K)

def ordinary := Price.maskJet z ord (place f) (place g) (bundle W) (Price.corners v v v p)

def rectJets (a : T) (t : H) (j : J) := jet (z a) (ord t) (v j)

omit [Fintype R] [Fintype J] [Fintype V] [DecidableEq I] in
theorem right_stacked (U : Type) :
    (rightBoard g v p G z ord U).stacked f W =
      Price.stack 0 (ordinary g v p z ord f W) := by
  funext ⟨tag,x⟩
  rcases tag with _|(_|_) <;> rfl

omit [Fintype R] [Fintype J] [Fintype V] [DecidableEq I] in
theorem left_stacked (U : Type) :
    (leftBoard g v p G z ord U).stacked f W =
      Price.stack (ordinary g v p z ord f W) 0 := by
  funext ⟨tag,x⟩
  rcases tag with _|(_|_) <;> rfl

variable [Fintype H]
  (G' : (I → A) → Matrix ((I → B) × (T × H)) ((I → V) × R) K)

omit [Fintype R] [Fintype V] [DecidableEq I] in
theorem right_ideal (U : Type) (h : Lower ord) {L : Matrix (T × H) J K}
    (hl : Lower.Dual z ord v L) :
    (rightBoard g v p G' z ord U).ideal f W L =
      Price.idealZero U (place f) (place g) (bundle W) ord (rectJets v z ord) := by
  funext ⟨tag,x,j,k,l,o⟩
  rcases tag with _|(_|⟨a,t⟩)
  · rfl
  · rfl
  · simp only [Board.ideal,rightBoard,h.triple hl,Price.idealZero,Price.stack,rectJets]
    rfl

variable [DecidableEq B] (F : I → α → Matrix V B K)
  (π : Matrix B V K) (hπ : ∀ i a, π * F i a = 1)

include hπ in
theorem right_error (U : Type) (h : Lower ord) {L : Matrix (T × H) J K}
    (hl : Lower.Dual z ord v L) :
    Price.act (input F) (output G')
        (Price.stack (A:=U) 0 (ordinary g v p z ord f W)) -
      tmul (Price.idealZero U (place f) (place g) (bundle W) ord (rectJets v z ord))
        (wire (I → B) K) =
      Price.restore (place f) (((rightBoard g v p G' z ord U).augment π L).image
        (gate (fun i => F i ∘ f) W)) := by
  have he := (rightBoard g v p G' z ord U).act_augmented F f W π hπ L
  rw [right_stacked,right_ideal _ _ _ _ _ _ _ _ _ h hl] at he
  exact he

include hπ in
omit [Fintype H] in
theorem left_error (U : Type) :
    Price.act (input F) (output G) (Price.stack (B:=U) (ordinary g v p z ord f W) 0) =
      Price.restore (place f) (((leftBoard g v p G z ord U).augment π 0).image
        (gate (fun i => F i ∘ f) W)) := by
  have he := (leftBoard g v p G z ord U).act_augmented F f W π hπ 0
  rw [left_stacked,Board.ideal_zero] at he
  have hz : tmul (0 : Price.Sheet (Price.Tag (T × H) U)
      (I → α) (I → D) (I → D) (I → A) J O → K) (wire (I → B) K) = 0 := by
    funext x
    simp
  rw [hz,sub_zero] at he
  exact he

end Singmaster.Growing.Cuts
