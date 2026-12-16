import Growing07.CutJet
import Growing07.Transport.Leak

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]

structure Board (σ K I T D V B J A R O C : Type) [Field K] where
  route : C → Option (T × Ord σ)
  z : T → σ → K
  v : J → Poly σ K
  last : R → Poly σ K
  dst : D → A
  read : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K

abbrev Gates (K I T D V B : Type) := T → I → Matrix (D × V) (D × B) K
abbrev Face (I D B J A O C : Type) :=
  C × ((I → B) × (I → D) × (I → D) × (I → A)) × (J × J × J × ((I → B) × O))

abbrev Left (I D B J : Type) := (I → D × B) × J × J
abbrev Right (I D B J A O C : Type) := C × (I → D) × (I → A) × J × (I → B) × O

def block (N : Gates K I T D V B) (t : T) (y : I → D) (w : I → D × B) : I → V → K :=
  fun i v => N t i (y i,v) (w i)

def gate (L : I → D → Matrix V B K) (W : T → I → Matrix D D K) : Gates K I T D V B :=
  fun t i => .of fun u x => W t i u.1 x.1 * L i x.1 u.2 x.2

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def front (j : J × J) := P.v j.1 * P.v j.2
def back (j : J × R) := P.v j.1 * P.last j.2

def packet (t : T) (h : Ord σ) (j k l : J) (r : R) : K :=
  jet (P.z t) h (P.v j * (P.v k * (P.v l * P.last r)))

theorem front_back (t : T) (h : Ord σ) (j k l : J) (r : R) :
    P.packet t h j k l r = ∑ ab ∈ Finset.antidiagonal h,
      jet (P.z t) ab.1 (P.front (j,k)) * jet (P.z t) ab.2 (P.back (l,r)) := by
  rw [← jet_mul]
  simp only [packet,front,back,mul_assoc]

variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]

def run (t : T) (h : Ord σ) (d : I → A) (u : I → V → K) (j k l : J) :
    (I → B) × O → K := P.read d *ᵥ wired u (P.packet t h j k l)

def image (N : Gates K I T D V B) (x : Face I D B J A O C) : K :=
  match P.route x.1 with
  | none => 0
  | some (t,h) => if x.2.1.2.2.2 = P.dst ∘ x.2.1.2.2.1 then
      P.run t h x.2.1.2.2.2
        (block N t x.2.1.2.2.1 (fun i => (x.2.1.2.1 i,x.2.1.1 i)))
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    else 0

def plane (N : Gates K I T D V B) : Matrix (Right I D B J A O C) (Left I D B J) K :=
  .of fun r x =>
    match P.route r.1 with
    | none => 0
    | some (t,h) => if r.2.2.1 = P.dst ∘ r.2.1 then
      P.run t h r.2.2.1 (block N t r.2.1 x.1) x.2.1 x.2.2 r.2.2.2.1 r.2.2.2.2
    else 0

theorem image_plane (N : Gates K I T D V B) (x : Face I D B J A O C) :
    P.image N x = P.plane N (x.1,x.2.1.2.2.1,x.2.1.2.2.2,x.2.2.2.2)
      ((fun i => (x.2.1.2.1 i,x.2.1.1 i)),x.2.2.1,x.2.2.2.1) := rfl

theorem run_zero {t : T} {h : Ord σ} {d : I → A} {u : I → V → K}
    (hz : ∀ a ≤ h, P.read d *ᵥ wired u (fun r => jet (P.z t) a (P.last r)) = 0)
    (j k l : J) : P.run t h d u j k l = 0 := by
  let Q := P.v j * P.v k * P.v l
  have he : wired u (P.packet t h j k l) =
      ∑ ab ∈ Finset.antidiagonal h,
        jet (P.z t) ab.1 Q • wired u (fun r => jet (P.z t) ab.2 (P.last r)) := by
    funext x
    have ht : P.packet t h j k l x.2 = jet (P.z t) h (Q * P.last x.2) := by
      simp only [packet,Q,mul_assoc]
    simp only [wired,ht,jet_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [run,he,Matrix.mulVec_sum]
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Matrix.mulVec_smul,hz _ (antidiag_le hab).2,smul_zero]

theorem run_sum {β : Type} [Fintype β] (t : T) (h : Ord σ) (d : I → A)
    (u : I → β → V → K) (j k l : J) :
    P.run t h d (fun i v => ∑ b, u i b v) j k l =
      ∑ f : I → β, P.run t h d (fun i => u i (f i)) j k l := by
  have he : wired (fun i v => ∑ b, u i b v) (P.packet t h j k l) =
      ∑ f : I → β, wired (fun i => u i (f i)) (P.packet t h j k l) := by
    funext x
    simp only [wired,Finset.sum_apply,Fintype.prod_sum,Finset.sum_mul]
  simp only [run,he,Matrix.mulVec_sum]

theorem plane_sum {β : Type} [Fintype β] {N : Gates K I T D V B}
    {L : β → Gates K I T D V B}
    (h : ∀ t i, N t i = ∑ b, L b t i) :
    P.plane N = ∑ f : I → β, P.plane (fun t i => L (f i) t i) := by
  ext r x
  rw [Matrix.sum_apply]
  simp only [plane,Matrix.of_apply]
  cases P.route r.1 with
  | none => simp
  | some th =>
    obtain ⟨t,h'⟩ := th
    by_cases hr : r.2.2.1 = P.dst ∘ r.2.1
    · have hb : block N t r.2.1 x.1 = fun i v => ∑ b, L b t i (r.2.1 i,v) (x.1 i) := by
        funext i v
        simp only [block,h,Matrix.sum_apply]
      simp only [ite_eq_left hr,hb]
      exact congrFun (P.run_sum t h' r.2.2.1
        (fun i b v => L b t i (r.2.1 i,v) (x.1 i)) x.2.1 x.2.2 r.2.2.2.1) r.2.2.2.2 |>.trans
          (Finset.sum_apply ..)
    · simp [hr]

end Board
end Singmaster.Growing.Cuts
