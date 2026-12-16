import Growing07.CutTri

/-! Extend the ordinary test by a second column group. Its decoder
subtracts the projected ideal tensor exactly, including whatever
the exceptional channels happened to contribute to the projection. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

open Graph (wired_mul)
variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

def extend (M : Matrix ((I → B) × O) ((I → V) × R) K)
    (N : Matrix ((I → B) × O) ((I → V) × J) K) :
    Matrix ((I → B) × O) ((I → V) × (R ⊕ J)) K :=
  .of fun o x => Sum.elim (fun r => M o (x.1,r)) (fun j => -N o (x.1,j)) x.2

theorem extend_apply (M : Matrix ((I → B) × O) ((I → V) × R) K)
    (N : Matrix ((I → B) × O) ((I → V) × J) K)
    (u : I → V → K) (x : R ⊕ J → K) :
    extend M N *ᵥ wired u x =
      M *ᵥ wired u (x ∘ Sum.inl) - N *ᵥ wired u (x ∘ Sum.inr) := by
  funext o
  simp only [extend,mulVec,dotProduct,of_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr,wired,Function.comp_apply,Pi.sub_apply,neg_mul,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,sub_eq_add_neg]

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def augment (π : Matrix B V K) (L : Matrix O J K) : Board σ K I T D V B J A (R ⊕ J) O C :=
  ⟨P.route,P.z,P.v,Sum.elim P.last P.v,P.dst,
    fun d => extend (P.read d) (piKronecker (fun _ : I => π) ⊗ₖ L)⟩

theorem augment_apply (π : Matrix B V K) (L : Matrix O J K)
    (u : I → V → K) (d : I → A) (x : R ⊕ J → K) :
    (P.augment π L).read d *ᵥ wired u x =
      P.read d *ᵥ wired u (x ∘ Sum.inl) -
        wired (fun i => π *ᵥ u i) (L *ᵥ (x ∘ Sum.inr)) := by
  simp only [augment,extend_apply,wired_mul]

theorem augment_run (π : Matrix B V K) (L : Matrix O J K) (t : T) (h : Ord σ)
    (d : I → A) (u : I → V → K) (j k l : J) :
    (P.augment π L).run t h d u j k l =
      P.run t h d u j k l - wired (fun i => π *ᵥ u i)
        (L *ᵥ fun m => jet (P.z t) h (P.v j * (P.v k * (P.v l * P.v m)))) := by
  rw [run,augment_apply]
  rfl

variable [Fintype B]

def Reads (β : ℝ) (G : T → I → D → Matrix V B K) (π : Matrix B V K) (L : Matrix O J K) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∀ (y : I → D) (a : Ord σ), a ≤ h →
    ∀ S : Finset I, (S.card:ℝ) ≤ β*Fintype.card I →
      ∀ u : I → V → K, (∀ i ∉ S, u i ∈ (G t i (y i)).mulVecLin.range) →
        P.read (P.dst ∘ y) *ᵥ wired u (fun r => jet (P.z t) a (P.last r)) =
          wired (fun i => π *ᵥ u i) (L *ᵥ fun j => jet (P.z t) a (P.v j))

theorem Reads.kills {P : Board σ K I T D V B J A R O C} {β : ℝ} {G : T → I → D → Matrix V B K}
    {π : Matrix B V K} {L : Matrix O J K} (h : P.Reads β G π L) (W : T → I → Matrix D D K) :
    (P.augment π L).Kills β (target G W) := by
  intro c t m he y w S hs u hu a ha
  rw [P.augment_apply,sub_eq_zero]
  apply h c t m he y a ha S hs u
  intro i hi
  rw [hu i hi]
  change W t i (y i) (w i).1 • (G t i (y i)).col (w i).2 ∈ _
  refine Submodule.smul_mem _ _ ?_
  refine ⟨Pi.single (w i).2 1,?_⟩
  change G t i (y i) *ᵥ _ = _
  rw [Matrix.mulVec_single_one]

end Board
end Singmaster.Growing.Cuts
