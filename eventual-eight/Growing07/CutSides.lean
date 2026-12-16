import Growing07.CutBasis

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]

abbrev East (I A B J O : Type) := (I → A) × J × (I → B) × O
abbrev West (I D B J C : Type) := C × (I → D) × (I → D × B) × J × J
abbrev South (I A B J O : Type) := (I → B) × East I A B J O
abbrev North (I D J C : Type) := C × (I → D) × (I → D) × J × J

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def side (N : Gates K I T D V B) : Matrix (West I D B J C) (East I A B J O) K :=
  .of fun r x =>
    match P.route r.1 with
    | none => 0
    | some (t,h) => if x.1 = P.dst ∘ r.2.1 then
      P.run t h x.1 (block N t r.2.1 r.2.2.1) r.2.2.2.1 r.2.2.2.2 x.2.1 x.2.2
    else 0

def floor (N : Gates K I T D V B) : Matrix (North I D J C) (South I A B J O) K :=
  .of fun r x =>
    match P.route r.1 with
    | none => 0
    | some (t,h) => if x.2.1 = P.dst ∘ r.2.1 then
      P.run t h x.2.1 (block N t r.2.1 (fun i => (r.2.2.1 i,x.1 i)))
        r.2.2.2.1 r.2.2.2.2 x.2.2.1 x.2.2.2
    else 0

def beams (S : Finset (Ord σ)) :
    Matrix ((I → A) × (I → V) × ↥S) (East I A B J O) K :=
  .of fun r x => if x.1 = r.1 then P.atom r.2.2.val x.1 r.2.1 x.2.1 x.2.2 else 0

theorem side_mem (N : Gates K I T D V B)
    {S : Finset (Ord σ)} (hs : ∀ j, (P.back j).support ⊆ S) (r : West I D B J C) :
    (P.side N).row r ∈ rows (P.beams S) := by
  change (fun x => P.side N r x) ∈ _
  simp only [side,of_apply]
  cases P.route r.1 with
  | none => exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t,h⟩ := th
    let v := block N t r.2.1 r.2.2.1
    have he (x : East I A B J O) :
        (if x.1 = P.dst ∘ r.2.1 then
          P.run t h x.1 v r.2.2.2.1 r.2.2.2.2 x.2.1 x.2.2 else 0) =
        ∑ a : ↥S, ∑ u : I → V, (P.coeff t h r.2.2.2.1 r.2.2.2.2 a.val * ∏ i, v i (u i)) *
          P.beams S (P.dst ∘ r.2.1,u,a) x := by
      by_cases he : x.1 = P.dst ∘ r.2.1
      · rw [ite_eq_left he,P.run_basis hs,← Finset.sum_attach]
        simp only [beams,of_apply,he,ite_true,basis_atom,Finset.mul_sum,
          Finset.univ_eq_attach,mul_assoc]
      · simp [he,beams]
    change (fun x : East I A B J O => if x.1 = P.dst ∘ r.2.1 then
      P.run t h x.1 v r.2.2.2.1 r.2.2.2.2 x.2.1 x.2.2 else 0) ∈ _
    simp_rw [he]
    apply rows_sum
    intro a _
    apply rows_sum
    intro u _
    exact rows_mul _ _ (row_mem (P.beams S) (P.dst ∘ r.2.1,u,a))

def supports {α : Type} (L : I → α → Matrix V B K) (S : Finset (Ord σ)) :
    Matrix ((I → A) × (I → α) × ↥S) (South I A B J O) K :=
  .of fun r x => if x.2.1 = r.1 then P.basis r.2.2.val x.2.1
    (fun i => (L i (r.2.1 i)).col (x.1 i)) x.2.2.1 x.2.2.2 else 0

theorem floor_mem {α : Type} (L : I → α → Matrix V B K) (f : D → α)
    (W : T → I → Matrix D D K) {S : Finset (Ord σ)} (hs : ∀ j, (P.back j).support ⊆ S)
    (r : North I D J C) :
    (P.floor (gate (fun i d => L i (f d)) W)).row r ∈ rows (P.supports L S) := by
  change (fun x => P.floor _ r x) ∈ _
  simp only [floor,of_apply]
  cases P.route r.1 with
  | none => exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t,h⟩ := th
    let w : I → K := fun i => W t i (r.2.1 i) (r.2.2.1 i)
    let v : (I → B) → I → V → K :=
      fun b i => (L i (f (r.2.2.1 i))).col (b i)
    have he (x : South I A B J O) :
        (if x.2.1 = P.dst ∘ r.2.1 then
          P.run t h x.2.1 (fun i z => w i * v x.1 i z) r.2.2.2.1 r.2.2.2.2 x.2.2.1 x.2.2.2 else 0) =
        ∑ a : ↥S, (P.coeff t h r.2.2.2.1 r.2.2.2.2 a.val * ∏ i, w i) *
          P.supports L S (P.dst ∘ r.2.1,f ∘ r.2.2.1,a) x := by
      by_cases he : x.2.1 = P.dst ∘ r.2.1
      · rw [ite_eq_left he,P.run_basis hs,← Finset.sum_attach]
        simp only [supports,of_apply,he,ite_true,basis_smul,v,Function.comp_apply,
          Finset.univ_eq_attach,mul_assoc]
      · simp [he,supports]
    change (fun x : South I A B J O => if x.2.1 = P.dst ∘ r.2.1 then
      P.run t h x.2.1 (fun i z => w i * v x.1 i z) r.2.2.2.1 r.2.2.2.2 x.2.2.1 x.2.2.2 else 0) ∈ _
    simp_rw [he]
    apply rows_sum
    intro a _
    exact rows_mul _ _ (row_mem (P.supports L S) (P.dst ∘ r.2.1,f ∘ r.2.2.1,a))

variable [Fintype A] [Fintype B] [Fintype J] [Fintype O] [Finite C] [Finite D]

theorem side_rank (N : Gates K I T D V B) {S : Finset (Ord σ)}
    (hs : ∀ j, (P.back j).support ⊆ S) :
    (P.side N).rank ≤ Fintype.card A ^ Fintype.card I *
      (Fintype.card V ^ Fintype.card I * S.card) := by
  refine (rank_of_rows (P.side_mem N hs)).trans ((rank_le_card_height _).trans_eq ?_)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe]

theorem floor_rank {α : Type} [Fintype α] (L : I → α → Matrix V B K) (f : D → α)
    (W : T → I → Matrix D D K) {S : Finset (Ord σ)}
    (hs : ∀ j, (P.back j).support ⊆ S) :
    (P.floor (gate (fun i d => L i (f d)) W)).rank ≤
      Fintype.card A ^ Fintype.card I * (Fintype.card α ^ Fintype.card I * S.card) := by
  refine (rank_of_rows (P.floor_mem L f W hs)).trans ((rank_le_card_height _).trans_eq ?_)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe]

end Board
end Singmaster.Growing.Cuts
