import Growing07.CutOrders
import Growing07.CutAugment
import Growing07.Price.Act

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

def input (F : I → α → Matrix V B K) (a : I → α) (v : I → V) (b : I → B) :=
  ∏ i, F i (a i) (v i) (b i)

def output (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (d : I → A) (b : I → B) (o : O) (v : I → V) (r : R) := G d (b,o) (v,r)

namespace Board
variable (P : Board σ K I T D V B J A R O C)
variable (F : I → α → Matrix V B K) (f : D → α) (W : T → I → Matrix D D K)
local notation "Sheet" => Price.Sheet C (I → α) (I → D) (I → D) (I → A) J

def stacked (x : Sheet R) : K :=
  match P.route x.1 with
  | none => 0
  | some (t,h) =>
    Price.maskCarrier (fun i => f ∘ i) (fun i => P.dst ∘ i) (bundle W t) x.2.1 *
      P.packet t h x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

def ideal (L : Matrix O J K) (x : Sheet O) : K :=
  match P.route x.1 with
  | none => 0
  | some (t,h) =>
    Price.maskCarrier (fun i => f ∘ i) (fun i => P.dst ∘ i) (bundle W t) x.2.1 *
      (L *ᵥ fun i => jet (P.z t) h
        (P.v x.2.2.1 * (P.v x.2.2.2.1 * (P.v x.2.2.2.2.1 * P.v i)))) x.2.2.2.2.2

omit [Fintype J] in
theorem act_sheet :
    Price.act (input F) (output P.read) (P.stacked f W) =
      Price.restore (fun x => f ∘ x) (P.image (gate (fun i => F i ∘ f) W)) := by
  funext ⟨⟨c,⟨a,x,y,d⟩,j,k,l,o⟩,b,b'⟩
  simp only [Price.act,Price.changeProbe,stacked,Price.restore,image]
  cases he : P.route c with
  | none => simp
  | some th =>
    obtain ⟨t,h⟩ := th
    by_cases ha : a = f ∘ x
    · subst a
      by_cases hd : d = P.dst ∘ y
      · simp only [Price.maskCarrier,hd,and_self,ite_true,run,mulVec,dotProduct,Fintype.sum_prod_type,
          input,output,bundle,wired,block,gate,of_apply,Function.comp_apply,Finset.prod_mul_distrib]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro r _
        ring
      · simp [Price.maskCarrier,hd]
    · simp [Price.maskCarrier,ha]

variable [DecidableEq B] (π : Matrix B V K)
  (hπ : ∀ i a, π * F i a = 1)

include hπ in
omit [Fintype J] [Fintype R] [DecidableEq I] in
theorem projection_block (t : T) (x y : I → D) (b b' : I → B) :
    (∏ i, (π *ᵥ block (gate (fun i => F i ∘ f) W) t y (fun i => (x i,b i)) i) (b' i)) =
      bundle W t y x * wire (I → B) K (b,b') := by
  have he (i : I) :
      (π *ᵥ block (gate (fun i => F i ∘ f) W) t y (fun i => (x i,b i)) i) (b' i) =
        W t i (y i) (x i) * (if b' i = b i then 1 else 0) := by
    have hh : block (gate (fun i => F i ∘ f) W) t y (fun i => (x i,b i)) i =
        W t i (y i) (x i) • (F i (f (x i))).col (b i) := rfl
    rw [hh,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    change W t i (y i) (x i) * (π * F i (f (x i))) (b' i) (b i) = _
    rw [hπ,Matrix.one_apply]
  simp only [he,bundle,of_apply,Finset.prod_mul_distrib,wire]
  by_cases hb : b=b'
  · subst b'; simp
  · rw [ite_eq_right hb]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm hb)
    exact congrArg (fun v : K => (∏ i, W t i (y i) (x i))*v)
      (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))

include hπ in
theorem act_augmented (L : Matrix O J K) :
    Price.act (input F) (output P.read) (P.stacked f W) -
      tmul (P.ideal f W L) (wire (I → B) K) =
      Price.restore (fun x => f ∘ x) ((P.augment π L).image (gate (fun i => F i ∘ f) W)) := by
  rw [P.act_sheet]
  funext ⟨⟨c,⟨a,x,y,d⟩,j,k,l,o⟩,b,b'⟩
  have h₁ : (P.augment π L).route c = P.route c := rfl
  have h₂ : (P.augment π L).dst = P.dst := rfl
  simp only [Pi.sub_apply,Price.restore,image,tmul_apply,ideal,h₁,h₂]
  cases he : P.route c with
  | none => simp
  | some th =>
    obtain ⟨t,h⟩ := th
    by_cases ha : a = f ∘ x
    · by_cases hd : d = P.dst ∘ y
      · simp only [Price.maskCarrier,ha,hd,and_self,ite_true,augment_run,Pi.sub_apply,
          wired,projection_block F f W π hπ]
        ring
      · simp [Price.maskCarrier,hd]
    · simp [Price.maskCarrier,ha]

omit [DecidableEq B] [Fintype V] [Fintype R] [DecidableEq I] in
theorem ideal_zero :
    P.ideal f W 0 = 0 := by
  funext x
  simp only [ideal,Pi.zero_apply]
  split
  · rfl
  · simp

end Board
end Singmaster.Growing.Cuts
