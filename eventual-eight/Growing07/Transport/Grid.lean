import Growing07.Transport.Design

/-!
# Lifting an axis matrix and composing a list of axis updates

The split uses the first factor for the active node/order pair and
the remaining coordinates as block labels. The concrete choice of
enumeration is shared by true and auxiliary labels.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open Matrix
open OAI.NumberTheory.ABC.Transport

abbrev Grid {σ : Type} (m : σ → ℕ) (ν : ℕ) := (i : σ) → Hermite.Slot (m i) ν
abbrev Nodes {σ : Type} (m : σ → ℕ) := (i : σ) → Fin (m i)

namespace Grid
variable {σ : Type} [DecidableEq σ] [Fintype σ] {m : σ → ℕ} {ν : ℕ}
variable {R S K V B : Type} [CommRing R] [CommRing S] [Field K] [Fintype V] [Fintype B]

def node (j : Grid m ν) : Nodes m := fun i => (j i).1

abbrev Other (m : σ → ℕ) (ν : ℕ) (i : σ) :=
  (j : {j : σ // j ≠ i}) → Hermite.Slot (m j.val) ν

def cut (m : σ → ℕ) (ν : ℕ) (i : σ) :
    Grid m ν ≃ Hermite.Slot (m i) ν × Other m ν i :=
  Equiv.piSplitAt i (fun j => Hermite.Slot (m j) ν)

def liftAxis (m : σ → ℕ) (ν : ℕ) (i : σ)
    (A : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R) :
    Matrix (Grid m ν) (Grid m ν) R :=
  (blockDiagonal (fun _ : Other m ν i => A)).submatrix (cut m ν i) (cut m ν i)

theorem lift_design [IsDomain R] (i : σ)
    {A : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R} {t : ℝ}
    (h : Design A t) : Design (liftAxis m ν i A) t :=
  (Design.block (fun _ : Other m ν i => h)).reindex (cut m ν i) (cut m ν i)

theorem lift_models {f : R →+* S} (i : σ)
    {A C : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R}
    (h : Models f A C) : Models f (liftAxis m ν i A) (liftAxis m ν i C) :=
  (h.copies (E:=Other m ν i)).reindex (cut m ν i) (cut m ν i)

theorem lift_sends {f : R →+* K} (i : σ)
    {A : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R} {t : ℝ}
    {x y : Grid m ν → Matrix V B K}
    (h : ∀ o : Other m ν i, Sends f
      (fun j => x ((cut m ν i).symm (j,o))) (fun j => y ((cut m ν i).symm (j,o))) A t) :
    Sends f x y (liftAxis m ν i A) t := by
  have h' := Sends.block (x:=x ∘ (cut m ν i).symm) (y:=y ∘ (cut m ν i).symm)
    (Q:=fun _ => A) h
  simpa only [Function.comp_assoc,Equiv.symm_comp_self, Function.comp_id, liftAxis]
    using h'.reindex (cut m ν i) (cut m ν i)

abbrev Matrices (m : σ → ℕ) (ν : ℕ) (R : Type) :=
  (i : σ) → Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R

def stack (A : Matrices m ν R) : List σ → Matrix (Grid m ν) (Grid m ν) R
  | [] => 1
  | i :: l => liftAxis m ν i (A i) * stack A l

def full (A : Matrices m ν R) := stack A Finset.univ.toList

theorem stack_design [IsDomain R] {A : Matrices m ν R} {t : σ → ℝ}
    (h : ∀ i, Design (A i) (t i)) (l : List σ) :
    Design (stack A l) (l.map t).sum := by
  induction l with
  | nil => simpa [stack] using (Design.one (R:=R) (D:=Grid m ν))
  | cons i l ih =>
    rw [stack,List.map_cons,List.sum_cons,add_comm]
    exact ih.trans (lift_design i (h i))

theorem full_design [IsDomain R] {A : Matrices m ν R} {t : σ → ℝ}
    (h : ∀ i, Design (A i) (t i)) :
    Design (full A) (∑ i, t i) := by
  simpa only [← List.sum_toFinset t (Finset.nodup_toList _),
    Finset.toList_toFinset,full] using stack_design h Finset.univ.toList

theorem stack_models {f : R →+* S} {A C : Matrices m ν R}
    (h : ∀ i, Models f (A i) (C i)) (l : List σ) :
    Models f (stack A l) (stack C l) := by
  induction l with
  | nil => exact Models.exact' rfl
  | cons i l ih => exact ih.trans (lift_models i (h i))

theorem full_models {f : R →+* S} {A C : Matrices m ν R}
    (h : ∀ i, Models f (A i) (C i)) : Models f (full A) (full C) :=
  stack_models h _

variable {U : Type}
def pos (x y : σ → U) (l : List σ) (i : σ) := if i ∈ l then y i else x i

omit [Fintype σ] in
theorem pos_cons (x y : σ → U) (i : σ) (l : List σ) :
    pos x y (i::l) = Function.update (pos x y l) i (y i) := by
  ext j
  by_cases h : j = i
  · subst j; simp [pos]
  · simp [pos,h]

theorem stack_sends {f : R →+* K} {A : Matrices m ν R} {t : σ → ℝ}
    (F : (σ → U) → Grid m ν → Matrix V B K) (x y : σ → U)
    (h : ∀ (i : σ) (u : σ → U), u i = x i → ∀ o : Other m ν i,
      Sends f (fun j => F u ((cut m ν i).symm (j,o)))
        (fun j => F (Function.update u i (y i)) ((cut m ν i).symm (j,o))) (A i) (t i))
    (l : List σ) (hl : l.Nodup) :
    Sends f (F x) (F (pos x y l)) (stack A l) (l.map t).sum := by
  induction l with
  | nil =>
    have he : pos x y [] = x := by ext; simp [pos]
    rw [he,stack,List.map_nil,List.sum_nil]
    apply Sends.sparse
    intro i j hij
    by_cases h : i = j
    · rw [h]
    · exact (hij (one_apply_ne h)).elim
  | cons i l ih =>
    have hi := List.nodup_cons.mp hl
    rw [stack,List.map_cons,List.sum_cons,add_comm,pos_cons]
    exact (ih hi.2).trans (lift_sends i (h i _ (by simp [pos,hi.1])))

theorem full_sends {f : R →+* K} {A : Matrices m ν R} {t : σ → ℝ}
    (F : (σ → U) → Grid m ν → Matrix V B K) (x y : σ → U)
    (h : ∀ (i : σ) (u : σ → U), u i = x i → ∀ o : Other m ν i,
      Sends f (fun j => F u ((cut m ν i).symm (j,o)))
        (fun j => F (Function.update u i (y i)) ((cut m ν i).symm (j,o))) (A i) (t i)) :
    Sends f (F x) (F y) (full A) (∑ i, t i) := by
  have he : pos x y Finset.univ.toList = y := by ext; simp [pos]
  simpa only [← List.sum_toFinset t (Finset.nodup_toList _),Finset.toList_toFinset,full,he]
    using stack_sends F x y h Finset.univ.toList (Finset.nodup_toList _)

end Grid
end Singmaster.Growing.Transport
