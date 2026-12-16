import Growing07.Transport.Design
/-!
# Index shuffles and repeated blocks
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open Matrix
open OAI.NumberTheory.ABC.Transport

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {D E V B : Type} [Fintype D] [Fintype E] [Fintype V] [Fintype B] {r : ℝ}

/-- A permutation takes source index j to output index e j. -/
def shuffle (R : Type) [CommRing R] [DecidableEq D] (e : Equiv.Perm D) : Matrix D D R :=
  (1 : Matrix D D R).submatrix e.symm (Equiv.refl D)

theorem shuffle_design [DecidableEq D] [IsDomain R] (e : Equiv.Perm D) :
    Design (shuffle R e) 0 :=
  Design.one.reindex (Equiv.refl _) e.symm

omit [Fintype V] in
theorem shuffle_sends [DecidableEq D] (f : R →+* K) {x y : D → Matrix V B K}
    (e : Equiv.Perm D) (P : D → Prop)
    (he : ∀ j, ¬ P j → x j = y (e j))
    (h : (Nat.card {i // P i}:ℝ) ≤ r * Fintype.card D) :
    Sends f x y (shuffle R e) r := by
  have h' := Sends.except (y:=y ∘ e) f P he h
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    Equiv.coe_refl,shuffle] using h'.reindex (Equiv.refl _) e.symm

/-- Block diagonal with copies indexed by the *first* factor. -/
def firstBlock [DecidableEq E] (A : E → Matrix D D R) : Matrix (E × D) (E × D) R :=
  (blockDiagonal A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem Design.first [IsDomain R] [DecidableEq E] {A : E → Matrix D D R}
    (h : ∀ i, Design (A i) r) : Design (firstBlock A) r :=
  (Design.block h).reindex (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem Sends.first [DecidableEq E] {A : E → Matrix D D R} {f : R →+* K}
    {x y : E × D → Matrix V B K}
    (h : ∀ i, Sends f (fun j => x (i,j)) (fun j => y (i,j)) (A i) r) :
    Sends f x y (firstBlock A) r :=
  (Sends.block (x:=x ∘ Prod.swap) (y:=y ∘ Prod.swap) h).reindex
    (Equiv.prodComm ..) (Equiv.prodComm ..)

omit [Fintype E] [Fintype D] in
theorem Models.first_copies [DecidableEq E] {A C : Matrix D D R} {f : R →+* S}
    (h : Models f A C) :
    Models f (firstBlock (fun _ : E => A)) (firstBlock (fun _ : E => C)) :=
  (h.copies (E:=E)).reindex (Equiv.prodComm ..) (Equiv.prodComm ..)

omit [Fintype E] [Fintype D] in
theorem firstBlock_map [DecidableEq E] (A : E → Matrix D D R) (f : R →+* S) :
    (firstBlock A).map f = firstBlock (fun e => (A e).map f) := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [firstBlock,blockDiagonal_apply,h]

end Singmaster.Growing.Transport
