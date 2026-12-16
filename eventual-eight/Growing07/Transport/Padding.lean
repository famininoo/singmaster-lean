import Growing07.Transport.Geometry

/-!
# Shared zero-shift padding

For the integral Hermite basis, a zero shift is not the identity. It
mixes only the orders of one node. Choosing the same buffer permutation
at every order makes the padded operator *exactly* conjugation invariant,
including the arbitrarily completed part of each offset permutation.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
  {s : ℕ} [NeZero s] {P : Profile σ s}

theorem first_one {D E : Type} [DecidableEq D] [DecidableEq E] :
    firstBlock (fun _ : E => (1 : Matrix D D R)) = 1 := by
  change (Matrix.blockDiagonal (1 : E → Matrix D D R)).submatrix
    (Equiv.prodComm _ _) (Equiv.prodComm _ _) = 1
  rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

omit [DecidableEq σ] in
theorem Works.pow [IsDomain R] {D : Type} [Fintype D] [DecidableEq D]
    {x : D → G σ s ℤ} {h r : ℝ} {A : Matrix D D R} (w : Works P x x A h r)
    (n : ℕ) : Works P x x (A^n) (n*h) (n*r) := by
  induction n with
  | zero => simpa using (Works.one (R:=R) P x)
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ih.trans w

namespace Window
variable (w : Window P)

def adjust (e : Fin w.mesh.m → Equiv.Perm w.H) : Equiv.Perm w.Pad :=
  Equiv.prodCongrRight (fun i : w.mesh.Slots => e i.1)

def padLine (R : Type) [CommRing R] : Matrix w.Pad w.Pad R :=
  Matrix.blockDiagonal (fun _ : w.H => plainLine R w.mesh.m w.mesh.ν 0)

def pad (R : Type) [CommRing R] : Matrix w.Pad w.Pad R :=
  w.padLine R ^ w.geom.nr

theorem pad_invariant (e : Fin w.mesh.m → Equiv.Perm w.H) :
    (w.padLine R).submatrix (w.adjust e).symm (w.adjust e).symm = w.padLine R := by
  ext ⟨⟨i,r⟩,a⟩ ⟨⟨j,t⟩,b⟩
  simp only [padLine,Matrix.submatrix_apply,Matrix.blockDiagonal_apply,adjust,
    Equiv.prodCongrRight_symm, Equiv.prodCongrRight_apply,Function.comp_apply]
  by_cases h : i = j
  · subst j; simp
  · have he : plainLine R w.mesh.m w.mesh.ν 0 (i,r) (j,t) = 0 := by
      rw [plainLine,Int.cast_zero]
      exact Hermite.fundamental_off _ _ h
    simp [he]

theorem padLine_works [CharZero R] [IsDomain R] (x : w.H → G σ s ℤ) :
    Works P (fun i : w.Pad => x i.2) (fun i => x i.2) (w.padLine R) w.layerCost 0 := by
  have h := plain_design (R:=R) (z:=0) w.mesh.orders w.Tpos w.nodes
    (by simpa using (Real.exp_pos w.T).le)
  refine ⟨(Design.block (fun _ : w.H => h)).mono (le_add_of_nonneg_left w.Wpos),?_⟩
  refine Eventually.of_forall ?_
  intro p _ f g
  apply Sends.sparse
  intro i j hne
  by_cases hij : i.2 = j.2
  · simp only [Profile.view,hij]
  · simp [padLine,Matrix.blockDiagonal_apply,hij] at hne

theorem pad_works [CharZero R] [IsDomain R] (x : w.H → G σ s ℤ) :
    Works P (fun i : w.Pad => x i.2) (fun i => x i.2) (w.pad R) w.fee 0 := by
  simpa only [mul_zero,pad,fee] using (w.padLine_works (R:=R) x).pow w.geom.nr

theorem pad_edge [CharZero R] [IsDomain R] (x : G σ s ℤ) :
    Works P (w.edge x) (w.edge x) (w.pad R) w.fee 0 :=
  w.pad_works (fun h => h.val*x)

end Window
end Singmaster.Growing.Transport
