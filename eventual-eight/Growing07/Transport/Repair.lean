import Growing07.Transport.Padding

/-!
# Simultaneous repairs of damaged permutation edges

An edge whose integer endpoints agree modulo L^(2s-1) is repaired by
a bounded word on a single buffer. The corrected matrix agrees with
the shared padding in every ring killing L^b. This is exact even where
the chosen offset permutation crosses a box boundary.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Window
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport
open scoped Classical

variable {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CharZero R] [IsDomain R]
  {s L : ℕ} [NeZero s] {P : Profile σ s}
variable (w : Window P)

def displaced (u : G σ s ℤ) (d : Direction σ s) (z : ℤ) (i : w.Pad) :=
  lineBlock d z (i.2.val*u) i.1

omit [CharZero R] in
theorem entrance {u : G σ s ℤ} {d : Direction σ s}
    {e : Fin w.mesh.m → Equiv.Perm w.H}
    (he : ∀ j, (Nat.card {h : w.H // h.val*u*line d (j.val:ℤ) ≠ (e j h).val*u}:ℝ)
        ≤ w.offset * Fintype.card w.H) :
    Works P (w.edge u ∘ w.adjust e) (w.displaced u d 0) (1 : Matrix w.Pad w.Pad R)
      0 w.offset := by
  rw [← first_one]
  apply Works.first
  intro j
  refine Works.except P _ ?_ (he j.1)
  intro h hh
  simpa only [Function.comp_apply,edge,adjust,Equiv.prodCongrRight_apply,displaced,lineBlock,
    zero_add] using (not_not.mp hh).symm

omit [CharZero R] in
theorem exit {u : G σ s ℤ} {d : Direction σ s}
    {e : Fin w.mesh.m → Equiv.Perm w.H} (z : ℤ)
    (he : ∀ j, (Nat.card {h : w.H // h.val*u*line d (j.val:ℤ) ≠ (e j h).val*u}:ℝ)
        ≤ w.offset * Fintype.card w.H) :
    Works P (w.displaced u d z) (w.edge (u * line d z) ∘ w.adjust e)
      (1 : Matrix w.Pad w.Pad R) 0 w.offset := by
  rw [← first_one]
  apply Works.first
  intro j
  refine Works.except P _ ?_ (he j.1)
  intro h hh
  simp only [Function.comp_apply,edge,adjust,Equiv.prodCongrRight_apply,displaced,lineBlock]
  rw [add_comm,line_add,← mul_assoc,not_not.mp hh,mul_assoc]

theorem layer (hL : w.Allowed L) (u : G σ s ℤ) (hu : u ∈ lattice σ s)
    (hs : Bounded ((gain σ s+1)*(w.geom.Ar*w.M)) u)
    (d : Direction σ s) (z : ℤ) (hd : (L:ℤ) ∣ z) (hsz : z.natAbs ≤ w.geom.Ar*w.M) :
    ∃ A : Matrix w.Pad w.Pad R, Works P (w.edge u) (w.edge (u*line d z))
        A w.layerCost w.layerLoss ∧ Copies L w.b A (w.padLine R) := by
  choose e he using w.offset_match u hu hs d
  let T := repairLine R w.mesh.m w.mesh.ν L w.b z 0
  let M := Matrix.blockDiagonal (fun _ : w.H => T)
  have hz : (z.natAbs:ℝ) ≤ Real.exp w.T := (Nat.cast_le.mpr hsz).trans w.steps
  have mid : Works P (w.displaced u d 0) (w.displaced u d z) M
      w.layerCost (w.mesh.err + dimCap σ s P.a*w.ε) :=
    Works.block fun h => repair_works d (h.val*u) w.mesh.fit hL.pos w.bpos w.bmax
      w.Tpos w.nodes hz hL.cost w.precision
  let perm := (w.adjust e).symm
  refine ⟨M.submatrix perm perm,?_,?_⟩
  · have hd' := (((w.entrance he).trans mid).trans (w.exit z he)).reindex perm perm
    rw [Matrix.mul_one,Matrix.one_mul,zero_add,add_zero] at hd'
    have eq : w.offset + (w.mesh.err + dimCap σ s P.a*w.ε) + w.offset = w.layerLoss := by
      unfold layerLoss; ring
    rw [eq] at hd'
    simpa only [perm, Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hd'
  · have hc : Copies L w.b T (plainLine R w.mesh.m w.mesh.ν 0) :=
      repairLine_copies (by rw [zero_sub]; exact dvd_neg.mpr hd)
    have hb : Copies L w.b M (w.padLine R) := Copies.block (fun _ => hc)
    have hr := hb.reindex perm perm
    rwa [show (w.padLine R).submatrix perm perm = w.padLine R from w.pad_invariant e] at hr

/-- The padded index is reused along the full word, not powered with it. -/
theorem walk (hL : w.Allowed L) {u v : G σ s ℤ} (hu : u ∈ lattice σ s)
    (Q : Path v L (w.geom.Ar*w.M) w.geom.nr)
    (hs : ∀ k, Bounded ((gain σ s+1)*(w.geom.Ar*w.M)) (u*Q.mask k))
    (k : ℕ) :
    ∃ A : Matrix w.Pad w.Pad R, Works P (w.edge u) (w.edge (u*Q.mask k))
        A (k*w.layerCost) (k*w.layerLoss) ∧ Copies L w.b A (w.padLine R ^ k) := by
  induction k with
  | zero =>
    rw [Q.start,mul_one,Nat.cast_zero,zero_mul,zero_mul,pow_zero]
    exact ⟨1,Works.one _ _,Copies.refl _ _ _⟩
  | succ k ih =>
    obtain ⟨A,ha,ha'⟩ := ih
    obtain ⟨C,hc,hc'⟩ := w.layer (R:=R) hL (u * Q.mask k)
      ((lattice σ s).mul_mem hu (Q.integral k)) (hs k)
      (Q.dir k) (Q.t k) (Q.step_dvd k) (Q.step_bound k)
    rw [Q.step_eq,← mul_assoc,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,pow_succ']
    exact ⟨C*A,ha.trans hc,ha'.trans hc'⟩

theorem repair (hL : w.Allowed L) {u v : G σ s ℤ} (hu : w.End u) (hv : w.End v)
    (he : reduce (L^(2*s-1)) u = reduce (L^(2*s-1)) v) :
    ∃ A : Matrix w.Pad w.Pad R,
      Works P (w.edge u) (w.edge v) A w.fee w.err ∧ Copies L w.b A (w.pad R) := by
  obtain ⟨Q,hs⟩ := w.geom.repair L w.M hL.pos w.Mpos hL.coprime
    u v hu.mem hv.mem hu.small hv.small he
  obtain ⟨A,ha,ha'⟩ := w.walk (R:=R) hL hu.mem Q hs w.geom.nr
  rw [Q.finish,mul_inv_cancel_left] at ha
  exact ⟨A,ha,ha'⟩

end Singmaster.Growing.Transport.Window
