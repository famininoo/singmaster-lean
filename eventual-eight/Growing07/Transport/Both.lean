import Growing07.Transport.Expansion

/-!
# Bidirectional joint edges and graph insertion data

The public graph interface deliberately takes integer entrance lists
shared by all true labels, and one list per simulation prime. The
central displacement is excluded from both lists.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport
open Real (exp)

variable {σ I D E R : Type} [Fintype σ] [CommRing R] [IsDomain R] {s b : ℕ}
  [NeZero s] {P : Profile σ s} [Fintype D] [Fintype E] {L : I → ℕ}
  {h k : ℝ × ℝ} {r t : ℝ}

structure Both (R : Type) [CommRing R] (P : Profile σ s) (L : I → ℕ) (b : ℕ)
    (x y : D → G σ s ℤ) (x' y' : I → D → G σ s ℤ) (h : ℝ × ℝ) (r : ℝ) : Prop where
  outward : Joint R P L b x y x' y' h r
  inward : Joint R P L b y x y' x' h r

namespace Both
variable {x y z : D → G σ s ℤ} {x' y' z' : I → D → G σ s ℤ}

theorem trans (u : Both R P L b x y x' y' h r) (v : Both R P L b y z y' z' k t) :
    Both R P L b x z x' z' (h+k) (r+t) := by
  refine ⟨u.outward.trans v.outward,?_⟩
  rw [add_comm h k,add_comm r t]
  exact v.inward.trans u.inward

theorem block {x y : D × E → G σ s ℤ} {x' y' : I → D × E → G σ s ℤ}
    (u : ∀ e, Both R P L b (fun j => x (j,e)) (fun j => y (j,e))
      (fun i j => x' i (j,e)) (fun i j => y' i (j,e)) h r) :
    Both R P L b x y x' y' h r :=
  ⟨Joint.block fun e => (u e).outward,Joint.block fun e => (u e).inward⟩

theorem first {x y : E × D → G σ s ℤ} {x' y' : I → E × D → G σ s ℤ}
    (u : ∀ e, Both R P L b (fun j => x (e,j)) (fun j => y (e,j))
      (fun i j => x' i (e,j)) (fun i j => y' i (e,j)) h r) :
    Both R P L b x y x' y' h r :=
  ⟨Joint.first fun e => (u e).outward,Joint.first fun e => (u e).inward⟩

theorem reindex (u : Both R P L b x y x' y' h r) (e : E ≃ D) :
    Both R P L b (x ∘ e) (y ∘ e) (fun i => x' i ∘ e) (fun i => y' i ∘ e) h r :=
  ⟨u.outward.reindex e e,u.inward.reindex e e⟩

theorem same (hu : Match x y r) :
    Both R P L b x y (fun _ => x) (fun _ => y) 0 r :=
  ⟨Joint.perm hu id (fun _ => id), Joint.perm hu.symm id (fun _ => id)⟩

end Both

variable [DecidableEq σ] {w : Window P} {Z Y : ℝ} {K : ℕ}

structure Masks (s : ℕ) [NeZero s] (L : I → ℕ)
    (x : D → G σ s ℤ) (u : I → D → G σ s ℤ) (Y : ℝ) (K : ℕ) : Prop where
  inside : ∀ j, x j ∈ lattice σ s
  inside' : ∀ i j, u i j ∈ lattice σ s
  large : ∀ j, Bounded (radius Y) (x j)
  small : ∀ i j, Bounded K (u i j)
  congr : ∀ i j, reduce (Window.modulus s (L i)) (x j) =
    reduce (Window.modulus s (L i)) (u i j)

namespace Window

theorem route_both {x y : D → Γ σ s} (h₀ : (w.route R L).ride x y h r) :
    Both R P L w.b ((w.folded L).actual x) ((w.folded L).actual y)
      ((w.folded L).proxy x) ((w.folded L).proxy y) h r :=
  ⟨Display.forward h₀,Display.backward h₀⟩

variable [CharZero R]

theorem switch_both (hl : ∀ i, w.Allowed (L i)) (x : D → G σ s ℤ)
    (u v : I → D → G σ s ℤ)
    (hu : ∀ i j, w.End (u i j)) (hv : ∀ i j, w.End (v i j))
    (he : ∀ i j, reduce (modulus s (L i)) (u i j) = reduce (modulus s (L i)) (v i j)) :
    Both R P L w.b (w.liftEdge x) (w.liftEdge x)
      (fun i => w.liftEdge (u i)) (fun i => w.liftEdge (v i))
      (w.fee,w.fee) w.err :=
  ⟨w.switch hl x u v hu hv he,w.switch hl x v u hv hu fun i j => (he i j).symm⟩

def rim (w : Window P) (Y Z : ℝ) :=
  (Box.cost σ s w.geom.c₀:ℝ)*exp 1*exp (Y-Z)

theorem enter {T : ℝ} (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (f : D → Level σ s T) :
    Both R P L w.b (fun a : D × w.Pad => a.2.2.val)
      ((w.folded L).actual (box ∘ f)) (fun _ a => a.2.2.val)
      ((w.folded L).proxy (box ∘ f)) (0 + (w.fee,w.fee)) (w.rim T w.B + w.err) := by
  let x := fun j => (f j).val
  have p : Both R P L w.b (fun a : D × w.Pad => a.2.2.val)
      (w.liftEdge x) (fun _ a => a.2.2.val) (fun _ => w.liftEdge x) 0 (w.rim T w.B) := by
    refine Both.first fun j => Both.first fun _ => Both.same ?_
    exact (match_right_level (L:=T) (Y:=w.B) (g:=x j)
      w.geom.basis ht ht' (f j).mem (f j).bounded).symm
  refine p.trans (switch_both hr.good x (fun _ => x) (fun i j => w.rep (L i) (x j))
    (fun _ j => ⟨(f j).mem,(f j).bounded.mono hs⟩) (fun i j => hr.rep_end i (f j).mem)
    (fun i j => (w.rep_reduce _ _).symm))

variable {x : D → G σ s ℤ} {u : I → D → G σ s ℤ}

def reach (w : Window P) (f : E → Level σ s Z) (x : D → G σ s ℤ)
    (a : (E × D) × w.Pad) := w.edge ((f a.1.1).val * x a.1.2) a.2

def reachAux (w : Window P) (L : I → ℕ) (f : E → Level σ s Z)
    (u : I → D → G σ s ℤ) (i : I) (a : (E × D) × w.Pad) :=
  w.edge (w.rep (L i) (f a.1.1).val * u i a.1.2) a.2

theorem insert (hr : w.Room L K) (hy : 0 ≤ Y) (hy' : Y ≤ Z)
    (hx : Masks s L x u Y K) {f : E → Level σ s Z} (hf : EvenFibers f) :
    Both R P L w.b ((w.folded L).actual (fun a : E × D => box (f a.1)))
      (w.reach f x) ((w.folded L).proxy (fun a : E × D => box (f a.1)))
      (w.reachAux L f u) (0 + (w.fee,w.fee)) (w.rim Y Z + w.err) := by
  let g (j : D) : Γ σ s := ⟨x j,hx.inside j⟩
  let a := fun j : E × D => box (f j.1)
  let c := fun j : E × D => box (f j.1) * g j.2
  have p : (w.route R L).ride a c 0 (w.rim Y Z) := by
    apply batch_right
    intro j
    have mt : Match (fun v : Level σ s Z => box v * g j) box (w.rim Y Z) := by
      apply match_lift
      change Match (fun v : Level σ s Z => v.val*x j) Box.val _
      exact match_right_level (L:=Y) (Y:=Z) (g:=x j)
        w.geom.basis hy hy' (hx.inside j) (hx.large j)
    exact (w.route R L).pullback ((w.route R L).of_match mt.symm) hf
  let left := fun i j => w.rep (L i) (c j).val
  let right := fun i (j : E × D) => w.rep (L i) (f j.1).val * u i j.2
  have hl (i j) : w.End (left i j) := hr.rep_end i (c j).property
  have hu (i j) : w.End (right i j) :=
    hr.mul_end i (f j.1).mem (hx.inside' i j.2) (hx.small i j.2)
  have he (i j) : reduce (modulus s (L i)) (left i j) = reduce (modulus s (L i)) (right i j) := by
    change reduce _ (w.rep _ ((f j.1).val*x j.2)) =
      reduce _ (w.rep _ (f j.1).val*u i j.2)
    rw [w.rep_reduce,map_mul,map_mul,w.rep_reduce,hx.congr i j.2]
  exact (route_both p).trans
    (switch_both hr.good (fun j => (c j).val) left right hl hu he)

def mouth (w : Window P) := (0 : ℝ × ℝ) + (w.fee,w.fee)
def arm (w : Window P) (h : ℝ × ℝ) := w.mouth + h + w.mouth
def toll (w : Window P) (T Y Z r : ℝ) :=
  (w.rim T w.B + w.err) + r + (w.rim Y Z + w.err)

theorem embark {T : ℝ} (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z) (hx : Masks s L x u Y K)
    {f₀ : E → Level σ s T} {f : E → Level σ s Z} (hf : EvenFibers f)
    (p : (w.route R L).ride (box ∘ f₀) (box ∘ f) h r) :
    Both R P L w.b (fun a : (E × D) × w.Pad => a.2.2.val)
      (w.reach f x) (fun _ a => a.2.2.val) (w.reachAux L f u)
      (w.arm h) (w.toll T Y Z r) := by
  have t : (w.route R L).ride
      (fun a : E × D => box (f₀ a.1)) (fun a => box (f a.1)) h r :=
    batch_right _ fun _ => p
  exact ((enter hr ht ht' hs (fun a : E × D => f₀ a.1)).trans
    (route_both t)).trans (insert hr hy hy' hx hf)

end Window
end Singmaster.Growing.Transport
