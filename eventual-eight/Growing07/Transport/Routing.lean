import Growing07.Transport.Joint
import OAI.NumberTheory.ABC.Transport.Shuttle

/-!
# Uniform Cartesian routing with simultaneous auxiliary masks

`A` is the persistent buffer. The route acts on displayed masks, not on
arbitrary independent choices of representatives at each vertex. Thus
reindexing and composing a route preserve all local comparisons.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport

structure Display (σ : Type) (s : ℕ) [NeZero s] (I A X : Type) where
  main : A → X → G σ s ℤ
  aux : I → A → X → G σ s ℤ

namespace Display
variable {σ I A X D E : Type} {s : ℕ} [NeZero s] [Fintype σ]
  (R : Type) [CommRing R] [IsDomain R]
  (P : Profile σ s) (L : I → ℕ) (b : ℕ)
  (d : Display σ s I A X) [Fintype A] [Fintype D] [Fintype E]

def actual (x : D → X) (j : D × A) := d.main j.2 (x j.1)
def proxy (x : D → X) (i : I) (j : D × A) := d.aux i j.2 (x j.1)
def Forward (x y : D → X) (h : ℝ × ℝ) (r : ℝ) :=
  Joint R P L b (d.actual x) (d.actual y) (d.proxy x) (d.proxy y) h r

variable {R P L b d} {x y z : D → X} {h k : ℝ × ℝ} {r t : ℝ}

theorem Forward.reindex (u : d.Forward R P L b x y h r) (e f : E ≃ D) :
    d.Forward R P L b (x ∘ e) (y ∘ f) h r :=
  Joint.reindex u (e.prodCongr (.refl A)) (f.prodCongr (.refl A))

theorem Forward.batch {x y : E × D → X}
    (u : ∀ e, d.Forward R P L b (fun j => x (e,j)) (fun j => y (e,j)) h r) :
    d.Forward R P L b x y h r := by
  have v : Joint R P L b
      (fun j : E × D × A => d.main j.2.2 (x (j.1,j.2.1)))
      (fun j => d.main j.2.2 (y (j.1,j.2.1)))
      (fun i j => d.aux i j.2.2 (x (j.1,j.2.1)))
      (fun i j => d.aux i j.2.2 (y (j.1,j.2.1))) h r :=
    Joint.first u
  exact v.reindex (.prodAssoc _ _ _) (.prodAssoc _ _ _)

theorem Forward.perm (u : Match x y r) : d.Forward R P L b x y 0 r := by
  exact Joint.block fun a => Joint.perm u (d.main a) (fun i => d.aux i a)

variable [Semigroup X]
def route (R : Type) [CommRing R] [IsDomain R]
    (P : Profile σ s) (L : I → ℕ) (b : ℕ) (d : Display σ s I A X) :
    Routing X (ℝ × ℝ) where
  ride x y h r := ∀ a : X, d.Forward R P L b (a * x ·) (a * y ·) h r ∧
    d.Forward R P L b (a * y ·) (a * x ·) h r
  mono u hh hr a := ⟨Joint.mono (u a).1 hh hr,Joint.mono (u a).2 hh hr⟩
  symm u a := (u a).symm
  trans := by
    intro _ _ x y z h k r t u v a
    refine ⟨Joint.trans (u a).1 (v a).1,?_⟩
    rw [add_comm h k,add_comm r t]
    exact Joint.trans (v a).2 (u a).2
  reindex u e f a := ⟨(u a).1.reindex e f,(u a).2.reindex f e⟩
  of_match u a := ⟨Forward.perm (u.map (a * ·)),Forward.perm (u.symm.map (a * ·))⟩
  batch u a := ⟨Forward.batch (fun e => (u e a).1),Forward.batch (fun e => (u e a).2)⟩
  leftTranslate hassoc u g a := by simpa only [hassoc] using u (a*g)

section Extract
variable {Y : Type} [Monoid Y] {x y : D → Y} {d : Display σ s I A Y}

theorem forward (u : (d.route R P L b).ride x y h r) : d.Forward R P L b x y h r := by
  simpa only [one_mul] using (u 1).1

theorem backward (u : (d.route R P L b).ride x y h r) : d.Forward R P L b y x h r := by
  simpa only [one_mul] using (u 1).2

end Extract
end Display

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {D : Type} [Fintype D]

abbrev Γ (σ : Type) [DecidableEq σ] (s : ℕ) [NeZero s] := ↥(lattice σ s)

def box {B : ℝ} (a : Level σ s B) : Γ σ s := ⟨a.val,a.mem⟩
def stroke (d : Direction σ s) (z : ℤ) : Γ σ s := ⟨line d z,line_mem d z⟩
def row (m : Mesh P) (d : Direction σ s) (z : ℤ) (j : m.Slots) : Γ σ s :=
  stroke d (z+(j.1.val:ℤ))

omit [Fintype σ] in
theorem match_lift {x y : D → Γ σ s} {r : ℝ}
    (u : Match (fun i => (x i).val) (fun i => (y i).val) r) : Match x y r := by
  classical
  let f : G σ s ℤ → Γ σ s := fun g => if h : g ∈ lattice σ s then ⟨g,h⟩ else 1
  have e (a : Γ σ s) : f a.val = a := dite_eq_left a.property
  simpa only [e] using u.map f

omit [Fintype σ] in
theorem stroke_add (d : Direction σ s) (z t : ℤ) :
    stroke d (z+t) = stroke d z * stroke d t := Subtype.ext (line_add ..)

theorem row_shift (m : Mesh P) (d : Direction σ s) (z t : ℤ) (j : m.Slots) :
    stroke d z * row m d t j = row m d (z+t) j := by
  rw [row,row,← stroke_add,add_assoc]

theorem row_slide (m : Mesh P) (d : Direction σ s) (t : ℤ) (j : m.Slots) :
    row m d 0 j * stroke d t = row m d t j := by
  rw [row,row,← stroke_add,zero_add,add_comm]

variable {I A R : Type} [CommRing R] [IsDomain R] [Fintype A]
  {L : I → ℕ} {b : ℕ} {h : ℝ × ℝ} {r : ℝ}
  {d : Display σ s I A (Γ σ s)}

theorem row_ride (m : Mesh P) (l : Direction σ s) (t : ℤ)
    (u : ∀ (a : Γ σ s) (z : ℤ), z.natAbs = t.natAbs →
      d.Forward R P L b (a * row m l 0 ·) (a * row m l z ·) h r) :
    (d.route R P L b).ride (row m l 0) (row m l t) h r := by
  intro a
  refine ⟨u a t rfl,?_⟩
  simpa only [mul_assoc,row_shift,add_zero,add_neg_cancel] using
    u (a*stroke l t) (-t) (Int.natAbs_neg _)

def ordinary (σ : Type) [DecidableEq σ] (s : ℕ) [NeZero s] :
    Display σ s Empty Unit (Γ σ s) := ⟨fun _ a => a.val,fun i => nomatch i⟩

def simple (R : Type) [CommRing R] [IsDomain R] (P : Profile σ s) :=
  (ordinary σ s).route R P (fun _ : Empty => 0) 0

theorem simple_ride [CharZero R] (m : Mesh P) (l : Direction σ s)
    (t : ℤ) (T : ℝ) (hT : 0 ≤ T) (hm : (m.m:ℝ) ≤ Real.exp T)
    (ht : (t.natAbs:ℝ) ≤ Real.exp T) :
    (simple R P).ride (row m l 0) (row m l t) (m.fee T,0) m.err := by
  apply row_ride
  intro a z hz
  have u := plain_works (R:=R) (P:=P) l a.val m.fit m.orders hT hm (hz ▸ ht : (z.natAbs:ℝ) ≤ _)
  exact ⟨_,u.reindex (.prodPUnit _) (.prodPUnit _),fun i => nomatch i⟩

theorem simple_works {x y : D → Γ σ s} (u : (simple R P).ride x y h r) :
    ∃ C : Matrix D D R, Works P (fun i => (x i).val) (fun i => (y i).val) C h.1 r := by
  obtain ⟨C,hc,-⟩ := Display.forward u
  exact ⟨_,hc.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm⟩

end Singmaster.Growing.Transport
