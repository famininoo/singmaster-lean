import Growing07.Transport.Jacket

/-!
# Uniform input/output alphabets and the common kernel

The maps, prefix, and their dimensions are fixed before graph channels
or labels are selected. Inside each channel all labels use exactly the
same prefix matrix.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ I D E U R J : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
  {s b K : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype U] {L : I → ℕ}
  {lo hi Y hp ep e : ℝ} {h : ℝ × ℝ}

structure Frame (R : Type) [CommRing R] (P : Profile σ s) (D U : Type)
    [Fintype D] [Fintype U] (L : I → ℕ) (b : ℕ) (lo hi Y : ℝ) (K : ℕ)
    (hp ep : ℝ) (h : ℝ × ℝ) (e : ℝ) where
  source : U → Level σ s lo
  target : U → Level σ s hi
  source_even : EvenFibers source
  target_even : EvenFibers target
  pre : Matrix U U R
  pre_works : Works P (Box.val ∘ source) (Box.val ∘ target) pre hp ep
  enclose : ∀ {x : D → G σ s ℤ} {u : I → D → G σ s ℤ}, Masks s L x u Y K →
    Nonempty (Encloses R P (Box.val ∘ target) L b x u h e)

namespace Frame
variable (F : Frame R P D U L b lo hi Y K hp ep h e)

def src := Box.val ∘ F.source
def dst := Box.val ∘ F.target

def run (M : Matrix U U R) := M * F.pre

theorem design {M : Matrix U U R} {k : ℝ} (hM : Design M k) :
    Design (F.run M) (hp + k) := F.pre_works.toDesign.trans hM

omit [IsDomain R] in
theorem models {S : Type} [CommRing S] {f : R →+* S} {M N : Matrix U U R}
    (hm : Models f M N) : Models f (F.run M) (F.run N) :=
  (Models.exact' (A:=F.pre) rfl).trans hm

omit [IsDomain R] in
theorem splits :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (M : J → Matrix U U R) (t : ℝ),
      (∀ j, Sends f (P.view g F.dst) (P.view (g*tau (z j)) F.dst) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (t*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst) (fun j => (F.run (M j)).map f) := by
  filter_upwards [F.pre_works.sends] with p hc
  intro _ f g z M t hm
  exact common_prefix_map f (R:=F.pre) (S:=M) (hc f g) hm

variable {x : D → G σ s ℤ} {u : I → D → G σ s ℤ} {H r k : ℝ}

def lift {x : J → D → G σ s ℤ} (c : ∀ j, Jacket R P F.dst (x j) H r)
    (M : J → Matrix D D R) (j : J) := F.run ((c j).run (M j))

theorem lift_design {x : J → D → G σ s ℤ} (c : ∀ j, Jacket R P F.dst (x j) H r)
    (M : J → Matrix D D R) (hm : ∀ j, Design (M j) k) (j : J) :
    Design (F.lift c M j) (hp + (H+k+H)) := F.design ((c j).design (hm j))

omit [IsDomain R] in
theorem lift_splits [Finite J] {x : J → D → G σ s ℤ}
    (c : ∀ j, Jacket R P F.dst (x j) H r) (M : J → Matrix D D R) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (t : ℝ),
      (∀ j (v : Wig σ s p), Sends f (P.view v (x j)) (P.view (v*tau (z j)) (x j)) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        ((r+t+r)*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst) (fun j => (F.lift c M j).map f) := by
  filter_upwards [F.splits (J:=J),eventually_all.mpr (fun j => (c j).sends)] with p hu hv
  intro _ f g z t hm
  exact hu f g z (fun j => (c j).run (M j)) (r+t+r) fun j => hv j f g _ _ _ (hm j)

omit [IsDomain R] in
theorem lift_models {J' : Type} {x : J → D → G σ s ℤ} {x' : J' → D → G σ s ℤ}
    {H' r' : ℝ} (c : ∀ j, Jacket R P F.dst (x j) H r)
    (c' : ∀ j, Jacket R P F.dst (x' j) H' r')
    (M : J → Matrix D D R) (M' : J' → Matrix D D R) {j : J} {j' : J'} {ℓ : ℕ}
    (hs : (c j).Simulates (c' j') ℓ b)
    {S : Type} [CommRing S] {f : R →+* S} (hf : (ℓ:S)^b = 0) (hm : Models f (M' j') (M j)) :
    Models f (F.lift c' M' j') (F.lift c M j) :=
  F.models (hs.model hf hm)

variable (c : Encloses R P F.dst L b x u h e)

def truth (M : J → Matrix D D R) : J → Matrix U U R :=
  F.lift (x:=fun _ => x) (fun _ => c.actual) M

def auxiliary (l : J → I) (M : J → Matrix D D R) : J → Matrix U U R :=
  F.lift (x:=fun j => u (l j)) (fun j => c.proxy (l j)) M

theorem truth_design (M : J → Matrix D D R) (hm : ∀ j, Design (M j) k) (j : J) :
    Design (F.truth c M j) (hp + (h.1+k+h.1)) := F.design (c.actual.design (hm j))

theorem auxiliary_design (l : J → I) (M : J → Matrix D D R)
    (hm : ∀ j, Design (M j) k) (j : J) :
    Design (F.auxiliary c l M j) (hp + (h.2+k+h.2)) := F.design ((c.proxy (l j)).design (hm j))

omit [IsDomain R] in
theorem truth_splits [Finite J] (M : J → Matrix D D R) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (t : ℝ),
      (∀ j (v : Wig σ s p), Sends f (P.view v x) (P.view (v*tau (z j)) x) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        ((e+t+e)*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst) (fun j => (F.truth c M j).map f) :=
  F.lift_splits (x:=fun _ => x) (fun _ => c.actual) M

omit [IsDomain R] in
theorem auxiliary_splits [Finite J] (l : J → I) (M : J → Matrix D D R) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (t : ℝ),
      (∀ j (v : Wig σ s p), Sends f (P.view v (u (l j))) (P.view (v*tau (z j)) (u (l j))) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        ((e+t+e)*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst)
        (fun j => (F.auxiliary c l M j).map f) :=
  F.lift_splits (x:=fun j => u (l j)) (fun j => c.proxy (l j)) M

omit [IsDomain R] in
theorem comparison {J' : Type} (l : J' → I) (M : J → Matrix D D R)
    (M' : J' → Matrix D D R) {j : J} {j' : J'} {S : Type} [CommRing S] {f : R →+* S}
    (hf : (L (l j'):S)^b = 0) (hm : Models f (M' j') (M j)) :
    Models f (F.auxiliary c l M' j') (F.truth c M j) :=
  F.models ((c.sim (l j')).model hf hm)

end Frame

namespace Window
variable [CharZero R] {w : Window P} {T Z : ℝ} {d₀ d₁ d₂ : ℕ}
  {h₀ h₁ v : ℝ × ℝ} {r₀ r₁ r : ℝ}

def price (w : Window P) (k : ℝ) (v : ℝ × ℝ) := (k,k) + w.arm v
def leak (w : Window P) (t T Y Z r : ℝ) := t + w.toll T Y Z r

theorem make_frame (D : Type) [Fintype D] (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z)
    (a : (simple R P).Shuttle (box : Level σ s lo → Γ σ s)
      (box : Level σ s hi → Γ σ s) h₀ r₀ d₀)
    (b₀ : (simple R P).Shuttle (box : Level σ s hi → Γ σ s)
      (box : w.H → Γ σ s) h₁ r₁ d₁)
    (c : (w.route R L).Shuttle (box : Level σ s T → Γ σ s)
      (box : Level σ s Z → Γ σ s) v r d₂)
    (hd₀ : d₀ ∣ Fintype.card (Deck E D w.Pad)) (hd₁ : d₁ ∣ Fintype.card (Deck E D w.Pad))
    (hd₂ : d₂ ∣ Fintype.card E) :
    Nonempty (Frame R P D (Deck E D w.Pad) L w.b lo hi Y K h₀.1 r₀
      (w.price h₁.1 v) (w.leak r₁ T Y Z r)) := by
  obtain ⟨src,hsrc⟩ := EvenFibers.exists_of_dvd (a.left.trans hd₀)
  obtain ⟨dst,hdst⟩ := EvenFibers.exists_of_dvd (a.right.trans hd₀)
  obtain ⟨start,hstart⟩ := EvenFibers.exists_of_dvd (c.left.trans hd₂)
  obtain ⟨stop,hstop⟩ := EvenFibers.exists_of_dvd (c.right.trans hd₂)
  have buf : EvenFibers (fun j : Deck E D w.Pad => j.2.2) := EvenFibers.snd.comp EvenFibers.snd
  obtain ⟨p,hp⟩ := simple_works (a.ride hd₀ hsrc hdst)
  obtain ⟨p₁,hp₁⟩ := simple_works (b₀.ride hd₁ hdst buf)
  obtain ⟨p₂,hp₂⟩ := simple_works (b₀.symm.ride hd₁ buf hdst)
  refine ⟨⟨src,dst,hsrc,hdst,p,hp,?_⟩⟩
  intro x u h
  obtain ⟨o,ho⟩ := shells hr ht ht' hs hy hy' h hstop (c.ride hd₂ hstart hstop)
  choose j hj using ho
  exact ⟨⟨o.jacket.layout hp₁ hp₂,fun i => (j i).jacket.layout hp₁ hp₂,
    fun i => Jacket.layout_simulates _ _ (hj i).simulates hp₁ hp₂⟩⟩

end Window
end Singmaster.Growing.Transport
