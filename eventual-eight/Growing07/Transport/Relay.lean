import Growing07.Transport.Slide
import Growing07.Transport.Perm
import Growing07.GraphChannel

/-!
# The graph relay: four slides, one common cyclic shift, four reverse slides
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Relay

open Singmaster.Growing.Graph
open Singmaster.Growing.Roots (Channel)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt
open scoped Classical

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {m E : Fin 4 → ℕ} {ν M c₀ p s q : ℕ} [NeZero s] [Fact p.Prime] {a ω ε δ : ℝ}

abbrev Slots (m : Fin 4 → ℕ) (ν M : ℕ) := Array.Box m M × Grid m ν

def half (m : Fin 4 → ℕ) (ν M : ℕ) (A : Fin 4 → Axis.Op R) : Matrix (Slots m ν M) (Slots m ν M) R :=
  firstBlock (fun _ => Grid.slide m ν A)

def seam (R : Type) [CommRing R] (m : Fin 4 → ℕ) (ν M : ℕ) :
    Matrix (Slots m ν M) (Slots m ν M) R :=
  Matrix.blockDiagonal (fun j => shuffle R (Array.shift (Grid.node j) M))

def mat (m : Fin 4 → ℕ) (ν M : ℕ) (A C : Fin 4 → Axis.Op R) :
    Matrix (Slots m ν M) (Slots m ν M) R :=
  half m ν M C * (seam R m ν M * half m ν M A)

theorem design [IsDomain R] [CharZero K] (f : R →+* K) (hf : Function.Injective f)
    {A C : Fin 4 → Axis.Op R} {T W : Fin 4 → ℝ}
    (h : ∀ i, (A i).Small (m i) ν (T i) (W i))
    (h' : ∀ i, (C i).Small (m i) ν (T i) (W i)) :
    Design (mat m ν M A C) (2*∑ i, (W i + 6*m i*ν*(T i+1))) := by
  have hfwd := Design.first (fun _ : Array.Box m M => Grid.slide_design f hf h)
  have hbwd := Design.first (fun _ : Array.Box m M => Grid.slide_design f hf h')
  have hs : Design (seam R m ν M) 0 :=
    Design.block (fun j => shuffle_design _)
  simpa only [add_zero,two_mul,half,mat] using (hfwd.trans hs).trans hbwd

theorem models (f : R →+* S) {A C A' C' : Fin 4 → Axis.Op R}
    (h : ∀ i, Models f ((A i).mat (m i) ν) ((A' i).mat (m i) ν))
    (h' : ∀ i, Models f ((C i).mat (m i) ν) ((C' i).mat (m i) ν)) :
    Models f (mat m ν M A C) (mat m ν M A' C') :=
  ((Grid.slide_models h).first_copies.trans
    (Models.exact' (A:=seam R m ν M) (C:=seam R m ν M) rfl)).trans
      (Grid.slide_models h').first_copies

abbrev Wp (p s : ℕ) [Fact p.Prime] := W p s (ZMod p)
abbrev GG (p s : ℕ) [NeZero s] [Fact p.Prime] := G (Fin 4) s (Wp p s)

def packets (q c₀ : ℕ) (a : ℝ) (g : GG p s) (H : Channel)
    (z : Fin 4 → Wp p s) (j : Slots m ν M) :=
  Grid.packets q a g (MvPolynomial.map (Int.castRingHom _) (Array.poly c₀ H j.1)) z j.2

theorem half_sends (f : R →+* ZMod p) (h : ∀ i, Fit (Fin 4) s (E i) q (m i) ν a ω)
    (hp : ∀ i, m i ≤ p) (hq : W₀ (Fin 4) s ≤ q)
    (g : GG p s) (H : Channel) (hD : ∀ i r, (H.R i).degreeOf r ≤ E (axis i r))
    {x y : Fin 4 → Wp p s} {A : Fin 4 → Axis.Op R}
    (hz : ∀ i, f (A i).num = f (A i).den * W.base (y i - x i))
    (hb : ∀ i, (A i).width ≤ ε * ν) :
    Sends f (packets q c₀ a g H x) (packets q c₀ a g H y) (half m ν M A)
      (Grid.rate (Fin 4) s a ω ε) := by
  apply Sends.first
  intro t
  exact Grid.slide_sends f h hp hq g _ (Array.degree_map_form _ _ _ hD t)
    (x:=x) (y:=y) (A:=A) hz hb

theorem seam_sends (f : R →+* ZMod p) (hδ : 3 ≤ δ*(M+1))
    (g : GG p s) {H : Channel} {z : Fin 4 → Wp p s} {c : Wp p s}
    (h : Array.MappedSeam s c₀ m M H z c) :
    Sends f (packets q c₀ a g H z) (packets q c₀ a (g*tau (c₀*c)) H z)
      (seam R m ν M) δ := by
  apply Sends.block
  intro j
  apply shuffle_sends f _ (fun i => i ∈ Array.bad (Grid.node j) M)
  · intro i hi
    apply congrArg (sectionAt q a)
    change g * graph s _ (Array.node (Grid.node j) + z) =
      (g * tau (c₀*c)) * graph s _ (Array.node (Grid.node j) + z)
    rw [h i (Grid.node j) hi, mul_assoc, (tau_commute (c₀*c) _).eq]
  · simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Array.bad_real_bound hδ (Grid.node j)

def masks (s c₀ : ℕ) [NeZero s] (H : Channel) (j : Slots m ν M) : G (Fin 4) s ℤ :=
  Array.mask s c₀ H j.1 (Grid.node j.2)

def atEnd (q c₀ : ℕ) (a : ℝ) (g : GG p s) (H : Channel) (j : Slots m ν M) :=
  sectionAt q a (g * Graph.map (Int.castRingHom _) (masks s c₀ H j))

theorem packets_zero (g : GG p s) (H : Channel) :
    packets (m:=m) (ν:=ν) (M:=M) q c₀ a g H 0 = atEnd q c₀ a g H := by
  funext j
  have he : Int.castRingHom (Wp p s) ∘ (Array.node (R:=ℤ) (Grid.node j.2)) =
      Grid.atNode 0 j.2 := by
    funext i
    simp [Array.node,Grid.atNode,Grid.node]
  simp only [packets,Grid.packets,atEnd,masks,Array.mask,map_graph,he]

/-- The two halves, wrap seam and central shift are all on the same ordered list. -/
theorem sends (f : R →+* ZMod p) (h : ∀ i, Fit (Fin 4) s (E i) q (m i) ν a ω)
    (hp : ∀ i, m i ≤ p) (hq : W₀ (Fin 4) s ≤ q) (hδ : 3 ≤ δ*(M+1))
    (g : GG p s) {H : Channel} (hD : ∀ i r, (H.R i).degreeOf r ≤ E (axis i r))
    {z : Fin 4 → Wp p s} {c : Wp p s} (hc : Array.MappedSeam s c₀ m M H z c)
    {A C : Fin 4 → Axis.Op R}
    (hz : ∀ i, f (A i).num = f (A i).den * W.base (z i))
    (hz' : ∀ i, f (C i).num = f (C i).den * W.base (-z i))
    (hb : ∀ i, (A i).width ≤ ε * ν) (hb' : ∀ i, (C i).width ≤ ε * ν) :
    Sends f (atEnd q c₀ a g H) (atEnd q c₀ a (g*tau (c₀*c)) H)
      (mat m ν M A C) (2*Grid.rate (Fin 4) s a ω ε + δ) := by
  have h₁ := half_sends (c₀:=c₀) (M:=M) f h hp hq g H hD
    (x:=0) (y:=z) (A:=A) (by simpa only [Pi.zero_apply,sub_zero] using hz) hb
  have h₂ := seam_sends (q:=q) (a:=a) (ν:=ν) f hδ g hc
  have h₃ := half_sends (c₀:=c₀) (M:=M) f h hp hq (g*tau (c₀*c)) H hD
    (x:=z) (y:=0) (A:=C) (by simpa only [Pi.zero_apply,zero_sub] using hz') hb'
  rw [packets_zero] at h₁ h₃
  rw [two_mul,add_right_comm]
  exact (h₁.trans h₂).trans h₃

end Singmaster.Growing.Transport.Relay
