import Growing07.Transport.Both

/-!
# Reusable matrix shells for a central graph displacement

The shell is fixed over R before reduction. If the graph rides at every
left translate with central displacement c, this gives a ride on the buffer
with exactly c, not merely an integer surrogate for c. Congruences and
height estimates are insensitive to the repetition count.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ I D E A R S : Type} [Fintype σ] [CommRing R] [IsDomain R] [CommRing S]
  {s b : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype A] {L : I → ℕ}
  {h k r t : ℝ}

abbrev Deck (E D A : Type) := (E × D) × A
def attach (a : E → A → G σ s ℤ) (x : D → G σ s ℤ) (j : Deck E D A) :=
  a j.1.1 j.2 * x j.1.2

structure Shell (R : Type) [CommRing R] (P : Profile σ s)
    (y : Deck E D A → G σ s ℤ) (a : E → A → G σ s ℤ) (x : D → G σ s ℤ)
    (h r : ℝ) where
  go : Matrix (Deck E D A) (Deck E D A) R
  back : Matrix (Deck E D A) (Deck E D A) R
  outward : Works P y (attach a x) go h r
  inward : Works P (attach a x) y back h r

namespace Shell
variable {y : Deck E D A → G σ s ℤ} {a : E → A → G σ s ℤ} {x : D → G σ s ℤ}
  (c : Shell R P y a x h r)

def replicate (E A : Type) (M : Matrix D D R) : Matrix (Deck E D A) (Deck E D A) R :=
  Matrix.blockDiagonal (fun _ : A => firstBlock (fun _ : E => M))
def run (M : Matrix D D R) := c.back * (replicate E A M * c.go)

theorem design {M : Matrix D D R} (hm : Design M k) :
    Design (c.run M) (h + k + h) :=
  (c.outward.toDesign.trans (Design.block fun _ => Design.first fun _ => hm)).trans c.inward.toDesign

variable {a' : E → A → G σ s ℤ} {x' : D → G σ s ℤ} {h' r' : ℝ}

def CopiesTo (u : Shell R P y a' x' h' r') (ℓ b : ℕ) :=
  Copies ℓ b u.go c.go ∧ Copies ℓ b u.back c.back

omit [IsDomain R] in
theorem models {u : Shell R P y a' x' h' r'} {ℓ : ℕ} (hu : c.CopiesTo u ℓ b)
    {f : R →+* S} (hf : (ℓ:S)^b = 0) {M N : Matrix D D R}
    (hm : Models f N M) : Models f (u.run N) (c.run M) :=
  ((Models.exact' (hu.1 S f hf)).trans (hm.first_copies.copies)).trans
    (Models.exact' (hu.2 S f hf))

variable {p : ℕ} [Fact p.Prime]

omit [IsDomain R] in
theorem replicate_sends {f : R →+* ZMod p} {g : Wig σ s p} {z : W p s (ZMod p)}
    {M : Matrix D D R}
    (hm : ∀ g : Wig σ s p, Sends f (P.view g x) (P.view (g*tau z) x) M t) :
    Sends f (P.view g (attach a x)) (P.view (g*tau z) (attach a x)) (replicate E A M) t := by
  apply Sends.block
  intro i
  apply Sends.first
  intro j
  have he (u : Wig σ s p) :
      (fun d => P.view u (attach a x) ((j,d),i)) = P.view (u * castMask p (a j i)) x := by
    funext d
    simp only [Profile.view,attach,map_mul,mul_assoc]
  rw [he,he,mul_assoc g,(tau_commute z _).eq,← mul_assoc]
  exact hm _

omit [IsDomain R] in
theorem sends :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : W p s (ZMod p)) (M : Matrix D D R) (t : ℝ),
      (∀ v : Wig σ s p, Sends f (P.view v x) (P.view (v*tau z) x) M t) →
      Sends f (P.view g y) (P.view (g*tau z) y) (c.run M) (r+t+r) := by
  filter_upwards [c.outward.sends,c.inward.sends] with p h₀ h₁
  intro _ f g z M t hm
  exact ((h₀ f g).trans (replicate_sends (a:=a) (g:=g) hm)).trans (h₁ f (g*tau z))

omit [IsDomain R] in
theorem of_both {v : ℝ × ℝ} {a' : I → E → A → G σ s ℤ} {x' : I → D → G σ s ℤ}
    (h₀ : Both R P L b y (attach a x) (fun _ => y) (fun i => attach (a' i) (x' i)) v r) :
    ∃ c : Shell R P y a x v.1 r, ∀ i, ∃ u : Shell R P y (a' i) (x' i) v.2 r,
      c.CopiesTo u (L i) b := by
  obtain ⟨M,hm,hm'⟩ := h₀.outward
  obtain ⟨N,hn,hn'⟩ := h₀.inward
  refine ⟨⟨M,N,hm,hn⟩,fun i => ?_⟩
  obtain ⟨M',hp,hp'⟩ := hm' i
  obtain ⟨N',hq,hq'⟩ := hn' i
  exact ⟨⟨M',N',hp,hq⟩,hp',hq'⟩

end Shell

namespace Window
variable [DecidableEq σ] [CharZero R] {w : Window P} {T Y Z : ℝ} {K : ℕ}
  {x : D → G σ s ℤ} {u : I → D → G σ s ℤ} {v : ℝ × ℝ}

def buffer (w : Window P) (a : Deck E D w.Pad) := a.2.2.val
def outside (w : Window P) (f : E → Level σ s Z) (j : E) (a : w.Pad) :=
  a.2.val * (f j).val
def inside (w : Window P) (f : E → Level σ s Z) (ℓ : ℕ) (j : E) (a : w.Pad) :=
  a.2.val * w.rep ℓ (f j).val

theorem shells (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z) (hx : Masks s L x u Y K)
    {f₀ : E → Level σ s T} {f : E → Level σ s Z} (hf : EvenFibers f)
    (p : (w.route R L).ride (box ∘ f₀) (box ∘ f) v r) :
    ∃ c : Shell R P w.buffer (w.outside f) x (w.arm v).1 (w.toll T Y Z r),
      ∀ i, ∃ a : Shell R P w.buffer (w.inside f (L i)) (u i) (w.arm v).2 (w.toll T Y Z r),
        c.CopiesTo a (L i) w.b := by
  refine Shell.of_both (a':=fun i => w.inside f (L i)) (x':=u) ?_
  have h₀ : w.reach f x = attach (w.outside f) x := by
    funext j
    exact (mul_assoc ..).symm
  have h₁ : w.reachAux L f u = fun i => attach (w.inside f (L i)) (u i) := by
    funext i j
    exact (mul_assoc ..).symm
  rw [← h₀, ← h₁]
  exact embark hr ht ht' hs hy hy' hx hf p

end Window
end Singmaster.Growing.Transport
