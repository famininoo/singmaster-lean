import Growing07.Transport.Shell

/-!
# Putting a central move on the common output alphabet

`Jacket` takes any graph matrix over R and returns the associated
transport between repeated copies of the output alphabet. It does
not contain the shared prefix; that prefix is accounted for separately.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ I D E A U R S : Type} [Fintype σ] [CommRing R] [IsDomain R] [CommRing S]
  {s b : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype A] [Fintype U] {L : I → ℕ}
  {h h' k r r' t : ℝ}

structure Jacket (R : Type) [CommRing R] (P : Profile σ s) (y : U → G σ s ℤ)
    (x : D → G σ s ℤ) (h r : ℝ) where
  run : Matrix D D R → Matrix U U R
  design : ∀ {M k}, Design M k → Design (run M) (h+k+h)
  sends : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
    (g : Wig σ s p) (z : W p s (ZMod p)) (M : Matrix D D R) (t : ℝ),
    (∀ v : Wig σ s p, Sends f (P.view v x) (P.view (v*tau z) x) M t) →
    Sends f (P.view g y) (P.view (g*tau z) y) (run M) (r+t+r)

namespace Jacket
variable {x x' : D → G σ s ℤ} {y y₀ : U → G σ s ℤ}
  (c : Jacket R P y x h r) (u : Jacket R P y x' h' r')

def Simulates (ℓ b : ℕ) : Prop :=
  ∀ (S : Type) [CommRing S] (f : R →+* S), (ℓ:S)^b = 0 →
    ∀ {N M}, Models f N M → Models f (u.run N) (c.run M)

def layout {A B : Matrix U U R} (e : Works P y₀ y A k t) (d : Works P y y₀ B k t) :
    Jacket R P y₀ x (k+h) (t+r) where
  run M := B*(c.run M*A)
  design := by
    intro M l hm
    have hg := (e.toDesign.trans (c.design hm)).trans d.toDesign
    rwa [show k+(h+l+h)+k=k+h+l+(k+h) by ring] at hg
  sends := by
    filter_upwards [e.sends,d.sends,c.sends] with p ha hb hc
    intro _ f g z M l hm
    have hg := ((ha f g).trans (hc f g z M l hm)).trans (hb f (g*tau z))
    rwa [show t+(r+l+r)+t=t+r+l+(t+r) by ring] at hg

theorem layout_simulates {ℓ : ℕ} (hu : c.Simulates u ℓ b)
    {A B : Matrix U U R} (e : Works P y₀ y A k t) (d : Works P y y₀ B k t) :
    (c.layout e d).Simulates (u.layout e d) ℓ b := by
  intro S _ f hf N M hm
  exact ((Models.exact' (A:=A) (C:=A) rfl).trans (hu S f hf hm)).trans
    (Models.exact' (A:=B) (C:=B) rfl)

omit [IsDomain R] in
theorem Simulates.model {ℓ : ℕ} {c : Jacket R P y x h r} {u : Jacket R P y x' h' r'}
    (hu : c.Simulates u ℓ b) {f : R →+* S} (hf : (ℓ:S)^b = 0)
    {N M : Matrix D D R} (hm : Models f N M) : Models f (u.run N) (c.run M) :=
  hu S f hf hm

end Jacket
namespace Shell
variable {y : Deck E D A → G σ s ℤ} {a a' : E → A → G σ s ℤ}
  {x x' : D → G σ s ℤ}

def jacket (c : Shell R P y a x h r) : Jacket R P y x h r :=
  ⟨c.run, fun hm => c.design hm,c.sends⟩

theorem CopiesTo.simulates {ℓ : ℕ} {c : Shell R P y a x h r} {u : Shell R P y a' x' h' r'}
    (hu : c.CopiesTo u ℓ b) : c.jacket.Simulates u.jacket ℓ b := by
  intro S _ f hf N M hm
  exact c.models hu hf hm

end Shell

structure Encloses (R : Type) [CommRing R] (P : Profile σ s) (y : U → G σ s ℤ)
    (L : I → ℕ) (b : ℕ) (x : D → G σ s ℤ) (u : I → D → G σ s ℤ) (h : ℝ × ℝ) (r : ℝ) where
  actual : Jacket R P y x h.1 r
  proxy : ∀ i, Jacket R P y (u i) h.2 r
  sim : ∀ i, actual.Simulates (proxy i) (L i) b

theorem enclose {v : ℝ × ℝ} {x : D → G σ s ℤ} {u : I → D → G σ s ℤ}
    {a : E → A → G σ s ℤ} {a' : I → E → A → G σ s ℤ}
    {y₀ y : Deck E D A → G σ s ℤ} {B C : Matrix (Deck E D A) (Deck E D A) R}
    (e : Works P y₀ y B k t) (d : Works P y y₀ C k t)
    (h₀ : Both R P L b y (attach a x) (fun _ => y) (fun i => attach (a' i) (u i)) v r) :
    Nonempty (Encloses R P y₀ L b x u ((k,k)+v) (t+r)) := by
  obtain ⟨c,hu⟩ := Shell.of_both h₀
  choose j hj using hu
  exact ⟨⟨c.jacket.layout e d,fun i => (j i).jacket.layout e d,
    fun i => Jacket.layout_simulates _ _ (hj i).simulates e d⟩⟩

end Singmaster.Growing.Transport
