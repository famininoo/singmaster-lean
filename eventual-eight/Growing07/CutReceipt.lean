import Growing07.CutRows
import Growing07.CutCaps
import Growing07.Price.Packet

/-! A single receipt for both ordinary and difference probes. The
projection is used only in testing; neither piece of the leak is
assumed to lie in its kernel. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

open OAI.NumberTheory.Transcendence.Tensor
variable {σ K I T D V B J A R O C : Type} [Field K]
variable {α H U : Type}
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

open Real (exp)
open Singmaster.Growing.Transport

variable [Fintype B] [Fintype α] [Fintype A] [Fintype D] [Fintype T]
  [Fintype O] [Fintype C] [Fintype H]

def Test (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
    (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (z : T → σ → K) (ord : H → Ord σ) (β : ℝ) (N : T → I → D → Matrix V B K)
    (π : Matrix B V K) (L : Matrix O J K) : Prop :=
  ∀ t m, ∀ a ≤ ord m, ∀ (y : I → D) (S : Finset I), (S.card:ℝ) ≤ β*Fintype.card I →
    ∀ u : I → V → K, (∀ i ∉ S, u i ∈ (N t i (y i)).mulVecLin.range) →
      G (g ∘ y) *ᵥ wired u (fun r => jet (z t) a (p r)) =
        wired (fun i => π *ᵥ u i) (L *ᵥ fun j => jet (z t) a (v j))

def Covers (P : Board σ K I T D V B J A R O C) (ord : H → Ord σ) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∃ m, ord m = h

omit [Fintype A] [Fintype D] [Fintype T] [Fintype O] [Fintype H]
  [Fintype V] [Fintype B] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] in
theorem right_covers (U : Type) (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
    (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (z : T → σ → K) (ord : H → Ord σ) :
    Covers (rightBoard g v p G z ord U) ord := by
  rintro (_|(_|⟨t,m⟩)) t' h he <;> simp only [rightBoard,Option.some.injEq,Prod.mk.injEq,
    reduceCtorEq] at he
  exact ⟨m,he.2⟩

omit [Fintype A] [Fintype D] [Fintype T] [Fintype O] [Fintype H]
  [Fintype V] [Fintype B] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] in
theorem left_covers (U : Type) (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
    (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (z : T → σ → K) (ord : H → Ord σ) :
    Covers (leftBoard g v p G z ord U) ord := by
  rintro (_|(⟨t,m⟩|_)) t' h he <;> simp only [leftBoard,Option.some.injEq,Prod.mk.injEq,
    reduceCtorEq] at he
  exact ⟨m,he.2⟩

local notation "n₀" => (Fintype.card I:ℝ)
local notation "d₀" => (Fintype.card (D × B):ℝ)

omit [Fintype H] in
theorem receipt (P : Board σ K I T D V B J A R O C)
    {F : I → α → Matrix V B K} {f : D → α} {N : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β X e d : ℝ}
    {π : Matrix B V K} {L : Matrix O J K} {ord : H → Ord σ}
    (hp : Covers P ord)
    (test : Test P.dst P.v P.last P.read P.z ord β N π L)
    (h : ∀ i, SplitLeak (d₀*exp (-l)) (d₀*exp (-k)) (F i ∘ f) (fun t => N t i) (fun t => W t i))
    {S Y : Finset (Ord σ)} (hf : ∀ j k, (P.v j * P.v k).support ⊆ S)
    (hb : ∀ j r, (P.v j * P.last r).support ⊆ S)
    (hh : ∀ m u, u ≤ ord m → u ∈ Y)
    (hc : Loss n₀ β l k X e)
    (hs : (S.card:ℝ) ≤ exp (n₀+d))
    (ht : (Fintype.card T:ℝ) * Y.card ≤ exp (n₀+d+920*X)) :
    Price.BoardCaps (I → V) (I → α) n₀ X e d
      ((P.augment π L).image (gate (fun i => F i ∘ f) W)) := by
  have hz : P.Reads β N π L := by
    intro c t a ha y u hu
    obtain ⟨m,rfl⟩ := hp c t a ha
    exact test t m u hu y
  apply (P.augment π L).cost (hz.kills W) h (S:=S) (H:=Y)
    (fun j => hf _ _) _ _ hc hs ht
  · rintro ⟨j,r|r⟩
    · exact hb j r
    · exact hf j r
  · intro c t a ha u hu
    obtain ⟨m,rfl⟩ := hp c t a ha
    exact hh m u hu

end Singmaster.Growing.Cuts
