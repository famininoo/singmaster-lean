import Growing07.CutReceipt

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
variable {Y : Type} [Fintype B] [Nonempty B] [DecidableEq B]
  [Fintype α] [Fintype A] [Fintype D] [Fintype T] [Fintype U]
  [Fintype Y] [Fintype H]

local notation "n₀" => (Fintype.card I:ℝ)
local notation "d₀" => (Fintype.card (D × B):ℝ)
local notation "RR" => (I → A) → Matrix ((I → B) × (T × H)) ((I → V) × R) K

/-- Release a complete residue-side test from a decoder, two families of
transport matrices, and uniform quantitative bounds. -/
theorem issue
    {g : D → A} {f : D → α} {v : J → Poly σ K} {p q : R → Poly σ K}
    {z : T → σ → K} {z' : U → σ → K} {ord : H → Ord σ} {ord' : Y → Ord σ}
    {F : I → α → Matrix V B K} {G : RR}
    {N : T → I → D → Matrix V B K} {N' : U → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {W' : U → I → Matrix D D K}
    {π : Matrix B V K} {L : Matrix (T × H) J K}
    {l k β X e d logC : ℝ} {b a : ℕ}
    (hB : Nat.card (I → B) ≤ a^b)
    (hV : size (I → V) ≤ size (I → B) + n₀ * logC)
    (hπ : ∀ i x, π * F i x = 1)
    (low : Lower ord) (hl : Lower.Dual z ord v L)
    (test : Test g v p G z ord β N π L)
    (aux : Test g v q G z' ord' β N' π 0)
    (h : ∀ i, SplitLeak (d₀*exp (-l)) (d₀*exp (-k)) (F i ∘ f) (fun t => N t i) (fun t => W t i))
    (h' : ∀ i, SplitLeak (d₀*exp (-l)) (d₀*exp (-k)) (F i ∘ f) (fun t => N' t i) (fun t => W' t i))
    {S Z : Finset (Ord σ)} (hf : ∀ j k, (v j * v k).support ⊆ S)
    (hb : ∀ j r, (v j * p r).support ⊆ S)
    (hb' : ∀ j r, (v j * q r).support ⊆ S)
    (hh : ∀ m u, u ≤ ord m → u ∈ Z) (hh' : ∀ m u, u ≤ ord' m → u ∈ Z)
    (hc : Loss n₀ β l k X e)
    (hs : (S.card:ℝ) ≤ exp (n₀+d))
    (ht : (Fintype.card T:ℝ) * Z.card ≤ exp (n₀+d+920*X))
    (ht' : (Fintype.card U:ℝ) * Z.card ≤ exp (n₀+d+920*X)) :
    Nonempty (Price.Packet b a n₀ X e d logC
      (Price.stack (B:=T × H) (ordinary g v q z' ord' f W') 0)
      (Price.stack (A:=U × Y) 0 (ordinary g v p z ord f W))
      (Price.idealZero (U × Y) (place f) (place g) (bundle W) ord (rectJets v z ord))) := by
  refine ⟨{
    B := I → B
    V := I → V
    hB := hB
    hV := hV
    f := input F
    g := output G
    mask := place f
    E₁ := _
    E₂ := _
    h₁ := left_error g v q G z' ord' f W' F π hπ (T × H)
    h₂ := right_error g v p z ord f W G F π hπ (U × Y) low hl
    h₃ := ?_
    h₄ := ?_
  }⟩
  · exact receipt _ (left_covers (T × H) g v q G z' ord') aux h' hf hb' hh' hc hs ht'
  · exact receipt _ (right_covers (U × Y) g v p G z ord) test h hf hb hh hc hs ht

end Singmaster.Growing.Cuts
