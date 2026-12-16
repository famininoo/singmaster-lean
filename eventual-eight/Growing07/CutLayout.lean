import Growing07.CutTri
import Growing07.CutSides
import Growing07.Price.Act
import Growing07.Price.Cuts

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]
variable [Fintype D] [Fintype B] [Fintype J] [Fintype A] [Fintype O] [Fintype C]
namespace Board
variable (P : Board σ K I T D V B J A R O C)
local notation "L₀" => Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)

theorem cut1 (N : Gates K I T D V B) {r : ℝ}
    (hr : LowRank (Real.exp r) (P.plane N)) : Price.CutRank L₀ (P.image N) 1 r := by
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2.2.1,x.2.1.2.2.2,x.2.2.2.2))
    (fun x => ((fun i => (x.2.1.2.1 i,x.2.1.1 i)),x.2.2.1,x.2.2.2.1))
    ?_ ?_ (B:=P.plane N) (P.image_plane N) hr
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hj : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    exact congrArg₂ Prod.mk hc (congrArg₂ Prod.mk hw (congrArg₂ Prod.mk hd (Prod.ext hj ho)))
  · intro x y h
    have ha : x.2.1.1 = y.2.1.1 := (h .A rfl).2.1.1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    dsimp only
    rw [ha,hx,hj,hk]

theorem cut2 (N : Gates K I T D V B) {r : ℝ}
    (hr : LowRank (Real.exp r) (P.side N)) : Price.CutRank L₀ (P.image N) 2 r := by
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2.2.1,(fun i => (x.2.1.2.1 i,x.2.1.1 i)),x.2.2.1,x.2.2.2.1))
    (fun x => (x.2.1.2.2.2,x.2.2.2.2))
    ?_ ?_ (B:=P.side N) (fun _ => rfl) hr
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have ha : x.2.1.1 = y.2.1.1 := (h .A rfl).2.1.1 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    dsimp only
    rw [hc,hw,hx,ha,hj,hk]
  · intro x y h
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hz : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    exact congrArg₂ Prod.mk hd (Prod.ext hz ho)

theorem cut3 (N : Gates K I T D V B) {r : ℝ}
    (hr : LowRank (Real.exp r) (P.floor N)) : Price.CutRank L₀ (P.image N) 3 r := by
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2.2.1,x.2.1.2.1,x.2.2.1,x.2.2.2.2.1))
    (fun x => (x.2.1.1,x.2.1.2.2.2,x.2.2.2.1,x.2.2.2.2.2))
    ?_ ?_ (B:=P.floor N) (by
      intro x
      simp only [image,floor,of_apply]
      have hp (t h) : P.packet t h x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 =
          P.packet t h x.2.2.1 x.2.2.2.2.1 x.2.2.2.1 := by
        funext u
        simp only [packet,mul_left_comm (P.v x.2.2.2.1) (P.v x.2.2.2.2.1)]
      cases P.route x.1 <;> simp only [run,hp]) hr
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hz : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    dsimp only
    rw [hc,hw,hx,hj,hz]
  · intro x y h
    have ha : x.2.1.1 = y.2.1.1 := (h .A rfl).2.1.1 rfl
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    dsimp only
    rw [ha,hd,hk,ho]

theorem cut0 (N : Gates K I T D V B) {r : ℝ}
    (hr : (Fintype.card B:ℝ)^Fintype.card I ≤ Real.exp r) :
    Price.CutRank L₀ (P.image N) 0 r := by
  let Z : Matrix (C × ((I → D) × (I → D) × (I → A)) ×
      (J × J × J × ((I → B) × O))) (I → B) K :=
    .of fun u b => P.image N (u.1,(b,u.2.1),u.2.2)
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2,x.2.2)) (fun x => x.2.1.1)
    ?_ ?_ (B:=Z) (fun _ => rfl) ?_
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    have hz : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    exact congrArg₂ Prod.mk hc (congrArg₂ Prod.mk
      (Prod.ext hx (Prod.ext hw hd)) (Prod.ext hj (Prod.ext hk (Prod.ext hz ho))))
  · intro x y h
    exact (h .A rfl).2.1.1 rfl
  · apply le_trans (Nat.cast_le.mpr (rank_le_card_width Z))
    simpa only [Fintype.card_fun,Nat.cast_pow] using hr

open Singmaster.Growing.Transport Real
variable {α : Type} [Fintype α] [Fintype T]
local notation "n₀" => Fintype.card I
local notation "d₀" => (Fintype.card (D × B):ℝ)

/-- All four cut bounds, with their scalar prerequisites isolated.
No nondegeneracy or characteristic assumption on the probing field. -/
theorem cuts {L : I → α → Matrix V B K} {f : D → α} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β q : ℝ} {r : Fin 4 → ℝ}
    (kill : P.Kills β (target G W))
    (h : ∀ i, SplitLeak (d₀*exp (-l)) (d₀*exp (-k)) (L i ∘ f) (fun t => G t i) (fun t => W t i))
    {S H : Finset (Ord σ)} (hf : ∀ j, (P.front j).support ⊆ S)
    (hb : ∀ j, (P.back j).support ⊆ S) (hh : P.OrderBound H)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (h₁ : exp (-(β*n₀/2)*l) * S.card ≤ q)
    (h₂ : Fintype.card T*(exp (-(β*n₀/2)*k) * H.card) ≤ q)
    (hr₀ : (Fintype.card B:ℝ)^n₀ ≤ exp (r 0))
    (hr₁ : (3:ℝ)^n₀ * (d₀^n₀ * q) ≤ exp (r 1))
    (hr₂ : (Fintype.card A:ℝ)^n₀ * ((Fintype.card V:ℝ)^n₀ * S.card) ≤ exp (r 2))
    (hr₃ : (Fintype.card A:ℝ)^n₀ * ((Fintype.card α:ℝ)^n₀ * S.card) ≤ exp (r 3)) :
    ∀ j, Price.CutRank L₀ (P.image (gate (fun i => L i ∘ f) W)) j (r j) := by
  intro j
  fin_cases j
  · exact P.cut0 _ hr₀
  · exact P.cut1 _ ((kill.plane_rank h hf hh hl hk hq h₁ h₂).mono hr₁)
  · apply P.cut2
    exact le_trans (Nat.cast_le.mpr (P.side_rank _ hb)) (by push_cast; exact hr₂)
  · apply P.cut3
    exact le_trans (Nat.cast_le.mpr (P.floor_rank L f W hb)) (by push_cast; exact hr₃)

end Board
end Singmaster.Growing.Cuts
