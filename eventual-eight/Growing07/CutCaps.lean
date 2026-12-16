import Growing07.CutLayout
import Growing07.Price.Caps

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

open Real

/-- Uniform slack at the horizontal cut. The 920 also covers the full
number of distinct simulation primes. -/
structure Loss (n β l k X e : ℝ) : Prop where
  pos : 0 ≤ l
  pos' : 0 ≤ k
  shared : 2*e*X ≤ β*n/2*l
  single : 2*e*X + 920*X ≤ β*n/2*k
  pattern : 3*n ≤ e*X

theorem loss {β u₀ κ B n : ℝ}
    (hβ : 0 < β) (hu : 0 < u₀) (hle : β*u₀ ≤ 4)
    (hk : 10000 ≤ β*κ) (hb : 0 ≤ B) (hn : 0 ≤ n) (hg : 3 ≤ β*u₀/4*B) :
    Loss n β (u₀*B) (κ*B) (n*B) (β*u₀/4) := by
  have hk' : 0 ≤ κ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ β*κ) hβ
  refine ⟨by positivity,by positivity,by linarith,?_,?_⟩
  · have he : 2*(β*u₀/4)+920 ≤ β*κ/2 := by linarith
    linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hn hb)]
  · linarith only [mul_le_mul_of_nonneg_right hg hn]

def size (X : Type) : ℝ := log (Nat.card X)

theorem count_size (X : Type) [Fintype X] :
    (Fintype.card X:ℝ) ≤ exp (size X) := by
  rw [size,Nat.card_eq_fintype_card]
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card X)).eq_or_lt with h|h
  · exact h ▸ (exp_pos _).le
  rw [exp_log h]

theorem count_pow (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] :
    (Fintype.card D:ℝ) ^ Fintype.card I ≤ exp (size (I → D)) := by
  simpa only [Fintype.card_fun,Nat.cast_pow] using count_size (I → D)

theorem pairs {I D B : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype B] :
    (Fintype.card (D × B):ℝ)^Fintype.card I ≤ exp (size (I → D)+size (I → B)) := by
  rw [Fintype.card_prod,Nat.cast_mul,mul_pow,exp_add]
  exact mul_le_mul (count_pow I D) (count_pow I B) (by positivity) (by positivity)

theorem factors {I : Type} [Fintype I] {d e X β l k z : ℝ}
    (h : Loss (Fintype.card I) β l k X e) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ exp z) :
    (3:ℝ)^Fintype.card I * (s * exp (Fintype.card I+d-2*e*X)) ≤ exp (z+d-e*X) := by
  have ha : (3:ℝ)^Fintype.card I ≤ exp (Fintype.card I*2) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  refine le_trans (mul_le_mul ha (mul_le_mul_of_nonneg_right hs' (exp_pos _).le)
    (mul_nonneg hs (exp_pos _).le) (exp_pos _).le) ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [h.pattern]

theorem column {A V I : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype V]
    {s d : ℝ} (hs : 0 ≤ s) (h : s ≤ exp (Fintype.card I+d)) :
    (Fintype.card A:ℝ)^Fintype.card I * ((Fintype.card V:ℝ)^Fintype.card I * s) ≤
      exp (size (I → A)+size (I → V)+Fintype.card I+d) := by
  rw [add_assoc _ (Fintype.card I:ℝ),add_assoc,exp_add,exp_add (size _)]
  exact mul_le_mul (count_pow I A) (mul_le_mul (count_pow I V) h hs (exp_pos _).le)
    (by positivity) (exp_pos _).le

open Singmaster.Growing.Transport
variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]
variable [Fintype D] [Fintype B] [Fintype J] [Fintype A] [Fintype O] [Fintype C]
namespace Board
variable (P : Board σ K I T D V B J A R O C)
local notation "L₀" => Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)

variable {α : Type} [Fintype α] [Fintype T]
local notation "n₀" => (Fintype.card I:ℝ)
local notation "d₀" => (Fintype.card (D × B):ℝ)
local notation "c₀" => Price.cutCaps (size (I → α)) (size (I → A)) (size (I → D))

theorem cost {L : I → α → Matrix V B K} {f : D → α} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β X e d : ℝ}
    (kill : P.Kills β (target G W))
    (h : ∀ i, SplitLeak (d₀*exp (-l)) (d₀*exp (-k)) (L i ∘ f) (fun t => G t i) (fun t => W t i))
    {S H : Finset (Ord σ)} (hf : ∀ j, (P.front j).support ⊆ S)
    (hb : ∀ j, (P.back j).support ⊆ S) (hh : P.OrderBound H)
    (hc : Loss n₀ β l k X e)
    (hs : (S.card:ℝ) ≤ exp (n₀+d))
    (ht : (Fintype.card T:ℝ) * H.card ≤ exp (n₀+d+920*X)) :
    ∀ j, Price.CutRank L₀ (P.image (gate (fun i => L i ∘ f) W)) j
      (c₀ d (size (I → B)) (size (I → V)) n₀ X e j) := by
  apply P.cuts kill h hf hb hh hc.pos hc.pos' (exp_pos (n₀+d-2*e*X)).le
  · refine le_trans (mul_le_mul_of_nonneg_left hs (exp_pos _).le) ?_
    rw [←exp_add,exp_le_exp]
    linarith only [hc.shared]
  · rw [mul_left_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le) ?_
    rw [←exp_add,exp_le_exp]
    linarith only [hc.single]
  · exact count_pow I B
  · exact factors hc (by positivity) pairs
  · exact column (A:=A) (V:=V) (Nat.cast_nonneg _) hs
  · rw [show c₀ d (size (I → B)) (size (I → V)) n₀ X e 3 =
        size (I → α)+size (I → A)+n₀+d from rfl,
      add_comm (size (I → α)) (size (I → A))]
    exact column (A:=A) (V:=α) (Nat.cast_nonneg _) hs

end Board

end Singmaster.Growing.Cuts
