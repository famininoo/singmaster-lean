import Growing07.CutPlane

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

open Singmaster.Growing.Transport OAI.NumberTheory.ABC.Transport
open Real (exp)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype D] [Fintype B] [Fintype V]

def target (L : T → I → D → Matrix V B K) (W : T → I → Matrix D D K) : Gates K I T D V B :=
  fun t i => .of fun u x => W t i u.1 x.1 * L t i u.1 u.2 x.2

theorem common_rank {X Y : Type} [Fintype Y] (f : T → Matrix X Y K)
    (U : Submodule K (Y → K)) {r : ℝ} (h : (Module.finrank K ((Y → K) ⧸ U):ℝ) ≤ r)
    (hf : ∀ t, U ≤ LinearMap.ker (f t).mulVecLin) :
    LowRank r (Matrix.of fun (v : T × X) y => f v.1 v.2 y) := by
  let M := Matrix.of fun (v : T × X) y => f v.1 v.2 y
  have hu : U ≤ LinearMap.ker M.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext v
    exact congrFun (LinearMap.mem_ker.mp (hf v.1 hz)) v.2
  have hs := Submodule.finrank_mono hu
  have he := Submodule.finrank_quotient_add_finrank U
  have hn := M.mulVecLin.finrank_range_add_finrank_ker
  apply le_trans _ h
  change (Module.finrank K M.mulVecLin.range:ℝ) ≤ _
  exact Nat.cast_le.mpr (by omega)

omit [Fintype V] in
theorem parts {F : I → D → Matrix V B K} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {r s : ℝ}
    (h : ∀ i, SplitLeak r s (F i) (fun t => G t i) (fun t => W t i)) :
    ∃ L : Fin 3 → Gates K I T D V B, L 0 = target G W ∧
      (∀ t i, gate F W t i = ∑ j, L j t i) ∧
      (∀ i, LowRank r (Board.whole (L 1) i)) ∧
      ∀ t i, LowRank s (L 2 t i) := by
  unfold SplitLeak at h
  choose U hU hP using h
  choose A M ha hk hm using hP
  let L : Fin 3 → Gates K I T D V B :=
    ![target G W, fun t i => A i t, fun t i => M i t]
  refine ⟨L,rfl,?_,fun i => common_rank (A i) (U i) (hU i) (hk i),fun t i => hm i t⟩
  intro t i
  rw [Fin.sum_univ_three]
  change _ = target G W t i + A i t + M i t
  rw [add_assoc,←ha]
  ext y x
  simp only [gate,target,discrepancy,Matrix.of_apply,Matrix.add_apply]
  ring

variable [Fintype I] [DecidableEq I] [Fintype R]

def pattern (L : Fin 3 → Gates K I T D V B) (u : I → Fin 3) : Gates K I T D V B :=
  fun t i => L (u i) t i

def hits (u : I → Fin 3) (j : Fin 3) : ℕ := (Finset.univ.filter (fun i => u i = j)).card
def misses (u : I → Fin 3) := Finset.univ.filter fun i => u i ≠ 0

omit [DecidableEq I] in
theorem miss_le (u : I → Fin 3) : (misses u).card ≤ hits u 1 + hits u 2 := by
  unfold misses hits
  have he : (Finset.univ.filter fun i => u i ≠ 0) =
      Finset.univ.filter fun i => u i = 1 ∨ u i = 2 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    omega
  rw [he,Finset.filter_or]
  exact Finset.card_union_le _ _

def value (r l : ℝ) (u : I → Fin 3) (c : Fin 3) (i : I) : ℝ :=
  r * (if u i = c then exp (-l) else 1)

omit [DecidableEq I] in
theorem total_value (r l : ℝ) (u : I → Fin 3) (c : Fin 3) :
    (∏ i, value r l u c i) = r^(Fintype.card I) * exp (-(hits u c:ℝ)*l) := by
  unfold value
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    ← Finset.prod_filter (fun i => u i = c) (fun _ => exp (-l)),Finset.prod_const,
    ← Real.exp_nat_mul]
  unfold hits
  ring_nf

namespace Board

variable (P : Board σ K I T D V B J A R O C)

def Kills (β : ℝ) (G : Gates K I T D V B) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∀ (y : I → D) (w : I → D × B)
    (S : Finset I), (S.card:ℝ) ≤ β*Fintype.card I →
    ∀ v : I → V → K, (∀ i ∉ S, v i = block G t y w i) →
      ∀ h' ≤ h, P.read (P.dst ∘ y) *ᵥ wired v (fun r => jet (P.z t) h' (P.last r)) = 0

omit [Fintype D] [Fintype B] in
theorem Kills.zero {P : Board σ K I T D V B J A R O C}
    {β : ℝ} {L : Fin 3 → Gates K I T D V B} (h : P.Kills β (L 0))
    {u : I → Fin 3} (hu : ((misses u).card:ℝ) ≤ β*Fintype.card I) :
    P.plane (pattern L u) = 0 := by
  ext r x
  simp only [plane,Matrix.of_apply,Matrix.zero_apply]
  cases e : P.route r.1 with
  | none => rfl
  | some th =>
    obtain ⟨t,h'⟩ := th
    by_cases he : r.2.2.1 = P.dst ∘ r.2.1
    · simp only [he]
      have hb := h _ _ _ e r.2.1 x.1 _ hu (block (pattern L u) t r.2.1 x.1) ?_
      · exact congrFun (P.run_zero hb x.2.1 x.2.2 r.2.2.2.1) _
      intro i hi
      have hz : u i = 0 := by simpa [misses] using hi
      funext v
      simp only [block,pattern,hz]
    · simp [he]

variable [Fintype J] [Fintype T] [Finite A] [Finite O] [Finite C]
local notation "L₀" => (Fintype.card (D × B):ℝ)

theorem Kills.plane_rank {P : Board σ K I T D V B J A R O C}
    {F : I → D → Matrix V B K} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β q : ℝ}
    (kill : P.Kills β (target G W))
    (h : ∀ i, SplitLeak (L₀*exp (-l)) (L₀*exp (-k)) (F i) (fun t => G t i) (fun t => W t i))
    {S H : Finset (Ord σ)} (hs : ∀ j, (P.front j).support ⊆ S) (hh : P.OrderBound H)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (h₁ : exp (-(β*Fintype.card I/2)*l) * S.card ≤ q)
    (h₂ : Fintype.card T*(exp (-(β*Fintype.card I/2)*k) * H.card) ≤ q) :
    LowRank ((3:ℝ)^Fintype.card I * (L₀^Fintype.card I * q)) (P.plane (gate F W)) := by
  obtain ⟨L,hL,hN,hc,hr⟩ := parts h
  have he (u : I → Fin 3) :
      LowRank (L₀^Fintype.card I*q) (P.plane (pattern L u)) := by
    by_cases hu : ((misses u).card:ℝ) ≤ β*Fintype.card I
    · rw [Kills.zero (hL.symm ▸ kill) hu]
      exact LowRank.zero.mono (by positivity)
    have hu' : β*Fintype.card I < (hits u 1:ℝ)+hits u 2 := by
      exact (not_le.mp hu).trans_le (by exact_mod_cast miss_le u)
    rcases le_total (β*Fintype.card I/2) (hits u 1) with hi|hi
    · have hi' : ∀ i, LowRank (value L₀ l u 1 i) (whole (pattern L u) i) := by
        intro i
        by_cases e : u i = 1
        · have eq : whole (pattern L u) i = whole (L 1) i := by
            ext; simp only [whole,pattern,of_apply,e]
          rw [eq,value,ite_eq_left e]
          exact hc i
        rw [value,ite_eq_right e,mul_one]
        exact Nat.cast_le.mpr (rank_le_card_width _)
      refine (P.rank_all hs hi').mono ?_
      rw [total_value,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi) hl))
        (Nat.cast_nonneg _)).trans h₁) (by positivity)
    · have hi' : ∀ t i, LowRank (value L₀ k u 2 i) (pattern L u t i) := by
        intro t i
        by_cases e : u i = 2
        · rw [pattern,e,value,ite_eq_left e]
          exact hr t i
        rw [value,ite_eq_right e,mul_one]
        exact Nat.cast_le.mpr (rank_le_card_width _)
      refine (P.rank_each hh hi').mono ?_
      rw [total_value,mul_assoc (_^_),mul_left_comm (Fintype.card T:ℝ)]
      have hv : β*Fintype.card I/2 ≤ hits u 2 := by linarith
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h₂) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) hk))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [P.plane_sum hN]
  have ht := LowRank.sum he
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] using! ht

end Board
end Singmaster.Growing.Cuts
