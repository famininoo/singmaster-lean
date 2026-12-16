import Growing07.CutBoard

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]
namespace Board
variable (P : Board σ K I T D V B J A R O C)

theorem run_mem {X Y : Type} (N : Gates K I T D V B) (t : T) (h : Ord σ)
    (d : I → A) (y : I → D) (l : J) (o : (I → B) × O)
    (U : Matrix X (I → D × B) K) (L : Matrix Y (J × J) K)
    (f : (I → V) → X)
    (hU : ∀ v x, U (f v) x = ∏ i, N t i (y i,v i) (x i))
    (hL : ∀ u ≤ h, (fun j => jet (P.z t) u (P.front j)) ∈ rows L) :
    (fun x : Left I D B J =>
      P.run t h d (block N t y x.1) x.2.1 x.2.2 l o) ∈ rows (U ⊗ₖ L) := by
  simp only [run,mulVec,dotProduct,wired,block,front_back,Finset.mul_sum]
  apply rows_sum
  intro v _
  apply rows_sum
  intro ab hab
  have he := rows_kron U L (f v.1) (hL ab.1 (antidiag_le hab).1)
  have hh := rows_mul _ (P.read d o v * jet (P.z t) ab.2 (P.back (l,v.2))) he
  convert hh using 1
  funext x
  rw [hU]
  ring

def whole (N : Gates K I T D V B) (i : I) : Matrix (T × D × V) (D × B) K :=
  .of fun y x => N y.1 i y.2 x

def spanAll (N : Gates K I T D V B) : Matrix (I → T × D × V) (I → D × B) K :=
  piKronecker (whole N)

def spanOne (N : Gates K I T D V B) (t : T) : Matrix (I → D × V) (I → D × B) K :=
  piKronecker (N t)

theorem plane_mem (N : Gates K I T D V B)
    {S : Finset (Ord σ)} (hp : ∀ j, (P.front j).support ⊆ S)
    (r : Right I D B J A O C) :
    (P.plane N).row r ∈ rows (spanAll N ⊗ₖ stock P.front S) := by
  change (fun x => P.plane N r x) ∈ _
  simp only [plane,of_apply]
  cases P.route r.1 with
  | none => exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t,h⟩ := th
    by_cases he : r.2.2.1 = P.dst ∘ r.2.1
    · simp only [ite_eq_left he]
      exact P.run_mem N t h r.2.2.1 r.2.1 r.2.2.2.1 r.2.2.2.2 (spanAll N) (stock P.front S)
        (fun v i => (t,r.2.1 i,v i)) (fun v x => piKronecker_apply _ _ _)
        (fun u _ => stock_mem hp _ _)
    · simp only [ite_eq_right he]
      exact Submodule.zero_mem _

def sheet (N : Gates K I T D V B) (t : T) : Matrix (Right I D B J A O C) (Left I D B J) K :=
  .of fun r x => if (P.route r.1).map Prod.fst = some t then P.plane N r x else 0

variable [Fintype T]

theorem plane_split (N : Gates K I T D V B) : P.plane N = ∑ t, P.sheet N t := by
  ext r x
  rw [Matrix.sum_apply]
  simp only [sheet,of_apply]
  cases h : P.route r.1 with
  | none => simp [plane,h]
  | some th => simp

def bank (t : T) (H : Finset (Ord σ)) : Matrix (↥H) (J × J) K :=
  .of fun i j => jet (P.z t) i.val (P.front j)

def OrderBound (H : Finset (Ord σ)) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∀ u ≤ h, u ∈ H

omit [Fintype T] in
theorem sheet_mem (N : Gates K I T D V B)
    {H : Finset (Ord σ)} (hp : P.OrderBound H) (t : T)
    (r : Right I D B J A O C) :
    (P.sheet N t).row r ∈ rows (spanOne N t ⊗ₖ P.bank t H) := by
  change (fun x => P.sheet N t r x) ∈ _
  simp only [sheet,plane,of_apply]
  cases eh : P.route r.1 with
  | none => simp only [Option.map_none,reduceCtorEq,ite_false];exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t',h⟩ := th
    by_cases he : t' = t
    · subst t'
      simp only [Option.map_some,ite_true]
      by_cases ht : r.2.2.1 = P.dst ∘ r.2.1
      · simp only [ite_eq_left ht]
        exact P.run_mem N t h r.2.2.1 r.2.1 r.2.2.2.1 r.2.2.2.2 (spanOne N t) (P.bank t H)
          (fun v i => (r.2.1 i,v i)) (fun v x => piKronecker_apply _ _ _)
          (fun u hu => row_mem (P.bank t H) ⟨u,hp _ _ _ eh u hu⟩)
      · simp only [ite_eq_right ht]
        exact Submodule.zero_mem _
    · simp only [Option.map_some,Option.some.injEq,ite_eq_right he]
      exact Submodule.zero_mem _

variable [Fintype D] [Fintype B] [Fintype J] [Finite A] [Finite O] [Finite C]

theorem rank_all {N : Gates K I T D V B} {S : Finset (Ord σ)}
    (hs : ∀ j, (P.front j).support ⊆ S)
    {r : I → ℝ} (hr : ∀ i, LowRank (r i) (whole N i)) :
    LowRank ((∏ i, r i)*S.card) (P.plane N) := by
  have h := rank_of_rows (P.plane_mem N hs)
  rw [rank_kronecker] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (LowRank.piKronecker hr)
    (by exact_mod_cast (rank_le_card_height (stock P.front S)).trans_eq (Fintype.card_coe _))
    (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (LowRank.piKronecker hr))

omit [Fintype T] in
theorem rank_one {N : Gates K I T D V B} {H : Finset (Ord σ)}
    (h : P.OrderBound H) {t : T} {r : I → ℝ} (hr : ∀ i, LowRank (r i) (N t i)) :
    LowRank ((∏ i, r i)*H.card) (P.sheet N t) := by
  have hc := rank_of_rows (P.sheet_mem N h t)
  rw [rank_kronecker] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (LowRank.piKronecker hr)
    (by exact_mod_cast (rank_le_card_height (P.bank t H)).trans_eq (Fintype.card_coe _))
    (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (LowRank.piKronecker hr))

theorem rank_each {N : Gates K I T D V B} {H : Finset (Ord σ)}
    (h : P.OrderBound H) {r : I → ℝ} (hr : ∀ t i, LowRank (r i) (N t i)) :
    LowRank ((Fintype.card T:ℝ)*((∏ i, r i)*H.card)) (P.plane N) := by
  rw [plane_split]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    LowRank.sum (fun t => P.rank_one h (hr t))

end Board
end Singmaster.Growing.Cuts
