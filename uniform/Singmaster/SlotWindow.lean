import Singmaster.WittChart
import Singmaster.SlotRectangle
import OAI.NumberTheory.ABC.Witt.WeightsSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical

def slotWindow (s A : ℕ) [NeZero s] (m : Count.Exps s) : Prop :=
  m (0,0) < A ∧ m (1,0) < A

theorem slot_weight_xBase {s : ℕ} [NeZero s] (m : Count.Exps s) :
    weight Count.xBase m = (m (0,0) : ℝ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_eq_single (0,0)]
  · simp [Count.xBase]
  · intro i _ hi
    simp [Count.xBase, hi]
  · simp

theorem slot_weight_add_axes {p s : ℕ} (m : Count.Exps s) :
    weight (wt p) m = weight (Count.xWt p) m + weight (yWt p) m := by
  rw [← weight_add]
  apply congrArg (fun w => weight w m)
  funext i
  obtain ⟨i,j⟩ := i
  fin_cases i <;> simp [Count.xWt,yWt]

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]

omit [Fact p.Prime] [NeZero s] in
private theorem nonbad_axis {D : ℕ} {L : ℝ} {m : Count.Exps s}
    (hm : m ∈ Count.grid p s D L) (hn : m ∉ badSlots p s D L) :
    (45/100 : ℝ)*D ≤ weight (Count.xWt p) m ∧
    weight (Count.xWt p) m ≤ (55/100 : ℝ)*D ∧
    (45/100 : ℝ)*D ≤ weight (yWt p) m ∧
    weight (yWt p) m ≤ (55/100 : ℝ)*D := by
  rw [mem_badSlots_iff] at hn
  simp only [hm, true_and, slotOutside, not_or, not_lt] at hn
  exact ⟨hn.1.1,hn.1.2,hn.2.1,hn.2.2⟩

/-- The low-base window, after the triangular Witt chart, is divisible
by the required first base power in the support sense. -/
theorem low_xBase_wChart_slotWindow {A : ℕ} {L : ℝ} (hA : 0 < A)
    (hL : L ≤ s*((4*A:ℕ):ℝ)) (f : WP (Fin 2) s K) (hf : Deg (energy p) L f)
    (hbad : ∀ m ∈ slotRect (badSlots p s (4*A) L) (7*A) (7*A),
      f.coeff m = 0 ∧ (wChart p (keep (slotWindow s A) f)).coeff m = 0) :
    Low Count.xBase (A:ℝ) (wChart p (keep (slotWindow s A) f)) := by
  let g := keep (slotWindow s A) f
  let F := wChart p g
  have hD : badSlots p s (4*A) L ⊆ Count.grid p s (4*A) L :=
    fun _ hm => (mem_badSlots_iff.mp hm).1
  have hgE : Deg (energy p) L g := hf.keep _
  have hFE : Deg (energy p) L F := deg_energy_wChart hgE
  have hwin (m : Count.Exps s) (hm : m ∈ g.support) :
      (36/10 : ℝ)*A ≤ weight (wt p) m ∧ weight (wt p) m ≤ (64/10 : ℝ)*A := by
    obtain ⟨hmf, hmw⟩ := mem_support_keep.mp hm
    have hgrid := slot_tail_mem_grid (Fact.out : p.Prime).pos hL (hf m hmf)
    have hgood : slotTail m ∉ badSlots p s (4*A) L := by
      intro hb
      have hm' : m ∈ slotRect (badSlots p s (4*A) L) (7*A) (7*A) :=
        (mem_slotRect_iff hD).mpr
          ⟨hb, by have := hmw.1; omega, by have := hmw.2; omega⟩
      exact mem_support_iff.mp hmf (hbad m hm').1
    obtain ⟨hxl,hxu,hyl,hyu⟩ := nonbad_axis hgrid hgood
    rw [slot_weight_add_axes, slot_weight_x, slot_weight_y]
    push_cast at hxl hxu hyl hyu
    have hx : (m (0,0):ℝ) < A := by exact_mod_cast hmw.1
    have hy : (m (1,0):ℝ) < A := by exact_mod_cast hmw.2
    have hx0 : (0:ℝ) ≤ m (0,0) := by positivity
    have hy0 : (0:ℝ) ≤ m (1,0) := by positivity
    constructor <;> linarith
  have hFxL : Low (Count.xWt p) ((36/10 : ℝ)*A) F :=
    low_xWt_wChart (fun m hm => (hwin m hm).1)
  have hFxU : Deg (Count.xWt p) ((64/10 : ℝ)*A) F :=
    deg_xWt_wChart (fun m hm => (hwin m hm).2)
  have hFyU : Deg (yWt p) ((64/10 : ℝ)*A) F :=
    deg_yWt_wChart (fun m hm => (hwin m hm).2)
  intro m hm
  have hgrid := slot_tail_mem_grid (Fact.out : p.Prime).pos hL (hFE m hm)
  have hxl := hFxL m hm
  have hxu := hFxU m hm
  have hyu := hFyU m hm
  change (36/10 : ℝ)*A ≤ weight (Count.xWt p) m at hxl
  change weight (Count.xWt p) m ≤ (64/10 : ℝ)*A at hxu
  change weight (yWt p) m ≤ (64/10 : ℝ)*A at hyu
  rw [slot_weight_x] at hxl hxu
  rw [slot_weight_y] at hyu
  have hx0 : 0 ≤ weight (Count.xWt p) (slotTail m) :=
    weight_nonneg (fun i => by unfold Count.xWt wt; split <;> positivity) _
  have hy0 : 0 ≤ weight (yWt p) (slotTail m) := weight_nonneg
    (fun i => by unfold yWt wt; split <;> positivity) _
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hx7 : m (0,0) < 7*A := by
    exact_mod_cast (show (m (0,0):ℝ) < 7*(A:ℝ) by linarith)
  have hy7 : m (1,0) < 7*A := by
    exact_mod_cast (show (m (1,0):ℝ) < 7*(A:ℝ) by linarith)
  have hgood : slotTail m ∉ badSlots p s (4*A) L := by
    intro hb
    have hm' := (mem_slotRect_iff hD).mpr ⟨hb,hx7,hy7⟩
    exact mem_support_iff.mp hm (hbad m hm').2
  have hxu' := (nonbad_axis hgrid hgood).2.1
  push_cast at hxu'
  show (A:ℝ) ≤ weight Count.xBase m
  rw [slot_weight_xBase]
  linarith

end Singmaster
