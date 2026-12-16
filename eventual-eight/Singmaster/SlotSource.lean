import Singmaster.SlotWindow
import Singmaster.SlotSelection
import OAI.NumberTheory.ABC.Witt.Bounds
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Classical

theorem slot_source_bounds {K : Type*} [CommRing K] {p s A a b : ℕ} [NeZero s]
    {L : ℝ} {f : WP (Fin 2) s K}
    (hf : f.support ⊆ slotRect ((Count.grid p s (4*A) L) \ badSlots p s (4*A) L) a b) :
    Deg (energy p) L f ∧
      Deg (Count.xWt p) ((a:ℝ)+3*A) f ∧ Deg (yWt p) ((b:ℝ)+3*A) f := by
  have hmemb (m : Count.Exps s) (hm : m ∈ f.support) :
      slotTail m ∈ Count.grid p s (4*A) L ∧ slotTail m ∉ badSlots p s (4*A) L ∧
      m (0,0) < a ∧ m (1,0) < b := by
    have ht : Count.grid p s (4*A) L \ badSlots p s (4*A) L ⊆ Count.grid p s (4*A) L :=
      Finset.sdiff_subset
    obtain ⟨hh,ha,hb⟩ := (mem_slotRect_iff ht).mp (hf hm)
    obtain ⟨hg,hbad⟩ := Finset.mem_sdiff.mp hh
    exact ⟨hg,hbad,ha,hb⟩
  have hweights (m : Count.Exps s) (hm : m ∈ f.support) :
      weight (Count.xWt p) (slotTail m) ≤ (55/100:ℝ)*((4*A:ℕ):ℝ) ∧
      weight (yWt p) (slotTail m) ≤ (55/100:ℝ)*((4*A:ℕ):ℝ) := by
    obtain ⟨hg,hbad,_,_⟩ := hmemb m hm
    rw [mem_badSlots_iff] at hbad
    simp only [hg, true_and, slotOutside, not_or, not_lt] at hbad
    exact ⟨hbad.1.2,hbad.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro m hm
    rw [← slot_reconstruct m, slot_extend_energy]
    exact (Finset.mem_filter.mp (hmemb m hm).1).2
  · intro m hm
    rw [slot_weight_x]
    have hhigh := (hweights m hm).1
    have hbase : (m (0,0):ℝ) < a := by exact_mod_cast (hmemb m hm).2.2.1
    push_cast at hhigh
    linarith
  · intro m hm
    rw [slot_weight_y]
    have hhigh := (hweights m hm).2
    have hbase : (m (1,0):ℝ) < b := by exact_mod_cast (hmemb m hm).2.2.2
    push_cast at hhigh
    linarith

/-- Select a nonzero source whose translated low windows satisfy the
required first-base-slot bound after the chart. -/
theorem exists_slot_source_low_windows {K : Type*} [Field K] {p s A a b : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero s] {J : Type*} [Fintype J]
    (z : J → Fin 2 → W p s K) {L : ℝ} (hA : 0 < A) (hL : L ≤ s*((4*A:ℕ):ℝ))
    (hcard : Fintype.card J * (2 * ((badSlots p s (4*A) L).card * (7*A)*(7*A))) <
      ((Count.grid p s (4*A) L).card - (badSlots p s (4*A) L).card) * a * b) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (energy p) L f ∧
      Deg (Count.xWt p) ((a:ℝ)+3*A) f ∧ Deg (yWt p) ((b:ℝ)+3*A) f ∧
      ∀ j, Low Count.xBase (A:ℝ) (wChart p (keep (slotWindow s A) (shift (z j) f))) := by
  let L₁ (j : J) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K := (shift (z j)).toLinearMap
  let L₂ (j : J) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K :=
    (wChart p).toLinearMap.comp ((keep (slotWindow s A)).comp (L₁ j))
  obtain ⟨f,hf0,hsupp,hvan⟩ := exists_slot_rectangle_selection p A a b L L₁ L₂ hcard
  obtain ⟨he,hx,hy⟩ := slot_source_bounds hsupp
  refine ⟨f,hf0,he,hx,hy,?_⟩
  intro j
  exact low_xBase_wChart_slotWindow hA hL (shift (z j) f) (he.shift_energy (z j))
    (fun m hm => hvan j m hm)

end Singmaster
