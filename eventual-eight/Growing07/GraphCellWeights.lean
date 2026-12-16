import Growing07.GraphCell
import Growing07.GraphConjugate
import Growing07.GraphGraded

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {w : τ → ℝ} {g : G σ s (W p s (MvPolynomial τ K))}
variable {x : Slot σ s → MvPolynomial τ K}

def smallWt (p : ℕ) (i : Slot σ s) : ℝ := (p:ℝ)^i.2.val

def largeWt (p : ℕ) (i : Slot σ s) : ℝ := step i.1 * smallWt p i

theorem step_pos (r : Root σ s) : 0 < step r := by
  cases r with
  | inl _ => exact Nat.one_pos
  | inr a =>
    have := a.le
    have := NeZero.pos s
    change 0 < s-a.val.degree
    omega

omit [NeZero s] in
theorem smallWt_one_le (i : Slot σ s) : 1 ≤ smallWt p i := by
  exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)

omit [Fact p.Prime] in
theorem smallWt_le_largeWt (p : ℕ) (i : Slot σ s) : smallWt p i ≤ largeWt p i :=
  le_mul_of_one_le_left (by unfold smallWt; positivity)
    (by exact_mod_cast (step_pos i.1 : 1 ≤ step i.1))

theorem largeWt_one_le (i : Slot σ s) : 1 ≤ largeWt p i :=
  (smallWt_one_le i).trans (smallWt_le_largeWt p i)

omit [Fact p.Prime] in
theorem largeWt_le (p : ℕ) (i : Slot σ s) : largeWt p i ≤ s*smallWt p i :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast step_le i.1) (by unfold smallWt; positivity)

omit [NeZero s] in
theorem graded_iff :
    Graded w g ↔ ∀ r, WDeg w (step r) (entry g r) := by
  constructor
  · intro h r
    cases r with
    | inl i => simpa only [step,Nat.cast_one,entry_inl] using h.1 i
    | inr a => exact h.2 a.val
  · intro h
    constructor
    · exact fun i => by simpa only [entry_inl,step,Nat.cast_one] using h (.inl i)
    · intro a
      by_cases ha : a.degree ≤ s-1
      · exact h (.inr ⟨a,ha⟩)
      · have hz : g.poly.coeff a = 0 := by
          by_contra hn
          exact ha (Nat.le_sub_one_of_lt ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt g.degree_lt))
        rw [hz]; exact WDeg.zero

omit [NeZero s] in
theorem small_iff :
    Small w g ↔ ∀ r, WLow w 1 (entry g r) := by
  constructor
  · intro h r
    cases r with
    | inl i => exact h.1 i
    | inr a => exact h.2 a.val
  · intro h
    refine ⟨fun i => h (.inl i),fun a => ?_⟩
    by_cases ha : a.degree ≤ s-1
    · exact h (.inr ⟨a,ha⟩)
    · have hz : g.poly.coeff a = 0 := by
        by_contra hn
        exact ha (Nat.le_sub_one_of_lt ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt g.degree_lt))
      rw [hz]; exact WLow.zero

theorem Graded.get (hg : Graded w g) (i : Slot σ s) :
    Deg w (largeWt p i) (get g i) :=
  graded_iff.mp hg i.1 (slotIndex i)

theorem Small.get (hg : Small w g) (i : Slot σ s) :
    Low w (smallWt p i) (get g i) := by
  have h := small_iff.mp hg i.1 (slotIndex i)
  rw [one_mul] at h
  exact h

variable [Finite σ]
theorem graded_cell (hx : ∀ i, Deg w (largeWt p i) (x i)) :
    Graded w (cell p x) := by
  apply graded_iff.mpr
  intro r j
  rw [slot_entry_cell]
  split
  next h => exact hx ⟨r,j.val,h⟩
  · exact Deg.zero

theorem small_cell (hx : ∀ i, Low w (smallWt p i) (x i)) :
    Small w (cell p x) := by
  apply small_iff.mpr
  intro r j
  rw [slot_entry_cell,one_mul]
  split
  next h => exact hx ⟨r,j.val,h⟩
  · exact Low.zero

end Singmaster.Growing.Graph
