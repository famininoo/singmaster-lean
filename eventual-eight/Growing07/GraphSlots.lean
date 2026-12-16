import OAI.NumberTheory.ABC.Witt.Basic

/-!
Slot truncations for the graph group. The disjoint-slot splitting calculation
follows `OAI/NumberTheory/ABC/Decoder/OrbitNormal.lean`,
fixed commit `d8a83e95f2784780115951f4e26343f0de305676`.
-/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt

/-- The ideal of length-(s) Witt vectors with their first (n) slots zero. -/
def V (p s : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (n : ℕ) : Ideal (W p s R) :=
  W.ideal n

variable {p s : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

theorem mem_V {n : ℕ} {w : W p s R} :
    w ∈ V p s R n ↔ ∀ j : Fin s, j.val < n → w.slot j = 0 :=
  W.mem_ideal

theorem V_antitone : Antitone (V p s R) := by
  intro i j hij w hw
  exact mem_V.mpr (fun l hl => mem_V.mp hw l (hl.trans_le hij))

theorem V_mul_le [CharP R p] (i j : ℕ) :
    V p s R i * V p s R j ≤ V p s R (i+j) :=
  W.ideal_mul i j

theorem V_pow_le [CharP R p] (n : ℕ) :
    (V p s R 1)^n ≤ V p s R n := by
  induction n with
  | zero =>
    intro w _
    exact mem_V.mpr (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono_left ih).trans (V_mul_le n 1)

omit [Fact p.Prime] in
/-- Keep the slots strictly below the cutoff. -/
def lo (n : ℕ) (w : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then w.slot j else 0

omit [Fact p.Prime] in
/-- Keep the slots at or above the cutoff. -/
def hi (n : ℕ) (w : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else w.slot j

omit [Fact p.Prime] in
@[simp] theorem slot_lo (n : ℕ) (w : W p s R) (j : Fin s) :
    (lo n w).slot j = if j.val < n then w.slot j else 0 := rfl

omit [Fact p.Prime] in
@[simp] theorem slot_hi (n : ℕ) (w : W p s R) (j : Fin s) :
    (hi n w).slot j = if j.val < n then 0 else w.slot j := rfl

theorem lo_add_hi (n : ℕ) (w : W p s R) : lo n w + hi n w = w := by
  ext j
  rw [W.slot_add_of_disjoint,slot_lo,slot_hi]
  · split
    · exact add_zero _
    · exact zero_add _
  · intro j
    rw [slot_lo,slot_hi]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem lo_add_of_mem_V {n : ℕ} (x : W p s R) {y : W p s R} (hy : y ∈ V p s R n) :
    lo n (x+y) = lo n x := by
  ext j
  by_cases hj : j.val < n
  · have hj₀ : W.Starts j.val y := fun k hk => mem_V.mp hy k (hk.trans hj)
    rw [slot_lo,slot_lo,ite_eq_left hj,ite_eq_left hj,W.slot_add_of_starts _ _ hj₀,
      mem_V.mp hy j hj,add_zero]
  · simp [hj]

omit [Fact p.Prime] in
@[simp] theorem lo_lo (n : ℕ) (w : W p s R) : lo n (lo n w) = lo n w := by
  ext j
  by_cases hj : j.val < n <;> simp [hj]

omit [Fact p.Prime] in
@[simp] theorem hi_hi (n : ℕ) (w : W p s R) : hi n (hi n w) = hi n w := by
  ext j
  by_cases hj : j.val < n <;> simp [hj]

theorem hi_mem_V (n : ℕ) (w : W p s R) : hi n w ∈ V p s R n := by
  exact mem_V.mpr (fun _ hj => ite_eq_left hj)

omit [Fact p.Prime] in
theorem lo_eq_self {n : ℕ} {w : W p s R} (h : ∀ j : Fin s, n ≤ j.val → w.slot j = 0) :
    lo n w = w := by
  ext j
  by_cases hj : j.val < n
  · simp [hj]
  · simp [hj,h j (Nat.le_of_not_gt hj)]

theorem lo_eq_zero_of_mem_V {n : ℕ} {w : W p s R} (hw : w ∈ V p s R n) :
    lo n w = 0 := by
  ext j
  by_cases hj : j.val < n
  · simp [hj,mem_V.mp hw j hj]
  · simp [hj]

theorem hi_eq_self_of_mem_V {n : ℕ} {w : W p s R} (hw : w ∈ V p s R n) :
    hi n w = w := by
  simpa only [lo_eq_zero_of_mem_V hw,zero_add] using lo_add_hi n w

theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0) (hy : y ∈ V p s R n) :
    lo n (x+y) = x ∧ hi n (x+y) = y := by
  have hl := (lo_add_of_mem_V x hy).trans (lo_eq_self hx)
  have h := lo_add_hi n (x+y)
  rw [hl] at h
  exact ⟨hl,add_left_cancel h⟩

theorem lo_eq_of_sub_mem_V {n : ℕ} {x y : W p s R} (h : x-y ∈ V p s R n) :
    lo n x = lo n y := by
  have he := lo_add_of_mem_V y h
  rwa [add_sub_cancel] at he

theorem lo_map (f : R →+* S) (n : ℕ) (w : W p s R) :
    lo n (W.map f w) = W.map f (lo n w) := by
  ext j
  simp only [slot_lo,W.slot_map]
  split <;> simp

theorem hi_map (f : R →+* S) (n : ℕ) (w : W p s R) :
    hi n (W.map f w) = W.map f (hi n w) := by
  ext j
  simp only [slot_hi,W.slot_map]
  split <;> simp

theorem map_mem_V (f : R →+* S) {n : ℕ} {w : W p s R} (hw : w ∈ V p s R n) :
    W.map f w ∈ V p s S n := by
  apply mem_V.mpr
  intro j hj
  simp only [W.slot_map, mem_V.mp hw j hj, map_zero]

end Singmaster.Growing.Graph
