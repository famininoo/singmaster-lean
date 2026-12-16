import Singmaster.SlotConcentration

/-!
Positive-slot encoding and rectangle counts.
The tail and base-slot calculations are adapted from
`OAI/NumberTheory/ABC/Count/Encoding.lean`, fixed commit
`d8a83e95f2784780115951f4e26343f0de305676`.
-/

set_option autoImplicit false

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC Finset
open Finsupp (weight single)

variable {s p : ℕ} [NeZero s]

def slotTail (m : Count.Exps s) : Count.Exps s := m.filter fun i => i.2 ≠ 0

def slotExtend (x : Count.Exps s) (i j : ℕ) : Count.Exps s :=
  x + single (0, 0) i + single (1, 0) j

theorem slot_reconstruct (m : Count.Exps s) :
    slotExtend (slotTail m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i,j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [slotExtend, slotTail]
  simp [slotExtend, slotTail, hj]

theorem slot_extend_energy (x : Count.Exps s) (i j : ℕ) :
    weight (Witt.energy p) (slotExtend x i j) = weight (Witt.energy p) x := by
  simp [slotExtend, Finsupp.weight_single, Witt.energy]

theorem slot_weight_x (m : Count.Exps s) :
    weight (Count.xWt p) m = weight (Count.xWt p) (slotTail m) + (m (0,0):ℝ) := by
  nth_rw 1 [← slot_reconstruct m]
  simp [slotExtend, Finsupp.weight_single, Count.xWt, Witt.wt]

theorem slot_weight_y (m : Count.Exps s) :
    weight (yWt p) m = weight (yWt p) (slotTail m) + (m (1,0):ℝ) := by
  nth_rw 1 [← slot_reconstruct m]
  simp [slotExtend, Finsupp.weight_single, yWt, Witt.wt]

variable {D : ℕ} {L : ℝ}

theorem slot_no_base {x : Count.Exps s} (hx : x ∈ Count.grid p s D L) (i : Fin 2) :
    x (i,0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [Count.box_apply] using hxbox (i,0)

theorem slot_recover {x : Count.Exps s} (hx : x ∈ Count.grid p s D L) (i j : ℕ) :
    slotTail (slotExtend x i j) = x ∧
      slotExtend x i j (0,0) = i ∧ slotExtend x i j (1,0) = j := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a,b⟩
    by_cases hb : b = 0
    · subst b
      simp [slotTail, slot_no_base hx]
    simp [slotTail, slotExtend, hb]
  · simp [slotExtend, slot_no_base hx]
  · simp [slotExtend, slot_no_base hx]

theorem slot_tail_mem_grid (hp : 0 < p) (hL : L ≤ s*(D:ℝ)) {m : Count.Exps s}
    (hm : weight (Witt.energy p) m ≤ L) : slotTail m ∈ Count.grid p s D L := by
  have he : weight (Witt.energy p) (slotTail m) ≤ L := by
    rwa [← slot_extend_energy (slotTail m) (m (0,0)) (m (1,0)), slot_reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [Count.box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [slotTail, hi']
  · rename_i hi
    suffices ((slotTail m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ Witt.energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((slotTail m) i : ℝ) * Witt.energy p i ≤ weight (Witt.energy p) (slotTail m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold Witt.energy Witt.wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans (hcoord.trans (he.trans hL))

def slotRect (T : Finset (Count.Exps s)) (a b : ℕ) : Finset (Count.Exps s) :=
  (T ×ˢ (range a ×ˢ range b)).image (fun x => slotExtend x.1 x.2.1 x.2.2)

theorem mem_slotRect_iff {T : Finset (Count.Exps s)} (hT : T ⊆ Count.grid p s D L)
    {a b : ℕ} {m : Count.Exps s} :
    m ∈ slotRect T a b ↔ slotTail m ∈ T ∧ m (0,0) < a ∧ m (1,0) < b := by
  rw [slotRect, mem_image]
  constructor
  · rintro ⟨⟨x,i,j⟩,hx,rfl⟩
    obtain ⟨hx,hij⟩ := mem_product.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hx',hi',hj'⟩ := slot_recover (hT hx) i j
    rw [hx',hi',hj']
    exact ⟨hx,mem_range.mp hi,mem_range.mp hj⟩
  · rintro ⟨hm,hi,hj⟩
    exact ⟨(slotTail m,m (0,0),m (1,0)),
      mem_product.mpr ⟨hm,mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩⟩,
      slot_reconstruct m⟩

theorem slotRect_card {T : Finset (Count.Exps s)} (hT : T ⊆ Count.grid p s D L)
    (a b : ℕ) : (slotRect T a b).card = T.card*a*b := by
  rw [slotRect, card_image_of_injOn, card_product, card_product, card_range, card_range, Nat.mul_assoc]
  rintro ⟨x,i,j⟩ hx ⟨y,i',j'⟩ hy he
  change (x,i,j) ∈ T ×ˢ (range a ×ˢ range b) at hx
  change (y,i',j') ∈ T ×ˢ (range a ×ˢ range b) at hy
  obtain ⟨hx, _⟩ := mem_product.mp hx
  obtain ⟨hy, _⟩ := mem_product.mp hy
  obtain ⟨hx',hi,hj⟩ := slot_recover (hT hx) i j
  obtain ⟨hy',hi',hj'⟩ := slot_recover (hT hy) i' j'
  change slotExtend x i j = slotExtend y i' j' at he
  rw [he] at hx' hi hj
  exact Prod.ext (hx'.symm.trans hy') (Prod.ext (hi.symm.trans hi') (hj.symm.trans hj'))

end Singmaster
