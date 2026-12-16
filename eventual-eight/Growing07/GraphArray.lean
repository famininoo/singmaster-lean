import Growing07.GraphPatch

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open scoped Classical
open Finset

namespace Array
abbrev Node (m : Fin 4 → ℕ) := (x : Fin 4) → Fin (m x)
abbrev Pair (m : Fin 4 → ℕ) (i : Fin 2) := (r : Fin 2) → Fin (m (axis i r))
abbrev Index (m : Fin 4 → ℕ) := Option (Σ i : Fin 2, Pair m i)
abbrev Box (m : Fin 4 → ℕ) (M : ℕ) := Index m → Fin (M+1)

variable {m : Fin 4 → ℕ} {M : ℕ}

theorem pair_card (i : Fin 2) : Fintype.card (Pair m i) = m (axis i 0) * m (axis i 1) := by
  rw [Fintype.card_pi,Fin.prod_univ_two,Fintype.card_fin,Fintype.card_fin]

theorem box_card :
    Fintype.card (Box m M) =
      (M+1)^((∑ i : Fin 2, m (axis i 0) * m (axis i 1))+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_sigma]
  simp only [pair_card]

def part (j : Node m) (i : Fin 2) : Pair m i := fun r => j (axis i r)
def chosen (j : Node m) : Finset (Index m) :=
  insert none (univ.image fun i => some (Sigma.mk i (part j i)))

theorem card_chosen (j : Node m) : (chosen j).card ≤ 3 := by
  apply (card_insert_le _ _).trans
  exact Nat.succ_le_succ (card_image_le.trans_eq (by simp))

@[simp] theorem none_chosen (j : Node m) : none ∈ chosen j := mem_insert_self _ _

@[simp] theorem some_chosen (j : Node m) (i : Fin 2) (b : Pair m i) :
    some (Sigma.mk i b) ∈ chosen j ↔ b = part j i := by
  simp only [chosen,mem_insert,Option.some_ne_none,false_or,mem_image,mem_univ,true_and,
    Option.some.injEq]
  constructor
  · rintro ⟨k,h⟩
    obtain rfl : k = i := congrArg Sigma.fst h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2.symm
  · rintro rfl
    exact ⟨i,rfl⟩

def zeroAt (b : Index m) (M : ℕ) : Finset (Box m M) := univ.filter fun a => a b = 0
def bad (j : Node m) (M : ℕ) : Finset (Box m M) := (chosen j).biUnion fun b => zeroAt b M
def shift (j : Node m) (M : ℕ) : Equiv.Perm (Box m M) :=
  Equiv.subRight (fun b => if b ∈ chosen j then 1 else 0)

theorem zeroAt_bound (b : Index m) (M : ℕ) :
    (zeroAt b M).card*(M+1) ≤ Fintype.card (Box m M) := by
  let f : ↥(zeroAt b M) × Fin (M+1) → Box m M :=
    fun x => Function.update x.1.val b x.2
  have hi : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have h (t : Index m) := congrFun he t
    simp only [f] at h
    apply Prod.ext
    · apply Subtype.ext
      funext t
      by_cases ht : t = b
      · subst t
        exact (mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm
      · simpa [Function.update_of_ne ht] using h t
    · simpa using h b
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

theorem bad_bound (j : Node m) (M : ℕ) :
    (bad j M).card*(M+1) ≤ 3*Fintype.card (Box m M) := by
  unfold bad
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  exact (sum_le_card_nsmul (chosen j) _ _ (fun b _ => zeroAt_bound b M)).trans
    (Nat.mul_le_mul_right _ (card_chosen j))

theorem bad_real_bound {δ : ℝ} (h : 3 ≤ δ*(M+1)) (j : Node m) :
    ((bad j M).card:ℝ) ≤ δ * Fintype.card (Box m M) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < M+1 by positivity)
  have h' : ((bad j M).card:ℝ)*(M+1) ≤ 3*Fintype.card (Box m M) := by
    exact_mod_cast bad_bound j M
  exact h'.trans ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring))

theorem val_shift {j : Node m} {a : Box m M} (ha : a ∉ bad j M) (b : Index m) :
    ((a b).val:ℤ) - ((shift j M a b).val:ℤ) = if b ∈ chosen j then 1 else 0 := by
  simp only [shift,Equiv.subRight_apply,Pi.sub_apply]
  split
  · rename_i hb
    have hx : a b ≠ 0 := fun e => ha <|
      mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    rw [Fin.val_sub_one_of_ne_zero hx]
    have h := Fin.val_ne_of_ne hx
    simp only [Fin.val_zero] at h
    omega
  · simp

end Array
end Singmaster.Growing.Graph
