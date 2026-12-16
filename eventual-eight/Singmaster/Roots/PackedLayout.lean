import Singmaster.ProbeExtra
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! Disjoint addresses for the extra digits of the fixed-column proof.
The certificate's abstract Extra interface imposes no independence;
this file supplies independent addresses in a sufficiently large array. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Packed

open Singmaster.Probes Fintype

abbrev Pair (k E : ℕ) := Fin (E+1) × Fin (E*k+1)
abbrev Block (k E h : ℕ) := Fin (h*k) ⊕ (Unit ⊕ Fin (2*E*k+2))
abbrev Tag (d k E h : ℕ) := Fin (k/d+2) ⊕ (Unit ⊕ (Pair k E × Block k E h))

structure Layout (d k E h : ℕ) where
  index : Tag d k E h ↪ Fin (data k)
  tail : ∀ i, k ≤ (index i).val

variable {d k E h : ℕ}

def layoutCut (E h : ℕ) := (E+1)^2 * (h+2*E+3) + 4

theorem tag_le (hk : 0 < k) :
    card (Tag d k E h) ≤ layoutCut E h*k^2 := by
  simp only [card_sum,card_prod,card_fin,card_unit]
  rw [← Nat.add_assoc (k/d+2) 1]
  have h1 : E*k+1 ≤ (E+1)*k := by
    rw [Nat.add_mul,one_mul]; omega
  have h2 : h*k+(1+(2*E*k+2)) ≤ (h+2*E+3)*k := by
    have hh : 3 ≤ 3*k := Nat.le_mul_of_pos_right _ hk
    rw [show (h+2*E+3)*k = h*k+2*E*k+3*k by ring]
    omega
  have h3 : k/d+2+1 ≤ 4*k := by
    have hdiv := Nat.div_le_self k d
    omega
  calc
    _ ≤ 4*k+(E+1)*((E+1)*k)*((h+2*E+3)*k) := by
      apply Nat.add_le_add
      · exact h3
      · simpa only [Nat.mul_assoc] using
          (Nat.mul_le_mul (Nat.mul_le_mul_left (E+1) h1) h2)
    _ = 4*k+((E+1)^2*(h+2*E+3))*k^2 := by ring
    _ ≤ 4*k^2+((E+1)^2*(h+2*E+3))*k^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by
        rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk)) _
    _ = layoutCut E h*k^2 := by unfold layoutCut; ring

theorem tag_le_pow (hk : layoutCut E h ≤ k) : card (Tag d k E h) ≤ k^4 := by
  have hk' : 0 < k := by unfold layoutCut at hk; omega
  refine (tag_le hk').trans ?_
  calc
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ hk
    _ ≤ k^2*k^2 := Nat.mul_le_mul_right _ (by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk')
    _ = _ := by ring

open scoped Classical in
def layout (hk : layoutCut E h ≤ k) : Layout d k E h where
  index :=
    { toFun := fun i => (Fin.natAdd k ((equivFin _ i).castLE (tag_le_pow hk)))
      inj' := by
        intro i j hij
        apply (equivFin _).injective
        apply Fin.ext
        have he := congrArg Fin.val hij
        change k+(equivFin _ i).val = k+(equivFin _ j).val at he
        omega }
  tail := fun _ => Nat.le_add_right _ _

namespace Layout

variable (D : Layout d k E h)

def extra : Extra d k E h where
  a i := D.index (.inl i)
  y := D.index (.inr (.inl ()))
  v e i j := D.index (.inr (.inr ((e,i),.inl j)))
  neg e i := D.index (.inr (.inr ((e,i),.inr (.inl ()))))
  w e i j := D.index (.inr (.inr ((e,i),.inr (.inr j))))

def merge : (Fin k ⊕ Tag d k E h) → Fin (data k) := Sum.elim front D.index

theorem merge_injective : Function.Injective D.merge := by
  rintro (a|a) (b|b) hh
  · apply congrArg Sum.inl
    apply Fin.ext
    exact congrArg (fun j : Fin (data k) => j.val) hh
  · have hc : (front a).val = (D.index b).val := congrArg Fin.val hh
    have hs := D.tail b
    have ha := a.isLt
    change a.val = _ at hc
    omega
  · have hc : (D.index a).val = (front b).val := congrArg Fin.val hh
    have hs := D.tail a
    have hb := b.isLt
    change _ = b.val at hc
    omega
  · exact congrArg Sum.inr (D.index.injective hh)

def pack (f : Fin k → ℕ) (g : Tag d k E h → ℕ) : Fin (data k) → ℕ :=
  Function.extend D.merge (Sum.elim f g) (fun _ => 0)

@[simp] theorem pack_front (f : Fin k → ℕ) (g : Tag d k E h → ℕ) (i : Fin k) :
    D.pack f g (front i) = f i :=
  D.merge_injective.extend_apply _ _ (.inl i)

@[simp] theorem pack_tail (f : Fin k → ℕ) (g : Tag d k E h → ℕ) (i : Tag d k E h) :
    D.pack f g (D.index i) = g i :=
  D.merge_injective.extend_apply _ _ (.inr i)

theorem pack_le {f : Fin k → ℕ} {g : Tag d k E h → ℕ} {B : ℕ}
    (hf : ∀ i, f i ≤ B) (hg : ∀ i, g i ≤ B) (i : Fin (data k)) :
    D.pack f g i ≤ B := by
  by_cases hi : ∃ a, D.merge a = i
  · obtain ⟨a,rfl⟩ := hi
    rw [pack,D.merge_injective.extend_apply]
    cases a with
    | inl a => exact hf a
    | inr a => exact hg a
  · unfold pack
    rw [Function.extend_apply' _ _ _ hi]
    exact Nat.zero_le _

end Layout
end Singmaster.Roots.Packed

