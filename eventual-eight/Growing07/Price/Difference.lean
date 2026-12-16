import Growing07.Price.Focus

/-!
# Positional decomposition of the marked test

One error is from the marked factor, the other from an unmarked factor.
In the latter case the control on the m untouched positions is obtained by
deleting the tested coordinate, a local operation at M for each fixed test.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open scoped Classical

variable {C α D E δ J P O B V K X : Type} {m : ℕ} [NeZero m]

def collapse (i : Fin (m+1)) : Fin (m+1) → Fin m :=
  i.insertNth (α := fun _ => Fin m) 0 id

theorem marked_at [CommMonoid K] (U C : X → K) (z : Fin (m+1) → X)
    (i l : Fin (m+1)) (x : X) :
    markedTensor (m+1) U C (l,Function.update z i x) =
      if l = i then C x * tpow U m (fun j => z (i.succAbove j))
      else U x * markedTensor m U C (collapse i l,fun j => z (i.succAbove j)) := by
  unfold markedTensor
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
  rcases eq_or_ne l i with rfl|hli
  · simp [Fin.succAbove_ne]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hli
    simp only [ite_eq_right hli,ite_eq_right (Ne.symm hli),collapse,
      Fin.insertNth_apply_succAbove,id_eq,Fin.succAbove_right_injective.eq_iff]

variable [CommRing K]

def diagError (i : Fin (m+1)) (Z : Sheet C α D E δ J O × (B × B) → K)
    (U : Sheet C α D E δ J P → K) (y : TX m C α D E δ J P O B) : K :=
  if position i y.1 ∧ y.1.1.1 = i then Z (slot i y.1,y.2) * tpow U m (suffix i y.1)
  else 0

def sideError (i : Fin (m+1)) (Z : Sheet C α D E δ J O × (B × B) → K)
    (W : Fin m × (Fin m → Sheet C α D E δ J P) → K) (y : TX m C α D E δ J P O B) : K :=
  if position i y.1 ∧ y.1.1.1 ≠ i then
    Z (slot i y.1,y.2) * W (collapse i y.1.1.1,suffix i y.1)
  else 0

def bothErrors (Z₀ Z : Sheet C α D E δ J O × (B × B) → K)
    (U : Sheet C α D E δ J P → K)
    (W : Fin m × (Fin m → Sheet C α D E δ J P) → K)
    (a : Fin (m+1) × Bool) : TX m C α D E δ J P O B → K :=
  if a.2 then diagError a.1 Z₀ U else sideError a.1 Z W

variable [Fintype V] [Fintype P]

lemma testMark_summand (f : α → V → B → K) (g : δ → B → O → V → P → K)
    (U Z : Sheet C α D E δ J P → K)
    (y : TX m C α D E δ J P O B) (i : Fin (m+1)) (h : position i y.1) :
    testMark f g (markedTensor (m+1) U Z) y =
      if y.1.1.1 = i then act f g Z (slot i y.1,y.2) * tpow U m (suffix i y.1)
      else act f g U (slot i y.1,y.2) *
        markedTensor m U Z (collapse i y.1.1.1,suffix i y.1) := by
  dsimp only [testMark]
  rw [h.1,h.2]
  simp only [wire,ite_true,one_mul,marked_at,act,Finset.sum_mul,slot,changeProbe]
  by_cases hl : y.1.1.1 = i
  · simp only [hl,ite_true]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold suffix; ring
  · simp only [ite_eq_right hl]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold suffix; ring

theorem difference (f : α → V → B → K) (g : δ → B → O → V → P → K)
    (U Z : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K) :
    testMark f g (markedTensor (m+1) U Z) - tmul (focus m U C₀) (wire B K) =
      ∑ a, bothErrors (act f g Z - tmul C₀ (wire B K)) (act f g U) U (markedTensor m U Z) a := by
  funext y
  simp only [Pi.sub_apply,tmul_apply,focus,Finset.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    bothErrors,ite_true,Bool.false_eq_true,ite_false]
  let i := y.1.2.1.1
  have h₀ (j : Fin (m+1)) (h : j ≠ i) : ¬position j y.1 := fun e => h e.1.symm
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [focusTerm,h₀ j hj]) (by simp),
    Finset.sum_eq_single i (fun j _ hj => by simp [diagError,sideError,h₀ j hj]) (by simp)]
  by_cases hh : y.1.2.1.2 = i
  · have hi : position i y.1 := ⟨rfl,hh⟩
    rw [testMark_summand f g U Z y i hi]
    by_cases hl : y.1.1.1 = i <;> simp [diagError,focusTerm,sideError,hi,hl]; ring
  · have hi : ¬position i y.1 := fun e => hh e.2
    dsimp only [i] at hh hi ⊢
    simp [testMark,wire,diagError,sideError,focusTerm,hi,Ne.symm hh]
