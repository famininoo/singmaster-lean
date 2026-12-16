import Growing07.Price.Act
import OAI.NumberTheory.ABC.Cost.MarkedTensor
import OAI.NumberTheory.ABC.Cost.UpperBasic

/-!
# Testing a single, position-controlled factor

The fourth ordinary index in the indicated position is overwritten by a
dummy when doing the test. The output O is kept separately at T, so the
other slots can continue to use their original format P. No permutation
of the unmarked coordinates depends on a remote label.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real
open scoped Classical

variable {C α D E δ J P O B V K X Y : Type} {m : ℕ}

/-- m is the number of untouched factors: the marked word has length m+1. -/
abbrev Review (m : ℕ) (X O : Type) :=
  (Fin (m+1) × (Fin (m+1) → X)) × (Fin (m+1) × Fin (m+1)) × O

def reviewL (m : ℕ) (L : Layout Plane X) (A M T : Plane) (O : Type) :
    Layout Plane (Review m X O) :=
  (wave L M (m+1)).prod ((Layout.wire A T (Fin (m+1))).prod (Layout.atom T O))

def testL (m : ℕ) (L : Layout Plane X) (A M T : Plane) (O B : Type) :=
  (reviewL m L A M T O).prod (Layout.wire A T B)

abbrev reviewed (l G t : ℝ) (m : ℕ) (C α D E δ J P O : Type) :=
  reviewL m (landed l G t C α D E δ J P) (coords l G t .A) (coords l G t .M)
    (coords l G t .T) O

abbrev tested (l G t : ℝ) (m : ℕ) (C α D E δ J P O B : Type) :=
  testL m (landed l G t C α D E δ J P) (coords l G t .A) (coords l G t .M)
    (coords l G t .T) O B

abbrev RX (m : ℕ) (C α D E δ J P O : Type) := Review m (Sheet C α D E δ J P) O
abbrev TX (m : ℕ) (C α D E δ J P O B : Type) := RX m C α D E δ J P O × (B × B)

def suffix (i : Fin (m+1)) (z : Review m X O) : Fin m → X := fun j => z.1.2 (i.succAbove j)

def slot (i : Fin (m+1)) (z : RX m C α D E δ J P O) : Sheet C α D E δ J O :=
  changeProbe (z.1.2 i) z.2.2

def position (i : Fin (m+1)) (z : Review m X O) : Prop :=
  z.2.1.1 = i ∧ z.2.1.2 = i

def testMark [CommSemiring K] [Fintype V] [Fintype P]
    (f : α → V → B → K) (g : δ → B → O → V → P → K)
    (W : Fin (m+1) × (Fin (m+1) → Sheet C α D E δ J P) → K)
    (y : TX m C α D E δ J P O B) : K :=
  let i := y.1.2.1.1
  let h := y.1.2.1.2
  let z := y.1.1.2
  wire (Fin (m+1)) K (i,h) * ∑ v, ∑ p,
    W (y.1.1.1, Function.update z h (changeProbe (z h) p)) *
      f (z i).2.1.1 v y.2.1 * g (z h).2.1.2.2.2 y.2.2 y.1.2.2 v p

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite B] [Finite O] [Fintype P] [Fintype V] [Field K]

/-- Two independent local summed indices joined by the V-wire.
The controls i at A and h at T are equal only on support. -/
theorem testMark_cheap {l G t c : ℝ} {R : UpperPrice K}
    (f : α → V → B → K) (g : δ → B → O → V → P → K)
    {W : Fin (m+1) × (Fin (m+1) → Sheet C α D E δ J P) → K}
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) (m+1)) W c) :
    R.Cheap (tested l G t m C α D E δ J P O B) (testMark f g W)
      (c + dist (coords l G t .A) (coords l G t .T) * log (Nat.card (Fin (m+1))) +
        dist (coords l G t .A) (coords l G t .T) * log (Nat.card V)) := by
  let u := coords l G t
  let L := tested l G t m C α D E δ J P O B
  let N := (Layout.atom (u .A) V).prod ((Layout.atom (u .T) V).prod (Layout.atom (u .T) P))
  let Y := TX m C α D E δ J P O B × (V × V × P)
  let fa (y : Y) := f (y.1.1.1.2 y.1.1.2.1.1).2.1.1 y.2.1 y.1.2.1
  let gt (y : Y) := g (y.1.1.1.2 y.1.1.2.1.2).2.1.2.2.2 y.1.2.2 y.1.1.2.2 y.2.2.1 y.2.2.2
  let F (y : Y) :=
    let h := y.1.1.2.1.2
    let z := y.1.1.1.2
    (((y.1.1.1.1,Function.update z h (changeProbe (z h) y.2.2.2)),y.1.1.2.1), (y.2.1,y.2.2.1))
  have hf : (L.prod N).At (u .A) fa := by
    intro x y h
    have h₁ := h.1.1.2.1.1 rfl
    have h₂ := h.1.2.1 rfl
    have h₃ := h.2.1 rfl
    have hz := h.1.1.1.2 x.1.1.2.1.1
    rw [landed_eq] at hz
    dsimp only [fa]
    rw [hz.2.1.1 rfl,h₁,h₂,h₃]
  have hg : (L.prod N).At (u .T) gt := by
    intro x y h
    have h₁ := h.1.1.2.1.2 rfl
    have h₂ := h.1.2.2 rfl
    have h₃ := h.1.1.2.2 rfl
    have h₄ := h.2.2.1 rfl
    have h₅ := h.2.2.2 rfl
    have hz := h.1.1.1.2 x.1.1.2.1.2
    rw [landed_eq] at hz
    dsimp only [gt]
    rw [hz.2.1.2.2.2 rfl,h₁,h₂,h₃,h₄,h₅]
  have ha := (hw.tmul (R.wire (u .A) (u .T) (Fin (m+1)))).tmul (R.wire (u .A) (u .T) V)
  refine ha.of_pull_contract N F _ ?_ (hf.pure.mul hg.pure) ?_
  · intro s x y h
    refine ⟨⟨⟨h.1.1.1.1,?_⟩,h.1.1.2.1⟩,h.2.1,h.2.2.1⟩
    intro i
    have hi := h.1.1.1.2 i
    rw [landed_eq] at hi ⊢
    dsimp only [F]
    simp only [Function.update_apply]
    by_cases hs : s = u .T
    · have hj := h.1.1.2.1.2 hs
      rw [←hj]
      split
      · rename_i he
        subst i
        exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,h.2.2.2⟩
      · exact hi
    · split_ifs with hv hu hu
      all_goals
        try rw [← show i = x.1.1.2.1.2 from hv]
        try rw [← show i = y.1.1.2.1.2 from hu]
        exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,
          fun e => (hs e).elim⟩
  · intro y
    dsimp only [testMark,F,fa,gt]
    simp only [tmul_apply,Fintype.sum_prod_type,wire,ite_mul,zero_mul,one_mul]
    simp [mul_assoc]

theorem wire_supp_sites (l G t : ℝ) (I : Type) :
    (Layout.wire (coords l G t .A) (coords l G t .T) I).supp ⊆ ↑(sites l G t) := by
  apply (Layout.supp_prod _ _).trans
  apply Set.union_subset
  · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (mem_sites _ _ _ .A))
  · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (mem_sites _ _ _ .T))

theorem reviewed_supp (l G t : ℝ) (m : ℕ) (C α D E δ J P O : Type) :
    (reviewed l G t m C α D E δ J P O).supp ⊆ ↑(sites l G t) := by
  apply (Layout.supp_prod _ _).trans
  apply Set.union_subset
  · exact wave_supp _ (sites_supp _ _ _ _) (mem_sites _ _ _ .M)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset (wire_supp_sites _ _ _ _)
      ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (mem_sites _ _ _ .T))))

theorem tested_supp (l G t : ℝ) (m : ℕ) (C α D E δ J P O B : Type) :
    (tested l G t m C α D E δ J P O B).supp ⊆ ↑(sites l G t) := by
  exact (Layout.supp_prod _ _).trans (Set.union_subset
    (reviewed_supp _ _ _ _ _ _ _ _ _ _ _ _) (wire_supp_sites _ _ _ _))
