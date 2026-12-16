-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Vinogradov.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Vinogradov's mean value theorem from the `p`-adic count

IK Lemma 8.24 and Theorem 8.21, derived from `VinoPadic` (IK Corollary 8.23).

All Fourier analysis is done on the finite group `(ℤ/M)^k` with `M` larger than the range of the
power sums, so that orthogonality is exact (`VinoMVT.orth`).
-/

namespace Singmaster
namespace VinoMVT

open Finset

/-- `∑ y_i^j = ∑ z_i^j` for `1 ≤ j ≤ k`. -/
abbrev Sol {n : ℕ} (k : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : Prop :=
  ∀ j ∈ Icc 1 k, vinoPow n p.1 j = vinoPow n p.2 j

/-- The number of pairs `(y, z) ∈ T × T'` with `∑ y_i^j = ∑ z_i^j` for `1 ≤ j ≤ k`. -/
def cnt {n : ℕ} (k : ℕ) (T T' : Finset (Fin n → ℕ)) : ℕ :=
  ((T ×ˢ T').filter (Sol k)).card

theorem cnt_vinoJ (n k P : ℕ) : vinoJ n k P = cnt k (vinoBox n P) (vinoBox n P) := by
  unfold vinoJ vinoCount cnt
  congr 1
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  constructor
  · intro h
    omega
  · intro h
    omega

theorem cnt_comm {n : ℕ} (k : ℕ) (T T' : Finset (Fin n → ℕ)) : cnt k T T' = cnt k T' T := by
  unfold cnt
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, fun j hj => (hp.2 j hj).symm⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(p.2, p.1), by
      simp only [mem_filter, mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, fun j hj => (hp.2 j hj).symm⟩, rfl⟩

theorem cnt_mono {n : ℕ} (k : ℕ) {T₁ T₂ T₁' T₂' : Finset (Fin n → ℕ)} (h : T₁ ⊆ T₂)
    (h' : T₁' ⊆ T₂') : cnt k T₁ T₁' ≤ cnt k T₂ T₂' := by
  unfold cnt
  refine Finset.card_le_card fun p hp => ?_
  simp only [mem_filter, mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h' hp.1.2⟩, hp.2⟩

/-- Cover of the first set by a finite union. -/
theorem cnt_biUnion_le {n : ℕ} (k : ℕ) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (X : ι → Finset (Fin n → ℕ)) (Y : κ → Finset (Fin n → ℕ)) (T T' : Finset (Fin n → ℕ))
    (hT : T ⊆ s.biUnion X) (hT' : T' ⊆ t.biUnion Y) :
    cnt k T T' ≤ ∑ a ∈ s, ∑ b ∈ t, cnt k (X a) (Y b) := by
  classical
  unfold cnt
  calc _ ≤ (((s ×ˢ t).biUnion fun ab => (X ab.1 ×ˢ Y ab.2).filter (Sol k))).card := by
        refine Finset.card_le_card fun p hp => ?_
        simp only [mem_filter, mem_product] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 (hT h1)
        obtain ⟨b, hb, hyb⟩ := mem_biUnion.1 (hT' h2)
        exact mem_biUnion.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, by
          simp only [mem_filter, mem_product]
          exact ⟨⟨hxa, hyb⟩, h3⟩⟩
    _ ≤ ∑ ab ∈ s ×ˢ t, ((X ab.1 ×ˢ Y ab.2).filter (Sol k)).card := Finset.card_biUnion_le
    _ = _ := by rw [Finset.sum_product]

/-- Reindexing by a permutation. -/
def permImg {n : ℕ} (τ : Equiv.Perm (Fin n)) (T : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) :=
  T.image fun y => y ∘ τ

theorem vinoPow_comp {n : ℕ} (τ : Equiv.Perm (Fin n)) (y : Fin n → ℕ) (j : ℕ) :
    vinoPow n (y ∘ τ) j = vinoPow n y j := by
  unfold vinoPow
  exact Equiv.sum_comp τ (fun i => y i ^ j)

theorem permImg_inj {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Function.Injective fun y : Fin n → ℕ => y ∘ τ := by
  intro y z h
  funext i
  have := congrFun h (τ.symm i)
  simpa using this

theorem cnt_permImg {n : ℕ} (k : ℕ) (τ τ' : Equiv.Perm (Fin n)) (T T' : Finset (Fin n → ℕ)) :
    cnt k (permImg τ T) (permImg τ' T') = cnt k T T' := by
  unfold cnt
  symm
  refine Finset.card_bij (fun p _ => (p.1 ∘ τ, p.2 ∘ τ')) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, permImg, mem_image] at hp ⊢
    refine ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, fun j hj => ?_⟩
    rw [vinoPow_comp, vinoPow_comp]
    exact hp.2 j hj
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (permImg_inj τ h.1) (permImg_inj τ' h.2)
  · intro p hp
    simp only [mem_filter, mem_product, permImg, mem_image] at hp
    obtain ⟨⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩, h⟩ := hp
    refine ⟨(y, z), ?_, Prod.ext hy' hz'⟩
    obtain ⟨p1, p2⟩ := p
    simp only at hy' hz'
    subst hy' hz'
    simp only [mem_filter, mem_product]
    refine ⟨⟨hy, hz⟩, fun j hj => ?_⟩
    have := h j hj
    rwa [vinoPow_comp, vinoPow_comp] at this

/-! ### Concatenation of tuples -/

/-- All concatenations of a tuple of `T₁` with a tuple of `T₂`. -/
def appendSet {a b : ℕ} (T₁ : Finset (Fin a → ℕ)) (T₂ : Finset (Fin b → ℕ)) :
    Finset (Fin (a + b) → ℕ) :=
  (T₁ ×ˢ T₂).image fun p => Fin.append p.1 p.2

theorem append_injective (a b : ℕ) :
    Function.Injective fun p : (Fin a → ℕ) × (Fin b → ℕ) => Fin.append p.1 p.2 :=
  (Fin.appendEquiv a b).injective

theorem sum_appendSet {a b : ℕ} {β : Type*} [AddCommMonoid β] (T₁ : Finset (Fin a → ℕ))
    (T₂ : Finset (Fin b → ℕ)) (f : (Fin (a + b) → ℕ) → β) :
    ∑ y ∈ appendSet T₁ T₂, f y = ∑ x ∈ T₁, ∑ w ∈ T₂, f (Fin.append x w) := by
  unfold appendSet
  rw [Finset.sum_image (fun p _ q _ h => append_injective a b h), Finset.sum_product]

theorem mem_appendSet {a b : ℕ} {T₁ : Finset (Fin a → ℕ)} {T₂ : Finset (Fin b → ℕ)}
    {y : Fin (a + b) → ℕ} :
    y ∈ appendSet T₁ T₂ ↔
      (fun i => y (Fin.castAdd b i)) ∈ T₁ ∧ (fun i => y (Fin.natAdd a i)) ∈ T₂ := by
  unfold appendSet
  rw [mem_image]
  constructor
  · rintro ⟨⟨x, w⟩, hxw, rfl⟩
    rw [mem_product] at hxw
    simpa using hxw
  · rintro ⟨h1, h2⟩
    exact ⟨(fun i => y (Fin.castAdd b i), fun i => y (Fin.natAdd a i)), mem_product.2 ⟨h1, h2⟩,
      by simp [Fin.append_castAdd_natAdd]⟩

theorem vinoPow_append {a b : ℕ} (x : Fin a → ℕ) (w : Fin b → ℕ) (j : ℕ) :
    vinoPow (a + b) (Fin.append x w) j = vinoPow a x j + vinoPow b w j := by
  unfold vinoPow
  rw [Fin.sum_univ_add]
  simp

theorem vinoBox_add (a b P : ℕ) : vinoBox (a + b) P = appendSet (vinoBox a P) (vinoBox b P) := by
  ext y
  rw [mem_appendSet]
  simp only [vinoBox, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i => h _, fun i => h _⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact h1 i
    · exact h2 i

/-! ### Fourier analysis on `(ℤ/(B+1))^k` -/

/-- `∑_{y ∈ T} e(α · (∑ y^1, …, ∑ y^k))` on the group `(ℤ/(B+1))^k`. -/
noncomputable def ftr {n : ℕ} (B k : ℕ) (T : Finset (Fin n → ℕ)) (α : Fin k → ZMod (B + 1)) : ℂ :=
  ∑ y ∈ T, ZMod.stdAddChar
    (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))

theorem char_sum {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι) (f : ι → ZMod M) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha,
      AddChar.map_add_eq_mul, ih]

theorem sum_char_pairs {n : ℕ} (B k : ℕ) (y z : Fin n → ℕ) :
    ∑ α : Fin k → ZMod (B + 1), (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))))
      = if ∀ j ∈ Icc 1 k, vinoPow n y j % (B + 1) = vinoPow n z j % (B + 1)
        then ((B + 1 : ℕ) : ℂ) ^ k else 0 := by
  classical
  have h1 : ∀ α : Fin k → ZMod (B + 1), (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))))
      = ∏ j : Fin k, ZMod.stdAddChar (α j * (((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)) -
          ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))) := by
    intro α
    rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      char_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_sub]
  simp_rw [h1]
  have hpi : (univ : Finset (Fin k → ZMod (B + 1))) =
      Fintype.piFinset fun _ => (univ : Finset (ZMod (B + 1))) := Fintype.piFinset_univ.symm
  rw [hpi, Finset.sum_prod_piFinset (univ : Finset (ZMod (B + 1)))
    (fun (j : Fin k) (a : ZMod (B + 1)) => ZMod.stdAddChar
    (a * (((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)) -
      ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))))]
  have h2 : ∀ j : Fin k, ∑ a : ZMod (B + 1), ZMod.stdAddChar (a * (((vinoPow n y ((j : ℕ) + 1) :
      ℕ) : ZMod (B + 1)) - ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))) =
      if ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)) = ((vinoPow n z ((j : ℕ) + 1) : ℕ) :
        ZMod (B + 1)) then ((B + 1 : ℕ) : ℂ) else 0 := by
    intro j
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (B + 1))]
    simp only [sub_eq_zero, ZMod.card]
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have := h ⟨j - 1, by omega⟩ (mem_univ _)
    simp only [show j - 1 + 1 = j by omega] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · intro h j _
    have := h ((j : ℕ) + 1) (by rw [Finset.mem_Icc]; omega)
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 this

/-- Exact orthogonality: `M^k · #{(y, z) ∈ T × T' : power sums agree} = ∑_α T̂(α) conj T̂'(α)`
as soon as all power sums are `≤ M - 1`. -/
theorem orth {n : ℕ} (B k : ℕ) (T T' : Finset (Fin n → ℕ))
    (hT : ∀ y ∈ T, ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B)
    (hT' : ∀ y ∈ T', ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B) :
    ((cnt k T T' : ℕ) : ℂ) * ((B + 1 : ℕ) : ℂ) ^ k =
      ∑ α : Fin k → ZMod (B + 1), ftr B k T α * (starRingEnd ℂ) (ftr B k T' α) := by
  classical
  have h1 : ∀ α : Fin k → ZMod (B + 1), ftr B k T α * (starRingEnd ℂ) (ftr B k T' α) =
      ∑ y ∈ T, ∑ z ∈ T', (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) :
        ZMod (B + 1))))) := by
    intro α
    unfold ftr
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [AddChar.map_neg_eq_conj]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y ∈ T, ∑ α : Fin k → ZMod (B + 1), ∑ z ∈ T', (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) :
        ZMod (B + 1))))) = ∑ z ∈ T', (if Sol k (y, z) then ((B + 1 : ℕ) : ℂ) ^ k else 0) := by
    intro y hy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [sum_char_pairs]
    refine if_congr ?_ rfl rfl
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hT y hy j hj)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hT' z hz j hj))]
  rw [Finset.sum_congr rfl h2, cnt, Finset.card_filter, Finset.sum_product]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

theorem cnt_mul_le {n : ℕ} (B k : ℕ) (T T' : Finset (Fin n → ℕ))
    (hT : ∀ y ∈ T, ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B)
    (hT' : ∀ y ∈ T', ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B) :
    (cnt k T T' : ℝ) * ((B : ℝ) + 1) ^ k ≤
      ∑ α : Fin k → ZMod (B + 1), ‖ftr B k T α‖ * ‖ftr B k T' α‖ := by
  have h := congrArg norm (orth B k T T' hT hT')
  rw [norm_mul, norm_pow] at h
  simp only [Complex.norm_natCast, Complex.norm_natCast] at h
  push_cast at h
  rw [h]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [norm_mul, RCLike.norm_conj]

theorem cnt_diag {n : ℕ} (B k : ℕ) (T : Finset (Fin n → ℕ))
    (hT : ∀ y ∈ T, ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B) :
    (cnt k T T : ℝ) * ((B : ℝ) + 1) ^ k = ∑ α : Fin k → ZMod (B + 1), ‖ftr B k T α‖ ^ 2 := by
  have h := orth B k T T hT hT
  have h2 : ∀ α : Fin k → ZMod (B + 1), ftr B k T α * (starRingEnd ℂ) (ftr B k T α) =
      ((‖ftr B k T α‖ ^ 2 : ℝ) : ℂ) := by
    intro α
    rw [Complex.mul_conj']
    push_cast
    rfl
  simp_rw [h2] at h
  have h3 : (((cnt k T T : ℝ) * ((B : ℝ) + 1) ^ k : ℝ) : ℂ) =
      ((∑ α : Fin k → ZMod (B + 1), ‖ftr B k T α‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    push_cast at h
    exact h
  exact_mod_cast h3

/-- The one-variable exponential sum over a set `C` of integers. -/
noncomputable def S1 (B k : ℕ) (C : Finset ℕ) (α : Fin k → ZMod (B + 1)) : ℂ :=
  ∑ x ∈ C, ZMod.stdAddChar (∑ j : Fin k, α j * ((x : ZMod (B + 1)) ^ ((j : ℕ) + 1)))

theorem ftr_append {a b : ℕ} (B k : ℕ) (T₁ : Finset (Fin a → ℕ)) (T₂ : Finset (Fin b → ℕ))
    (α : Fin k → ZMod (B + 1)) :
    ftr B k (appendSet T₁ T₂) α = ftr B k T₁ α * ftr B k T₂ α := by
  unfold ftr
  rw [sum_appendSet, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vinoPow_append]
  push_cast
  ring

theorem ftr_pi {n : ℕ} (B k : ℕ) (C : Fin n → Finset ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (Fintype.piFinset C) α = ∏ i, S1 B k (C i) α := by
  unfold ftr S1
  rw [Finset.prod_univ_sum C (fun i x => ZMod.stdAddChar
    (∑ j : Fin k, α j * ((x : ZMod (B + 1)) ^ ((j : ℕ) + 1))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← char_sum]
  congr 1
  unfold vinoPow
  simp only [Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
  exact Finset.sum_comm

theorem ftr_vinoBox (B k n P : ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (vinoBox n P) α = S1 B k (Icc 1 P) α ^ n := by
  unfold vinoBox
  rw [ftr_pi]
  simp

/-! ### Counting lemmas -/

theorem shift_pow {n : ℕ} (k : ℕ) (y z : Fin n → ℕ) (t : ℤ)
    (h : ∀ j ∈ Icc 1 k, vinoPow n y j = vinoPow n z j) (m : ℕ) (hm : m ∈ Icc 1 k) :
    ∑ i, ((y i : ℤ) - t) ^ m = ∑ i, ((z i : ℤ) - t) ^ m := by
  have key : ∀ w : Fin n → ℕ, ∑ i, ((w i : ℤ) - t) ^ m =
      ∑ r ∈ range (m + 1), (∑ i, (w i : ℤ) ^ r) * ((-t) ^ (m - r) * (m.choose r : ℤ)) := by
    intro w
    simp_rw [sub_eq_add_neg, add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, key]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [Finset.mem_Icc] at hm
  congr 1
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have := h r (by rw [Finset.mem_Icc]; omega)
    unfold vinoPow at this
    exact_mod_cast this

/-- The residue class of `t` modulo `p` inside `[1, P]`. -/
def cls (p P : ℕ) (t : ℤ) : Finset ℕ := (Icc 1 P).filter fun x => (p : ℤ) ∣ (x : ℤ) - t

/-- The "digit" `(x - t) / p`. -/
def dig (p : ℕ) (t : ℤ) (x : ℕ) : ℕ := (((x : ℤ) - t) / p).toNat

/-- The hypotheses on the pair `(p, t)`. -/
def Good (p : ℕ) (t : ℤ) : Prop := 0 < p ∧ -(p : ℤ) ≤ t ∧ t ≤ 0

theorem cls_dig {p P : ℕ} {t : ℤ} (hg : Good p t) {x : ℕ}
    (hx : x ∈ cls p P t) :
    (x : ℤ) = t + p * (dig p t x : ℤ) ∧ 1 ≤ dig p t x ∧ dig p t x ≤ P / p + 1 := by
  obtain ⟨hp, ht, ht0⟩ := hg
  unfold cls at hx
  rw [mem_filter, Finset.mem_Icc] at hx
  obtain ⟨⟨hx1, hx2⟩, hd⟩ := hx
  obtain ⟨c, hc⟩ := hd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hc1 : 1 ≤ c := by
    by_contra hlt
    have hlt : c < 1 := not_le.1 hlt
    have : (p : ℤ) * c ≤ 0 := by nlinarith
    omega
  have hdig : dig p t x = c.toNat := by
    unfold dig
    rw [hc, Int.mul_ediv_cancel_left _ hp'.ne']
  have hcn : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdig, hcn]
    linarith
  · rw [hdig]
    omega
  · rw [hdig]
    have h1 : (p : ℤ) * c ≤ P + p := by
      have : (x : ℤ) ≤ P := by exact_mod_cast hx2
      linarith
    have h2 : c.toNat * p ≤ P + p := by
      have : ((c.toNat * p : ℕ) : ℤ) ≤ ((P + p : ℕ) : ℤ) := by
        push_cast
        rw [hcn]
        linarith
      exact_mod_cast this
    have h3 : c.toNat ≤ (P + p) / p := (Nat.le_div_iff_mul_le hp).2 h2
    rwa [Nat.add_div_right _ hp] at h3

theorem dig_inj {p P : ℕ} {t : ℤ} (hg : Good p t) {x x' : ℕ} (hx : x ∈ cls p P t)
    (hx' : x' ∈ cls p P t) (h : dig p t x = dig p t x') : x = x' := by
  have h1 := (cls_dig hg hx).1
  have h2 := (cls_dig hg hx').1
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

theorem digit_sum {n p P : ℕ} {t : ℤ} (hg : Good p t) {y : Fin n → ℕ}
    (hy : ∀ i, y i ∈ cls p P t) (m : ℕ) :
    ∑ i, ((y i : ℤ) - t) ^ m = (p : ℤ) ^ m * ∑ i, ((dig p t (y i) : ℕ) : ℤ) ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow]
  congr 1
  have := (cls_dig hg (hy i)).1
  linarith

theorem digit_sol {n p P : ℕ} {t : ℤ} (hg : Good p t) (k : ℕ) {y z : Fin n → ℕ}
    (hy : ∀ i, y i ∈ cls p P t) (hz : ∀ i, z i ∈ cls p P t) (hs : Sol k (y, z)) :
    Sol k (fun i => dig p t (y i), fun i => dig p t (z i)) := by
  intro j hj
  have h := shift_pow k y z t hs j hj
  rw [digit_sum hg hy, digit_sum hg hz] at h
  have hp : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg.1.ne')
  have h2 := mul_left_cancel₀ hp h
  unfold vinoPow
  exact_mod_cast h2

theorem cnt_cls_le (k ℓ p P : ℕ) {t : ℤ} (hg : Good p t) :
    cnt k (Fintype.piFinset fun _ : Fin ℓ => cls p P t)
      (Fintype.piFinset fun _ : Fin ℓ => cls p P t) ≤ vinoJ ℓ k (P / p + 1) := by
  rw [cnt_vinoJ]
  unfold cnt
  refine Finset.card_le_card_of_injOn
    (fun pr => ((fun i => dig p t (pr.1 i)), (fun i => dig p t (pr.2 i)))) ?_ ?_
  · intro pr hpr
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hpr ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpr
    refine ⟨⟨?_, ?_⟩, digit_sol hg k h1 h2 h3⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h1 i)).2.1, (cls_dig hg (h1 i)).2.2⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h2 i)).2.1, (cls_dig hg (h2 i)).2.2⟩
  · intro pr hpr pr' hpr' h
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset,
      Prod.mk.injEq] at hpr hpr' h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact dig_inj hg (hpr.1.1 i) (hpr'.1.1 i) (congrFun h.1 i)
    · exact dig_inj hg (hpr.1.2 i) (hpr'.1.2 i) (congrFun h.2 i)

/-- The inhomogeneous system satisfied by the tails. -/
abbrev Sol2 {a b : ℕ} (k : ℕ) (x x' : Fin a → ℕ) (q : (Fin b → ℕ) × (Fin b → ℕ)) : Prop :=
  ∀ j ∈ Icc 1 k, vinoPow a x j + vinoPow b q.1 j = vinoPow a x' j + vinoPow b q.2 j

theorem cnt_appendSet {a b : ℕ} (k : ℕ) (A A' : Finset (Fin a → ℕ)) (C C' : Finset (Fin b → ℕ)) :
    cnt k (appendSet A C) (appendSet A' C') = ∑ x ∈ A, ∑ x' ∈ A',
      ((C ×ˢ C').filter (Sol2 k x x')).card := by
  unfold cnt
  rw [Finset.card_filter, Finset.sum_product]
  simp only [sum_appendSet]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  refine if_congr ?_ rfl rfl
  unfold Sol Sol2
  simp only [vinoPow_append]

theorem card_sol2_eq_vinoCount {a : ℕ} (N k q : ℕ) (x x' : Fin a → ℕ) :
    ((vinoBox N q ×ˢ vinoBox N q).filter (Sol2 k x x')).card =
      vinoCount N k q fun j => (vinoPow a x' j : ℤ) - vinoPow a x j := by
  unfold vinoCount
  congr 1
  ext p
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  constructor
  · intro h
    omega
  · intro h
    omega

theorem card_sol2_le {a : ℕ} (N k q : ℕ) (x x' : Fin a → ℕ) :
    ((vinoBox N q ×ˢ vinoBox N q).filter (Sol2 k x x')).card ≤ vinoJ N k q := by
  rw [card_sol2_eq_vinoCount]
  exact vinoCount_le_vinoJ _ _ _ _

theorem card_vinoBox (n P : ℕ) : (vinoBox n P).card = P ^ n := by
  simp [vinoBox, Fintype.card_piFinset]

/-- IK, proof of Lemma 8.24: `J_{k+N,k}(q) ≤ q^{2k} J_{N,k}(q)`. -/
theorem vinoJ_add_le (k N q : ℕ) : vinoJ (k + N) k q ≤ q ^ (2 * k) * vinoJ N k q := by
  rw [cnt_vinoJ, vinoBox_add, cnt_appendSet]
  calc _ ≤ ∑ _x ∈ vinoBox k q, ∑ _x' ∈ vinoBox k q, vinoJ N k q :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => card_sol2_le N k q x x'
    _ = _ := by
        simp only [Finset.sum_const, card_vinoBox, smul_eq_mul]
        ring

/-- The `k`-tuples in `[1, P]` that are pairwise distinct modulo `p`. -/
def Dset (k p P : ℕ) : Finset (Fin k → ℕ) :=
  (vinoBox k P).filter fun a => ∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ (a h₁ : ℤ) - a h₂

/-- The translated vector `(a - t, b - t)`. -/
def Xvec {k : ℕ} (t : ℤ) (a b : Fin k → ℕ) : Fin (k + k) → ℤ :=
  fun i => ((Fin.append a b i : ℕ) : ℤ) - t

theorem Xvec_injective (k : ℕ) (t : ℤ) :
    Function.Injective fun ab : (Fin k → ℕ) × (Fin k → ℕ) => Xvec t ab.1 ab.2 := by
  intro ab ab' h
  apply append_injective k k
  funext i
  have := congrFun h i
  simp only [Xvec] at this
  have h2 : ((Fin.append ab.1 ab.2 i : ℕ) : ℤ) = ((Fin.append ab'.1 ab'.2 i : ℕ) : ℤ) := by
    linarith
  exact_mod_cast h2

theorem sol2_tails {p P k N : ℕ} {t : ℤ} (hg : Good p t) {a b : Fin k → ℕ} {c d : Fin N → ℕ}
    (hc : ∀ i, c i ∈ cls p P t) (hd : ∀ i, d i ∈ cls p P t) (hs : Sol2 k a b (c, d))
    (m : ℕ) (hm : m ∈ Icc 1 k) :
    ∑ h, ((a h : ℤ) - t) ^ m + (p : ℤ) ^ m * ∑ i, ((dig p t (c i) : ℕ) : ℤ) ^ m =
      ∑ h, ((b h : ℤ) - t) ^ m + (p : ℤ) ^ m * ∑ i, ((dig p t (d i) : ℕ) : ℤ) ^ m := by
  have hs' : Sol k (Fin.append a c, Fin.append b d) := by
    intro j hj
    simp only [vinoPow_append]
    exact hs j hj
  have h := shift_pow k _ _ t hs' m hm
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at h
  simp only [Fin.append_left, Fin.append_right] at h
  rw [digit_sum hg hc, digit_sum hg hd] at h
  exact h

theorem tails_le {p P k N : ℕ} {t : ℤ} (hg : Good p t) (a b : Fin k → ℕ) :
    ((Fintype.piFinset (fun _ : Fin N => cls p P t) ×ˢ
      Fintype.piFinset (fun _ : Fin N => cls p P t)).filter (Sol2 k a b)).card ≤
      vinoJ N k (P / p + 1) := by
  refine le_trans ?_ (vinoCount_le_vinoJ N k (P / p + 1)
    (fun m => (∑ h, ((b h : ℤ) - t) ^ m - ∑ h, ((a h : ℤ) - t) ^ m) / (p : ℤ) ^ m))
  unfold vinoCount
  refine Finset.card_le_card_of_injOn
    (fun pr => ((fun i => dig p t (pr.1 i)), (fun i => dig p t (pr.2 i)))) ?_ ?_
  · intro pr hpr
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hpr ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpr
    refine ⟨⟨?_, ?_⟩, fun m hm => ?_⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h1 i)).2.1, (cls_dig hg (h1 i)).2.2⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h2 i)).2.1, (cls_dig hg (h2 i)).2.2⟩
    · have h4 := sol2_tails hg h1 h2 h3 m hm
      have hp : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg.1.ne')
      have h5 : ∑ h, ((b h : ℤ) - t) ^ m - ∑ h, ((a h : ℤ) - t) ^ m =
          (p : ℤ) ^ m * ((∑ i, ((dig p t (pr.1 i) : ℕ) : ℤ) ^ m) -
            ∑ i, ((dig p t (pr.2 i) : ℕ) : ℤ) ^ m) := by linarith
      rw [h5, Int.mul_ediv_cancel_left _ hp]
      unfold vinoPow
      push_cast
      rfl
  · intro pr hpr pr' hpr' h
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset,
      Prod.mk.injEq] at hpr hpr' h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact dig_inj hg (hpr.1.1 i) (hpr'.1.1 i) (congrFun h.1 i)
    · exact dig_inj hg (hpr.1.2 i) (hpr'.1.2 i) (congrFun h.2 i)

theorem Xvec_mem {p P k N : ℕ} {t : ℤ} (hg : Good p t) {a b : Fin k → ℕ}
    (ha : a ∈ Dset k p P) (hb : b ∈ Dset k p P)
    (hne : ((Fintype.piFinset (fun _ : Fin N => cls p P t) ×ˢ
      Fintype.piFinset (fun _ : Fin N => cls p P t)).filter (Sol2 k a b)).Nonempty) :
    Xvec t a b ∈ vinoPadicSet k p P (-t) := by
  obtain ⟨⟨c, d⟩, hcd⟩ := hne
  simp only [mem_filter, mem_product, Fintype.mem_piFinset] at hcd
  obtain ⟨⟨hc, hd⟩, hs⟩ := hcd
  unfold Dset at ha hb
  rw [mem_filter] at ha hb
  have haB : ∀ i, a i ∈ Icc 1 P := by
    have := ha.1
    simpa [vinoBox, Fintype.mem_piFinset] using this
  have hbB : ∀ i, b i ∈ Icc 1 P := by
    have := hb.1
    simpa [vinoBox, Fintype.mem_piFinset] using this
  unfold vinoPadicSet
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_, fun m hm => ?_⟩
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) i
    · have := haB h
      rw [Finset.mem_Icc] at this
      simp only [Xvec, Fin.append_left, Finset.mem_Ioc]
      omega
    · have := hbB h
      rw [Finset.mem_Icc] at this
      simp only [Xvec, Fin.append_right, Finset.mem_Ioc]
      omega
  · intro h₁ h₂ hne
    simp only [Xvec, Fin.append_left]
    have := ha.2 h₁ h₂ hne
    rwa [show ((a h₁ : ℤ) - t) - ((a h₂ : ℤ) - t) = (a h₁ : ℤ) - a h₂ by ring]
  · have h4 := sol2_tails hg hc hd hs m hm
    simp only [Xvec, Fin.append_left, Fin.append_right]
    refine ⟨∑ i, ((dig p t (d i) : ℕ) : ℤ) ^ m - ∑ i, ((dig p t (c i) : ℕ) : ℤ) ^ m, ?_⟩
    rw [Finset.sum_sub_distrib]
    linarith

/-- IK (8.84): the count for the tuples with distinct first `k` residues. -/
theorem cnt_head_le (k N p P : ℕ) {t : ℤ} (hg : Good p t) :
    cnt k (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => cls p P t))
      (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => cls p P t)) ≤
      (vinoPadicSet k p P (-t)).card * vinoJ N k (P / p + 1) := by
  rw [cnt_appendSet]
  have hle : ∀ a ∈ Dset k p P, ∀ b ∈ Dset k p P,
      ((Fintype.piFinset (fun _ : Fin N => cls p P t) ×ˢ
        Fintype.piFinset (fun _ : Fin N => cls p P t)).filter (Sol2 k a b)).card ≤
      if Xvec t a b ∈ vinoPadicSet k p P (-t) then vinoJ N k (P / p + 1) else 0 := by
    intro a ha b hb
    split_ifs with hmem
    · exact tails_le hg a b
    · rw [Nat.le_zero, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      exact fun hne => hmem (Xvec_mem hg ha hb hne)
  set J := vinoJ N k (P / p + 1) with hJ
  set PS := vinoPadicSet k p P (-t) with hPS
  refine le_trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hle a ha b hb) ?_
  rw [← Finset.sum_product' (f := fun a b => if Xvec t a b ∈ PS then J else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  refine Finset.card_le_card_of_injOn (fun ab => Xvec t ab.1 ab.2) ?_ ?_
  · intro ab hab
    simp only [Finset.mem_coe, mem_filter] at hab ⊢
    exact hab.2
  · intro ab _ ab' _ h
    exact Xvec_injective k t h

/-! ### Residue classes modulo `p` -/

/-- The integers of `[1, P]` in the class `u` modulo `p`. -/
def clsZ (p P : ℕ) [NeZero p] (u : ZMod p) : Finset ℕ := cls p P ((u.val : ℤ) - p)

theorem good_clsZ (p : ℕ) [NeZero p] (u : ZMod p) : Good p ((u.val : ℤ) - p) := by
  have h := ZMod.val_lt u
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne p), by omega, by omega⟩

theorem mem_clsZ {p P : ℕ} [NeZero p] {u : ZMod p} {x : ℕ} :
    x ∈ clsZ p P u ↔ x ∈ Icc 1 P ∧ (x : ZMod p) = u := by
  unfold clsZ cls
  rw [mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
  simp [sub_eq_zero]

theorem holder_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (Fintype.card ι : ℝ) * (∑ i, x i) ^ n ≤ (Fintype.card ι : ℝ) ^ n * ∑ i, x i ^ n := by
  rcases n with _ | n
  · simp
  · have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := x)
      (fun i _ => hx i) n
    simp only [Finset.card_univ] at h
    calc _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) ^ n * ∑ i, x i ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring

theorem prod_pair_le {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {ℓ : ℕ} (w w' : Fin ℓ → ι) :
    (∏ i, g (w i)) * ∏ i, g (w' i) ≤ ∑ u, g u ^ (2 * ℓ) := by
  obtain ⟨u0, -, hu0⟩ := Finset.exists_max_image (Finset.univ : Finset ι) g Finset.univ_nonempty
  have h1 : ∏ i, g (w i) ≤ g u0 ^ ℓ := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => g (w i))
      (g := fun _ => g u0) (fun i _ => hg _) (fun i _ => hu0 _ (mem_univ _))
    simpa using this
  have h2 : ∏ i, g (w' i) ≤ g u0 ^ ℓ := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => g (w' i))
      (g := fun _ => g u0) (fun i _ => hg _) (fun i _ => hu0 _ (mem_univ _))
    simpa using this
  calc _ ≤ g u0 ^ ℓ * g u0 ^ ℓ :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hg _) (pow_nonneg (hg _) _)
    _ = g u0 ^ (2 * ℓ) := by rw [← pow_add]; ring_nf
    _ ≤ _ := Finset.single_le_sum (f := fun u => g u ^ (2 * ℓ)) (fun u _ => pow_nonneg (hg u) _)
          (mem_univ u0)

theorem clsZ_eq (p P : ℕ) [NeZero p] (u : ZMod p) :
    clsZ p P u = (Icc 1 P).filter fun x : ℕ => (x : ZMod p) = u := by
  ext x
  rw [mem_clsZ, mem_filter]

theorem S1_sum_clsZ (B k p P : ℕ) [NeZero p] (α : Fin k → ZMod (B + 1)) :
    S1 B k (Icc 1 P) α = ∑ u : ZMod p, S1 B k (clsZ p P u) α := by
  unfold S1
  rw [← Finset.sum_fiberwise (s := Icc 1 P) (g := fun x : ℕ => (x : ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [clsZ_eq]

theorem vinoPow_le {P n k : ℕ} (hP : 1 ≤ P) {y : Fin n → ℕ} (hy : y ∈ vinoBox n P) {j : ℕ}
    (hj : j ∈ Icc 1 k) : vinoPow n y j ≤ n * P ^ k := by
  rw [Finset.mem_Icc] at hj
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  unfold vinoPow
  calc ∑ i, y i ^ j ≤ ∑ _i : Fin n, P ^ k := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc y i ^ j ≤ P ^ j := Nat.pow_le_pow_left (hy i).2 j
          _ ≤ P ^ k := Nat.pow_le_pow_right hP hj.2
    _ = n * P ^ k := by simp

/-- Tuples with distinct first `k` residues. -/
def T0 (k N p P : ℕ) : Finset (Fin (k + N) → ℕ) := appendSet (Dset k p P) (vinoBox N P)

theorem Dset_subset (k p P : ℕ) : Dset k p P ⊆ vinoBox k P := Finset.filter_subset _ _

theorem T0_subset (k N p P : ℕ) : T0 k N p P ⊆ vinoBox (k + N) P := by
  intro y hy
  rw [vinoBox_add]
  unfold T0 at hy
  rw [mem_appendSet] at hy ⊢
  exact ⟨Dset_subset k p P hy.1, hy.2⟩

theorem ftr_T0 (B k N p P : ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (T0 k N p P) α = ftr B k (Dset k p P) α * S1 B k (Icc 1 P) α ^ N := by
  unfold T0
  rw [ftr_append, ftr_vinoBox]

theorem ftr_Tu (B k N p P : ℕ) (C : Finset ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => C)) α =
      ftr B k (Dset k p P) α * S1 B k C α ^ N := by
  rw [ftr_append, ftr_pi]
  simp

theorem Tu_subset (k N p P : ℕ) {C : Finset ℕ} (hC : C ⊆ Icc 1 P) :
    appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => C) ⊆ vinoBox (k + N) P := by
  intro y hy
  rw [vinoBox_add]
  rw [mem_appendSet] at hy ⊢
  refine ⟨Dset_subset k p P hy.1, ?_⟩
  have := hy.2
  simp only [vinoBox, Fintype.mem_piFinset] at this ⊢
  exact fun i => hC (this i)

theorem norm_mul_pow_sq (N : ℕ) (z w : ℂ) : ‖z * w ^ N‖ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ (2 * N) := by
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
  ring_nf

/-- IK Lemma 8.24, class one: the Hölder step and `p`-adic count. -/
theorem cnt_T0_le (hpad : VinoPadic) (k N p P : ℕ) (hpp : p.Prime) (hkp : k < p) (hP : 1 ≤ P) :
    (cnt k (T0 k N p P) (T0 k N p P) : ℝ) ≤ (p : ℝ) ^ (2 * N) *
      ((k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k / (p : ℝ) ^ (k * (k + 1) / 2)) *
        (vinoJ N k (P / p + 1) : ℝ) := by
  have : NeZero p := ⟨hpp.ne_zero⟩
  set B := (k + N) * P ^ k with hB
  have hpos : (0 : ℝ) < ((B : ℝ) + 1) ^ k := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  set Kb : ℝ := (k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k /
    (p : ℝ) ^ (k * (k + 1) / 2) with hKb
  set J : ℝ := (vinoJ N k (P / p + 1) : ℝ) with hJ
  have hbnd0 : ∀ y ∈ T0 k N p P, ∀ j ∈ Icc 1 k, vinoPow (k + N) y j ≤ B :=
    fun y hy j hj => vinoPow_le hP (T0_subset k N p P hy) hj
  have hbndu : ∀ u : ZMod p, ∀ y ∈ appendSet (Dset k p P)
      (Fintype.piFinset fun _ : Fin N => clsZ p P u), ∀ j ∈ Icc 1 k,
      vinoPow (k + N) y j ≤ B := by
    intro u y hy j hj
    refine vinoPow_le hP (Tu_subset k N p P ?_ hy) hj
    intro x hx
    exact (mem_clsZ.1 hx).1
  have hu : ∀ u : ZMod p, (cnt k (appendSet (Dset k p P)
      (Fintype.piFinset fun _ : Fin N => clsZ p P u))
      (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) ≤ Kb * J := by
    intro u
    have h1 : cnt k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u))
        (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) ≤
        (vinoPadicSet k p P (-((u.val : ℤ) - p))).card * vinoJ N k (P / p + 1) :=
      cnt_head_le k N p P (good_clsZ p u)
    have h2 := hpad k p P (-((u.val : ℤ) - p)) hpp hkp
    generalize (-((u.val : ℤ) - p)) = X at h1 h2
    have h3 : (cnt k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u))
        (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) ≤
        ((vinoPadicSet k p P X).card : ℝ) * J := by
      rw [hJ]
      exact_mod_cast h1
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have key : ∀ α : Fin k → ZMod (B + 1), (p : ℝ) * ‖ftr B k (T0 k N p P) α‖ ^ 2 ≤
      (p : ℝ) ^ (2 * N) * ∑ u : ZMod p, ‖ftr B k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 := by
    intro α
    rw [ftr_T0]
    simp_rw [ftr_Tu, norm_mul_pow_sq]
    have hS : ‖S1 B k (Icc 1 P) α‖ ≤ ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ := by
      rw [S1_sum_clsZ B k p P α]
      exact norm_sum_le _ _
    have hH := holder_sum (fun u : ZMod p => ‖S1 B k (clsZ p P u) α‖) (fun u => norm_nonneg _)
      (2 * N)
    rw [ZMod.card] at hH
    have hF : 0 ≤ ‖ftr B k (Dset k p P) α‖ ^ 2 := sq_nonneg _
    calc (p : ℝ) * (‖ftr B k (Dset k p P) α‖ ^ 2 * ‖S1 B k (Icc 1 P) α‖ ^ (2 * N))
        ≤ (p : ℝ) * (‖ftr B k (Dset k p P) α‖ ^ 2 *
          (∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖) ^ (2 * N)) := by
          gcongr
      _ = ‖ftr B k (Dset k p P) α‖ ^ 2 * ((p : ℝ) *
          (∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖) ^ (2 * N)) := by ring
      _ ≤ ‖ftr B k (Dset k p P) α‖ ^ 2 * ((p : ℝ) ^ (2 * N) *
          ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ ^ (2 * N)) := by gcongr
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; simp_rw [mul_left_comm]
  have e1 := cnt_diag B k (T0 k N p P) hbnd0
  have e2 : ∀ u : ZMod p, (cnt k (appendSet (Dset k p P)
      (Fintype.piFinset fun _ : Fin N => clsZ p P u))
      (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) *
      ((B : ℝ) + 1) ^ k = ∑ α : Fin k → ZMod (B + 1), ‖ftr B k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 :=
    fun u => cnt_diag B k _ (hbndu u)
  have hsum : (p : ℝ) * ((cnt k (T0 k N p P) (T0 k N p P) : ℝ) * ((B : ℝ) + 1) ^ k) ≤
      (p : ℝ) ^ (2 * N) * ((p : ℝ) * (Kb * J) * ((B : ℝ) + 1) ^ k) := by
    rw [e1, Finset.mul_sum]
    calc _ ≤ ∑ α : Fin k → ZMod (B + 1), (p : ℝ) ^ (2 * N) * ∑ u : ZMod p,
          ‖ftr B k (appendSet (Dset k p P)
            (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 :=
          Finset.sum_le_sum fun α _ => key α
      _ = (p : ℝ) ^ (2 * N) * ∑ u : ZMod p, ∑ α : Fin k → ZMod (B + 1),
          ‖ftr B k (appendSet (Dset k p P)
            (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (p : ℝ) ^ (2 * N) * ∑ u : ZMod p, (cnt k (appendSet (Dset k p P)
          (Fintype.piFinset fun _ : Fin N => clsZ p P u))
          (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) *
          ((B : ℝ) + 1) ^ k := by
          simp_rw [e2]
      _ ≤ (p : ℝ) ^ (2 * N) * ∑ _u : ZMod p, (Kb * J) * ((B : ℝ) + 1) ^ k := by
          gcongr with u
          exact hu u
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have h2 : (cnt k (T0 k N p P) (T0 k N p P) : ℝ) * ((B : ℝ) + 1) ^ k ≤
      (p : ℝ) ^ (2 * N) * (Kb * J) * ((B : ℝ) + 1) ^ k := by
    have h3 : (p : ℝ) * ((cnt k (T0 k N p P) (T0 k N p P) : ℝ) * ((B : ℝ) + 1) ^ k) ≤
        (p : ℝ) * ((p : ℝ) ^ (2 * N) * (Kb * J) * ((B : ℝ) + 1) ^ k) := by
      refine hsum.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h3 hp0
  have h4 := le_of_mul_le_mul_right h2 hpos
  calc _ ≤ _ := h4
    _ = _ := by ring

/-! ### Class two: tuples with few residues -/

/-- Residue vectors with fewer than `k` distinct values. -/
def Uset (k ℓ p : ℕ) [NeZero p] : Finset (Fin ℓ → ZMod p) :=
  univ.filter fun w => (univ.image w).card < k

/-- Tuples in `[1, P]^ℓ` with fewer than `k` distinct residues modulo `p`. -/
def TII (k ℓ p P : ℕ) [NeZero p] : Finset (Fin ℓ → ℕ) :=
  (vinoBox ℓ P).filter fun y => (univ.image fun i => (y i : ZMod p)).card < k

theorem TII_eq (k ℓ p P : ℕ) [NeZero p] :
    TII k ℓ p P = (Uset k ℓ p).biUnion fun w => Fintype.piFinset fun i => clsZ p P (w i) := by
  ext y
  simp only [TII, Uset, mem_filter, mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset,
    mem_clsZ]
  constructor
  · rintro ⟨hy, hc⟩
    refine ⟨fun i => (y i : ZMod p), hc, fun i => ⟨?_, rfl⟩⟩
    simp only [vinoBox, Fintype.mem_piFinset] at hy
    exact hy i
  · rintro ⟨w, hw, hy⟩
    refine ⟨?_, ?_⟩
    · simp only [vinoBox, Fintype.mem_piFinset]
      exact fun i => (hy i).1
    · have : (fun i => (y i : ZMod p)) = w := funext fun i => (hy i).2
      rw [this]
      exact hw

theorem ftr_TII (B k ℓ p P : ℕ) [NeZero p] (α : Fin k → ZMod (B + 1)) :
    ftr B k (TII k ℓ p P) α = ∑ w ∈ Uset k ℓ p, ∏ i, S1 B k (clsZ p P (w i)) α := by
  rw [TII_eq]
  unfold ftr
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ => ?_
    exact ftr_pi B k (fun i => clsZ p P (w i)) α
  · intro w _ w' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Fintype.mem_piFinset, mem_clsZ] at hy hy'
    exact hne (funext fun i => (hy i).2.symm.trans (hy' i).2)

theorem card_Uset_le (k ℓ p : ℕ) [NeZero p] : (Uset k ℓ p).card ≤ k ^ ℓ * p ^ k := by
  classical
  have hsub : Uset k ℓ p ⊆ (univ : Finset ((Fin ℓ → Fin k) × (Fin k → ZMod p))).image
      (fun q => q.2 ∘ q.1) := by
    intro w hw
    simp only [Uset, mem_filter, mem_univ, true_and] at hw
    rw [mem_image]
    set V := univ.image w with hV
    have hrk : V.card ≤ k := hw.le
    let e : V ≃ Fin V.card := V.equivFin
    refine ⟨(fun i => Fin.castLE hrk (e ⟨w i, mem_image_of_mem _ (mem_univ i)⟩),
      fun j => if h : (j : ℕ) < V.card then ((e.symm ⟨j, h⟩ : V) : ZMod p) else 0),
      mem_univ _, ?_⟩
    funext i
    simp only [Function.comp_apply, Fin.val_castLE, Fin.is_lt, dite_true]
    have := e.symm_apply_apply ⟨w i, mem_image_of_mem _ (mem_univ i)⟩
    simp
  calc (Uset k ℓ p).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (univ : Finset ((Fin ℓ → Fin k) × (Fin k → ZMod p))).card := Finset.card_image_le
    _ = k ^ ℓ * p ^ k := by
        simp [Finset.card_univ, Fintype.card_prod, ZMod.card]

theorem TII_subset (k ℓ p P : ℕ) [NeZero p] : TII k ℓ p P ⊆ vinoBox ℓ P :=
  Finset.filter_subset _ _

theorem cnt_TII_le (k ℓ p P : ℕ) [NeZero p] (hP : 1 ≤ P) :
    (cnt k (TII k ℓ p P) (vinoBox ℓ P) : ℝ) ≤ ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ *
      ∑ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u)
        (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u) : ℝ) := by
  set B := ℓ * P ^ k with hB
  have hpos : (0 : ℝ) < ((B : ℝ) + 1) ^ k := by positivity
  have hb1 : ∀ y ∈ TII k ℓ p P, ∀ j ∈ Icc 1 k, vinoPow ℓ y j ≤ B :=
    fun y hy j hj => vinoPow_le hP (TII_subset k ℓ p P hy) hj
  have hb2 : ∀ y ∈ vinoBox ℓ P, ∀ j ∈ Icc 1 k, vinoPow ℓ y j ≤ B :=
    fun y hy j hj => vinoPow_le hP hy hj
  have hbu : ∀ u : ZMod p, ∀ y ∈ (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u),
      ∀ j ∈ Icc 1 k, vinoPow ℓ y j ≤ B := by
    intro u y hy j hj
    refine vinoPow_le hP ?_ hj
    simp only [vinoBox, Fintype.mem_piFinset] at hy ⊢
    exact fun i => (mem_clsZ.1 (hy i)).1
  have h1 := cnt_mul_le B k _ _ hb1 hb2
  have hpt : ∀ α : Fin k → ZMod (B + 1), ‖ftr B k (TII k ℓ p P) α‖ *
      ‖ftr B k (vinoBox ℓ P) α‖ ≤ ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ *
        ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) := by
    intro α
    set g : ZMod p → ℝ := fun u => ‖S1 B k (clsZ p P u) α‖ with hg
    have hg0 : ∀ u, 0 ≤ g u := fun u => norm_nonneg _
    have hA : ‖ftr B k (TII k ℓ p P) α‖ ≤ ∑ w ∈ Uset k ℓ p, ∏ i, g (w i) := by
      rw [ftr_TII]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [norm_prod]
    have hB' : ‖ftr B k (vinoBox ℓ P) α‖ ≤ ∑ w' : Fin ℓ → ZMod p, ∏ i, g (w' i) := by
      rw [ftr_vinoBox, norm_pow]
      have hS : ‖S1 B k (Icc 1 P) α‖ ≤ ∑ u : ZMod p, g u := by
        rw [S1_sum_clsZ B k p P α]
        exact norm_sum_le _ _
      refine (pow_le_pow_left₀ (norm_nonneg _) hS ℓ).trans (le_of_eq ?_)
      rw [Finset.sum_pow', Fintype.piFinset_univ]
    calc _ ≤ (∑ w ∈ Uset k ℓ p, ∏ i, g (w i)) * ∑ w' : Fin ℓ → ZMod p, ∏ i, g (w' i) :=
          mul_le_mul hA hB' (norm_nonneg _)
            (Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ => hg0 _)
      _ = ∑ w ∈ Uset k ℓ p, ∑ w' : Fin ℓ → ZMod p, (∏ i, g (w i)) * ∏ i, g (w' i) :=
          Finset.sum_mul_sum _ _ _ _
      _ ≤ ∑ w ∈ Uset k ℓ p, ∑ _w' : Fin ℓ → ZMod p, ∑ u : ZMod p, g u ^ (2 * ℓ) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => prod_pair_le g hg0 w w'
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
            ZMod.card, Fintype.card_fin]
          push_cast
          ring
  have h2 : ∀ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u)
      (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u) : ℝ) * ((B : ℝ) + 1) ^ k =
      ∑ α : Fin k → ZMod (B + 1), ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) := by
    intro u
    rw [cnt_diag B k _ (hbu u)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ftr_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
    rw [← pow_mul, mul_comm]
  have h3 : (cnt k (TII k ℓ p P) (vinoBox ℓ P) : ℝ) * ((B : ℝ) + 1) ^ k ≤
      ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ * (∑ u : ZMod p, (cnt k
        (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u)
        (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u) : ℝ)) * ((B : ℝ) + 1) ^ k := by
    calc _ ≤ ∑ α : Fin k → ZMod (B + 1), ‖ftr B k (TII k ℓ p P) α‖ *
          ‖ftr B k (vinoBox ℓ P) α‖ := h1
      _ ≤ ∑ α : Fin k → ZMod (B + 1), ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ *
          ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) :=
          Finset.sum_le_sum fun α _ => hpt α
      _ = ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ * ∑ u : ZMod p,
          ∑ α : Fin k → ZMod (B + 1), ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          simp_rw [← h2]
          rw [← Finset.sum_mul]
          ring
  exact le_of_mul_le_mul_right h3 hpos

/-! ### Class one: tuples with at least `k` distinct residues -/

/-- Tuples in `[1, P]^ℓ` with at least `k` distinct residues modulo `p`. -/
def TI (k ℓ p P : ℕ) [NeZero p] : Finset (Fin ℓ → ℕ) :=
  (vinoBox ℓ P).filter fun y => ¬ (univ.image fun i => (y i : ZMod p)).card < k

theorem TI_subset (k ℓ p P : ℕ) [NeZero p] : TI k ℓ p P ⊆ vinoBox ℓ P :=
  Finset.filter_subset _ _

theorem cnt_split (k ℓ p P : ℕ) [NeZero p] :
    vinoJ ℓ k P ≤ cnt k (TI k ℓ p P) (TI k ℓ p P) + 2 * cnt k (TII k ℓ p P) (vinoBox ℓ P) := by
  rw [cnt_vinoJ]
  have h3 : cnt k (vinoBox ℓ P) (TII k ℓ p P) = cnt k (TII k ℓ p P) (vinoBox ℓ P) :=
    cnt_comm k _ _
  have : cnt k (vinoBox ℓ P) (vinoBox ℓ P) ≤ cnt k (TI k ℓ p P) (TI k ℓ p P) +
      cnt k (TII k ℓ p P) (vinoBox ℓ P) + cnt k (vinoBox ℓ P) (TII k ℓ p P) := by
    unfold cnt
    have hsub : (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (Sol k) ⊆
        ((TI k ℓ p P ×ˢ TI k ℓ p P).filter (Sol k) ∪
          (TII k ℓ p P ×ˢ vinoBox ℓ P).filter (Sol k)) ∪
          (vinoBox ℓ P ×ˢ TII k ℓ p P).filter (Sol k) := by
      intro q hq
      simp only [mem_filter, mem_product, mem_union] at hq ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq
      by_cases hy : q.1 ∈ TII k ℓ p P
      · exact Or.inl (Or.inr ⟨⟨hy, h2⟩, h3⟩)
      · by_cases hz : q.2 ∈ TII k ℓ p P
        · exact Or.inr ⟨⟨h1, hz⟩, h3⟩
        · refine Or.inl (Or.inl ⟨⟨?_, ?_⟩, h3⟩)
          · simp only [TI, TII, mem_filter] at hy ⊢
            exact ⟨h1, fun h => hy ⟨h1, h⟩⟩
          · simp only [TI, TII, mem_filter] at hz ⊢
            exact ⟨h2, fun h => hz ⟨h2, h⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

theorem exists_perm_extend {k N : ℕ} (ι : Fin k → Fin (k + N)) (hι : Function.Injective ι) :
    ∃ σ : Equiv.Perm (Fin (k + N)), ∀ i, σ (Fin.castAdd N i) = ι i := by
  classical
  let f : Fin (k + N) → Fin (k + N) := fun i => if h : i.val < k then ι ⟨i, h⟩ else i
  have hf : ∀ i : Fin k, f (Fin.castAdd N i) = ι i := by
    intro i
    simp [f]
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin (k + N)) (β := Fin (k + N))
    (t := Finset.univ) (by simp) (s := (Finset.univ : Finset (Fin k)).image (Fin.castAdd N))
    (f := f) (by intro x _; simp) (by
      intro a ha b hb hab
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      rw [hf, hf] at hab
      rw [hι hab])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun i => ?_⟩
  have := hg (Fin.castAdd N i) (mem_image_of_mem _ (mem_univ i))
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  rw [this, hf]

theorem exists_iota (k N p P : ℕ) [NeZero p] {y : Fin (k + N) → ℕ} (hy : y ∈ TI k (k + N) p P) :
    ∃ ι : Fin k → Fin (k + N),
      (∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ (y (ι h₁) : ℤ) - y (ι h₂)) ∧
      ∃ σ : Equiv.Perm (Fin (k + N)), ∀ i, σ (Fin.castAdd N i) = ι i := by
  classical
  simp only [TI, mem_filter, not_lt] at hy
  set V := univ.image fun i => (y i : ZMod p) with hV
  have hcard : Fintype.card (Fin k) ≤ Fintype.card V := by
    simpa using hy.2
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hex : ∀ h : Fin k, ∃ i : Fin (k + N), (y i : ZMod p) = (emb h : ZMod p) := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.1 (emb h).2
    exact ⟨i, hi⟩
  choose ι hι using hex
  have hinj : Function.Injective fun h => (y (ι h) : ZMod p) := by
    intro a b hab
    simp only [hι] at hab
    exact emb.injective (Subtype.ext hab)
  have hι_inj : Function.Injective ι := fun a b hab => hinj (by simp [hab])
  refine ⟨ι, fun h₁ h₂ hne hd => hne (hinj ?_), exists_perm_extend ι hι_inj⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  push_cast at this
  exact sub_eq_zero.1 this

theorem comp_mem_T0 {k N p P : ℕ} {y : Fin (k + N) → ℕ} (hy : y ∈ vinoBox (k + N) P)
    {ι : Fin k → Fin (k + N)}
    (hι : ∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ (y (ι h₁) : ℤ) - y (ι h₂))
    {σ : Equiv.Perm (Fin (k + N))} (hσ : ∀ i, σ (Fin.castAdd N i) = ι i) :
    y ∘ σ ∈ T0 k N p P := by
  unfold T0
  rw [mem_appendSet]
  simp only [vinoBox, Fintype.mem_piFinset] at hy
  refine ⟨?_, ?_⟩
  · unfold Dset
    rw [mem_filter]
    refine ⟨?_, fun h₁ h₂ hne => ?_⟩
    · simp only [vinoBox, Fintype.mem_piFinset]
      exact fun i => hy _
    · simpa [Function.comp_apply, hσ] using hι h₁ h₂ hne
  · simp only [vinoBox, Fintype.mem_piFinset]
    exact fun i => hy _

theorem cnt_TI_le (k N p P : ℕ) [NeZero p] :
    cnt k (TI k (k + N) p P) (TI k (k + N) p P) ≤
      (k + N) ^ (2 * k) * cnt k (T0 k N p P) (T0 k N p P) := by
  classical
  let σs : Finset (Equiv.Perm (Fin (k + N))) :=
    (univ : Finset (Fin k → Fin (k + N))).image fun ι =>
      if h : ∃ σ : Equiv.Perm (Fin (k + N)), ∀ i, σ (Fin.castAdd N i) = ι i then
        (Classical.choose h)⁻¹ else 1
  have hcover : TI k (k + N) p P ⊆ σs.biUnion fun τ => permImg τ (T0 k N p P) := by
    intro y hy
    obtain ⟨ι, hι, hσ⟩ := exists_iota k N p P hy
    rw [mem_biUnion]
    obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Equiv.Perm (Fin (k + N)), σ0 = Classical.choose hσ := ⟨_, rfl⟩
    have hspec : ∀ i, σ0 (Fin.castAdd N i) = ι i := by
      rw [hσ0]
      exact Classical.choose_spec hσ
    refine ⟨σ0⁻¹, ?_, ?_⟩
    · refine mem_image.2 ⟨ι, mem_univ _, ?_⟩
      simp [hσ, hσ0]
    · unfold permImg
      rw [mem_image]
      refine ⟨y ∘ σ0, comp_mem_T0 (TI_subset _ _ _ _ hy) hι hspec, ?_⟩
      funext i
      simp
  have hcard : σs.card ≤ (k + N) ^ k := by
    calc σs.card ≤ (univ : Finset (Fin k → Fin (k + N))).card := Finset.card_image_le
      _ = (k + N) ^ k := by simp [Finset.card_univ]
  calc cnt k (TI k (k + N) p P) (TI k (k + N) p P)
      ≤ ∑ τ ∈ σs, ∑ τ' ∈ σs, cnt k (permImg τ (T0 k N p P)) (permImg τ' (T0 k N p P)) :=
        cnt_biUnion_le k σs σs _ _ _ _ hcover hcover
    _ = ∑ _τ ∈ σs, ∑ _τ' ∈ σs, cnt k (T0 k N p P) (T0 k N p P) := by
        simp only [cnt_permImg]
    _ = σs.card * σs.card * cnt k (T0 k N p P) (T0 k N p P) := by
        simp only [Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ (k + N) ^ k * (k + N) ^ k * cnt k (T0 k N p P) (T0 k N p P) := by gcongr
    _ = _ := by ring

/-- **IK Lemma 8.24, counting form**: for a prime `p > k` and `q = ⌊P/p⌋ + 1`,
`J_{k+N,k}(P) ≤ [ℓ^{2k} p^{2N} K + 2 k^ℓ p^{k+ℓ+1} q^{2k}] J_{N,k}(q)` where
`ℓ = k + N` and `K = k! (p^k + P)^k P^k / p^{k(k+1)/2}`. -/
theorem lemma_8_24 (hpad : VinoPadic) (k N p P : ℕ) (hpp : p.Prime) (hkp : k < p)
    (hP : 1 ≤ P) :
    (vinoJ (k + N) k P : ℝ) ≤
      (((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k /
          (p : ℝ) ^ (k * (k + 1) / 2))) +
      2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k))) * (vinoJ N k (P / p + 1) : ℝ) := by
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hsplit := cnt_split k (k + N) p P
  have h1 : (cnt k (TI k (k + N) p P) (TI k (k + N) p P) : ℝ) ≤
      ((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k /
          (p : ℝ) ^ (k * (k + 1) / 2)) * (vinoJ N k (P / p + 1) : ℝ)) := by
    have h := cnt_TI_le k N p P
    have h' : (cnt k (TI k (k + N) p P) (TI k (k + N) p P) : ℝ) ≤
        ((k + N : ℕ) : ℝ) ^ (2 * k) * (cnt k (T0 k N p P) (T0 k N p P) : ℝ) := by
      exact_mod_cast h
    refine h'.trans ?_
    gcongr
    exact cnt_T0_le hpad k N p P hpp hkp hP
  have h2 : (cnt k (TII k (k + N) p P) (vinoBox (k + N) P) : ℝ) ≤
      (k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k) * (vinoJ N k (P / p + 1) : ℝ) := by
    have h := cnt_TII_le k (k + N) p P hP
    have hU : ((Uset k (k + N) p).card : ℝ) ≤ (k : ℝ) ^ (k + N) * (p : ℝ) ^ k := by
      exact_mod_cast card_Uset_le k (k + N) p
    have hu0 : ∀ u : ZMod p, cnt k (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u)
        (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u) ≤
        (P / p + 1) ^ (2 * k) * vinoJ N k (P / p + 1) :=
      fun u => (cnt_cls_le k (k + N) p P (good_clsZ p u)).trans (vinoJ_add_le k N (P / p + 1))
    generalize P / p + 1 = q at hu0 ⊢
    have hu : ∀ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u)
        (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u) : ℝ) ≤
        (q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ) := by
      intro u
      exact_mod_cast hu0 u
    have hsum : ∑ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u)
        (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u) : ℝ) ≤
        (p : ℝ) * ((q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ)) := by
      calc _ ≤ ∑ _u : ZMod p, (q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ) :=
            Finset.sum_le_sum fun u _ => hu u
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    refine h.trans ?_
    calc _ ≤ ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k) * (p : ℝ) ^ (k + N) *
          ((p : ℝ) * ((q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ))) := by
          gcongr
      _ = _ := by ring
  have h3 : (vinoJ (k + N) k P : ℝ) ≤ (cnt k (TI k (k + N) p P) (TI k (k + N) p P) : ℝ) +
      2 * (cnt k (TII k (k + N) p P) (vinoBox (k + N) P) : ℝ) := by
    exact_mod_cast hsplit
  calc _ ≤ _ := h3
    _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by ring

/-! ### Elementary estimates -/

theorem exists_prime_between (r : ℝ) (hr : 2 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ r < p ∧ (p : ℝ) ≤ 3 * r := by
  have hn : ⌈r⌉₊ ≠ 0 := by
    rw [Ne, Nat.ceil_eq_zero, not_le]
    linarith
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈r⌉₊ hn
  refine ⟨p, hp, ?_, ?_⟩
  · have : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have h3 : (⌈r⌉₊ : ℝ) < p := by exact_mod_cast h1
    linarith
  · have h3 : (p : ℝ) ≤ 2 * (⌈r⌉₊ : ℝ) := by exact_mod_cast h2
    have h4 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith

theorem pow_le_eight_pow {k l : ℕ} (h : k * k ≤ l) : (l : ℝ) ^ k ≤ 8 ^ l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := l)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := (l : ℝ) / k with ha
  have hl : (l : ℝ) = k * a := by rw [ha]; field_simp
  have hka : (k : ℝ) ≤ a := by
    rw [ha, le_div_iff₀ hk']
    exact_mod_cast h
  have ha0 : 0 ≤ a := le_trans hk'.le hka
  have h1 : (l : ℝ) ≤ a ^ 2 := by rw [hl]; nlinarith
  have h2 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have h3 : (l : ℝ) ≤ Real.exp a ^ 2 := h1.trans (pow_le_pow_left₀ ha0 h2 2)
  have h4 : (l : ℝ) ^ k ≤ Real.exp (2 * (l : ℝ)) := by
    calc (l : ℝ) ^ k ≤ (Real.exp a ^ 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 k
      _ = Real.exp (2 * (l : ℝ)) := by
          rw [← pow_mul, ← Real.exp_nat_mul, hl]
          congr 1
          push_cast
          ring
  have h5 : Real.exp (2 * (l : ℝ)) ≤ 8 ^ l := by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_nonneg _) ?_ l
    have := Real.exp_one_lt_d9
    have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    nlinarith [Real.exp_pos 1]
  exact h4.trans h5

theorem vinoJ_mono (ℓ k : ℕ) {q Q : ℕ} (h : q ≤ Q) : vinoJ ℓ k q ≤ vinoJ ℓ k Q := by
  rw [cnt_vinoJ, cnt_vinoJ]
  refine cnt_mono k ?_ ?_ <;>
  · intro y hy
    simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
    exact fun i => ⟨(hy i).1, (hy i).2.trans h⟩

theorem vinoJ_le (ℓ k P : ℕ) : vinoJ ℓ k P ≤ P ^ (2 * ℓ) := by
  rw [cnt_vinoJ]
  unfold cnt
  calc _ ≤ (vinoBox ℓ P ×ˢ vinoBox ℓ P).card := Finset.card_filter_le _ _
    _ = P ^ (2 * ℓ) := by
        rw [Finset.card_product, card_vinoBox, ← pow_add]
        ring_nf

theorem term1_le (k N p c : ℕ) (r : ℝ) (hr0 : 0 < r) (hp1 : r ≤ p) (hp2 : (p : ℝ) ≤ 3 * r)
    (hc : c ≤ k * k + 2 * N) :
    (p : ℝ) ^ (2 * N) * ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k /
        (p : ℝ) ^ c) ≤
      (k.factorial : ℝ) * 2 ^ k * 3 ^ (k * k + 2 * N - c) * r ^ (2 * (k * k) + 2 * N - c) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hr0 hp1
  have hpk : r ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ hr0.le hp1 k
  have h1 : ((p : ℝ) ^ k + r ^ k) ^ k ≤ (2 * (p : ℝ) ^ k) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  set e := k * k + 2 * N - c with he
  have hpe : (p : ℝ) ^ (2 * N) * (p : ℝ) ^ (k * k) / (p : ℝ) ^ c = (p : ℝ) ^ e := by
    have : 2 * N + k * k = e + c := by omega
    rw [← pow_add, this, pow_add]
    field_simp
  have h2 : (p : ℝ) ^ e ≤ (3 * r) ^ e := pow_le_pow_left₀ hp0.le hp2 e
  have hfac : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have hexp : 2 * (k * k) + 2 * N - c = k * k + e := by omega
  calc (p : ℝ) ^ (2 * N) * ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k /
        (p : ℝ) ^ c)
      ≤ (p : ℝ) ^ (2 * N) * ((k.factorial : ℝ) * (2 * (p : ℝ) ^ k) ^ k * (r ^ k) ^ k /
        (p : ℝ) ^ c) := by gcongr
    _ = (k.factorial : ℝ) * 2 ^ k * (r ^ k) ^ k *
        ((p : ℝ) ^ (2 * N) * (p : ℝ) ^ (k * k) / (p : ℝ) ^ c) := by
        rw [mul_pow, ← pow_mul]
        ring
    _ = (k.factorial : ℝ) * 2 ^ k * (r ^ k) ^ k * (p : ℝ) ^ e := by rw [hpe]
    _ ≤ (k.factorial : ℝ) * 2 ^ k * (r ^ k) ^ k * (3 * r) ^ e := by gcongr
    _ = _ := by
        rw [hexp, mul_pow, pow_add, ← pow_mul]
        ring

theorem kpow_le {k ℓ g c : ℕ} (hk : 2 ≤ k) (r : ℝ) (hr : (k : ℝ) ^ 4 ≤ r)
    (hc : 2 * c = k * (k + 1)) (hg : g + k + 1 + c = ℓ) (hℓ : k * k + k ≤ ℓ) :
    (k : ℝ) ^ ℓ ≤ 3 ^ ℓ * r ^ g := by
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · have h1 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
    calc (k : ℝ) ^ ℓ ≤ 3 ^ ℓ := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 ℓ
      _ = 3 ^ ℓ * 1 := by ring
      _ ≤ 3 ^ ℓ * r ^ g := by gcongr; exact one_le_pow₀ hr1
  · have hkk : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
    have h4g : ℓ ≤ 4 * g := by nlinarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    calc (k : ℝ) ^ ℓ ≤ (k : ℝ) ^ (4 * g) := pow_le_pow_right₀ hk1 h4g
      _ = ((k : ℝ) ^ 4) ^ g := by rw [← pow_mul]
      _ ≤ r ^ g := pow_le_pow_left₀ (by positivity) hr g
      _ = 1 * r ^ g := by ring
      _ ≤ 3 ^ ℓ * r ^ g := by
          gcongr
          exact one_le_pow₀ (by norm_num)

theorem term2_le (k N p c : ℕ) (r q : ℝ) (hk : 2 ≤ k) (hN : k * k ≤ N) (hr : (k : ℝ) ^ 4 ≤ r)
    (hp1 : r ≤ p) (hp2 : (p : ℝ) ≤ 3 * r) (hq0 : 0 ≤ q) (hq : q * r ≤ 2 * r ^ k)
    (hc : 2 * c = k * (k + 1)) :
    2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p * q ^ (2 * k)) ≤
      (2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) * r ^ (2 * (k * k) + 2 * N - c) := by
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  have hr0 : 0 < r := by linarith
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hr0 hp1
  have hkk : k * k + k = 2 * c := by rw [hc]; ring
  have hk2 : k + 2 ≤ k * k := by nlinarith
  set g := N - 1 - c with hgdef
  have hg : g + k + 1 + c = k + N := by omega
  have hkp := kpow_le (k := k) (ℓ := k + N) (g := g) (c := c) hk r hr hc hg (by omega)
  have hexp : g + (k + (k + N) + 1 + 2 * (k * k)) = (2 * (k * k) + 2 * N - c) + 2 * k := by
    omega
  have hr2 : (0 : ℝ) < r ^ (2 * k) := by positivity
  refine le_of_mul_le_mul_right ?_ hr2
  have hqr : (q * r) ^ (2 * k) ≤ (2 * r ^ k) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) hq _
  have hpp : (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p ≤ (3 * r) ^ (k + (k + N) + 1) := by
    have : (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p = (p : ℝ) ^ (k + (k + N) + 1) := by
      rw [pow_succ, pow_add, pow_add, pow_add]
    rw [this]
    exact pow_le_pow_left₀ hp0.le hp2 _
  calc 2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p * q ^ (2 * k)) *
        r ^ (2 * k)
      = 2 * (k : ℝ) ^ (k + N) * ((p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p) * (q * r) ^ (2 * k) := by
        rw [mul_pow]; ring
    _ ≤ 2 * (k : ℝ) ^ (k + N) * (3 * r) ^ (k + (k + N) + 1) * (2 * r ^ k) ^ (2 * k) := by
        gcongr
    _ = 2 * (k : ℝ) ^ (k + N) * 3 ^ (k + (k + N) + 1) * 4 ^ k *
        r ^ (k + (k + N) + 1 + 2 * (k * k)) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add r (k + (k + N) + 1), show (4 : ℝ) ^ k =
          2 ^ (2 * k) by rw [pow_mul]; norm_num]
        ring_nf
    _ ≤ 2 * (3 ^ (k + N) * r ^ g) * 3 ^ (k + (k + N) + 1) * 4 ^ k *
        r ^ (k + (k + N) + 1 + 2 * (k * k)) := by gcongr
    _ = (2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) *
        r ^ (g + (k + (k + N) + 1 + 2 * (k * k))) := by
        rw [pow_add r g]; ring
    _ = _ := by rw [hexp, pow_add r (2 * (k * k) + 2 * N - c) (2 * k)]; ring

theorem const_le (k N c : ℕ) (hk : 2 ≤ k) (hN : k * k ≤ N) :
    ((k + N : ℕ) : ℝ) ^ (2 * k) * (k.factorial : ℝ) * 2 ^ k * 3 ^ (k * k + 2 * N - c) +
      2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N) ≤ (2 : ℝ) ^ (16 * (k + N)) := by
  set l := k + N with hl
  have hl1 : 1 ≤ l := by omega
  have hkl : k ≤ l := by omega
  have h8 : (l : ℝ) ^ k ≤ 2 ^ (3 * l) := by
    have := pow_le_eight_pow (k := k) (l := l) (by omega)
    rwa [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul] at this
  have h1 : (l : ℝ) ^ (2 * k) ≤ 2 ^ (6 * l) := by
    calc (l : ℝ) ^ (2 * k) = ((l : ℝ) ^ k) ^ 2 := by rw [← pow_mul]; ring_nf
      _ ≤ (2 ^ (3 * l)) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ = 2 ^ (6 * l) := by rw [← pow_mul]; ring_nf
  have h2 : (k.factorial : ℝ) ≤ 2 ^ (3 * l) := by
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ (l : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hkl) k
      _ ≤ _ := h8
  have h3 : (2 : ℝ) ^ k ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hkl
  have h4 : (3 : ℝ) ^ (k * k + 2 * N - c) ≤ 2 ^ (5 * l) := by
    calc (3 : ℝ) ^ (k * k + 2 * N - c) ≤ 3 ^ (3 * l) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 27 ^ l := by rw [pow_mul]; norm_num
      _ ≤ 32 ^ l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
      _ = 2 ^ (5 * l) := by rw [pow_mul]; norm_num
  have hA : ((l : ℕ) : ℝ) ^ (2 * k) * (k.factorial : ℝ) * 2 ^ k * 3 ^ (k * k + 2 * N - c) ≤
      2 ^ (15 * l) := by
    calc _ ≤ (2 : ℝ) ^ (6 * l) * 2 ^ (3 * l) * 2 ^ l * 2 ^ (5 * l) := by gcongr
      _ = 2 ^ (15 * l) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hB : 2 * (3 : ℝ) ^ (k + l + 1) * 4 ^ k * 3 ^ l ≤ 2 ^ (15 * l) := by
    have e1 : (3 : ℝ) ^ (k + l + 1) ≤ 3 ^ (2 * l + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (4 : ℝ) ^ k ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) hkl
    calc 2 * (3 : ℝ) ^ (k + l + 1) * 4 ^ k * 3 ^ l ≤ 2 * 3 ^ (2 * l + 1) * 4 ^ l * 3 ^ l := by
          gcongr
      _ = 6 * (108 : ℝ) ^ l := by
          rw [pow_succ, pow_mul]
          have : (108 : ℝ) ^ l = 9 ^ l * 4 ^ l * 3 ^ l := by
            rw [← mul_pow, ← mul_pow]; norm_num
          rw [this]
          ring
      _ ≤ 2 ^ (3 * l) * (2 ^ 7) ^ l := by
          gcongr
          · calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (3 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
          · norm_num
      _ = 2 ^ (10 * l) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (15 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ (2 : ℝ) ^ (15 * l) + 2 ^ (15 * l) := add_le_add hA hB
    _ = 2 ^ (15 * l + 1) := by ring
    _ ≤ 2 ^ (16 * l) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- The recursion step: IK (8.86) with the `Q = ⌈P^{1-1/k}⌉` bookkeeping. -/
theorem step_bound (hpad : VinoPadic) (k N : ℕ) (hk : 2 ≤ k) (hN : k * k ≤ N) (P : ℕ)
    (hP : k ^ (4 * k) ≤ P) :
    (vinoJ (k + N) k P : ℝ) ≤ (2 : ℝ) ^ (16 * (k + N)) *
      (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
      (vinoJ N k ⌈(P : ℝ) ^ (1 - 1 / (k : ℝ))⌉₊ : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hPk : (k : ℝ) ^ (4 * k) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : 0 < (P : ℝ) := lt_of_lt_of_le (by positivity) hPk
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (P : ℝ) := le_trans (one_le_pow₀ (by linarith)) hPk
    exact_mod_cast this
  set r : ℝ := (P : ℝ) ^ ((1 : ℝ) / k) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hPpos _
  have hrk : r ^ k = (P : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hPpos.le, one_div_mul_cancel hk0.ne',
      Real.rpow_one]
  have hr4 : (k : ℝ) ^ 4 ≤ r := by
    refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hr0.le ?_
    rw [hrk, ← pow_mul]
    exact hPk
  have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk2 4
  have hr16 : 16 ≤ r := hk4.trans hr4
  obtain ⟨p, hpp, hp1, hp2⟩ := exists_prime_between r (by linarith)
  have hkp : k < p := by
    have : (k : ℝ) < p := by
      calc (k : ℝ) ≤ (k : ℝ) ^ 4 := by
            calc (k : ℝ) = (k : ℝ) ^ 1 := by ring
              _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ r := hr4
        _ < p := hp1
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  have hL := lemma_8_24 hpad k N p P hpp hkp hP1
  -- the quantity `q`
  have hqlt : ((P / p : ℕ) : ℝ) < (P : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    have h1 : (P : ℝ) ^ (1 - 1 / (k : ℝ)) = (P : ℝ) / r := by
      rw [Real.rpow_sub hPpos, Real.rpow_one, hr, one_div]
    rw [h1]
    calc ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := Nat.cast_div_le
      _ < (P : ℝ) / r := div_lt_div_of_pos_left hPpos hr0 hp1
  have hqQ : P / p + 1 ≤ ⌈(P : ℝ) ^ (1 - 1 / (k : ℝ))⌉₊ := Nat.lt_ceil.2 hqlt
  have hqr : ((P / p + 1 : ℕ) : ℝ) * r ≤ 2 * r ^ k := by
    have h1 : ((P / p : ℕ) : ℝ) * r ≤ (P : ℝ) := by
      have : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := Nat.cast_div_le
      calc ((P / p : ℕ) : ℝ) * r ≤ (P : ℝ) / p * r := by gcongr
        _ ≤ (P : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
            exact mul_le_mul_of_nonneg_left hp1.le hPpos.le
    have h2 : r ≤ r ^ k := by
      calc r = r ^ 1 := by ring
        _ ≤ r ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    push_cast
    rw [hrk] at h2 ⊢
    nlinarith
  set c := k * (k + 1) / 2 with hcdef
  have hc : 2 * c = k * (k + 1) := two_mul_tri k
  have hcle : c ≤ k * k + 2 * N := by nlinarith
  have hq0 : (0 : ℝ) ≤ ((P / p + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := term1_le k N p c r hr0 hp1.le hp2 hcle
  have h2 := term2_le k N p c r ((P / p + 1 : ℕ) : ℝ) hk hN hr4 hp1.le hp2 hq0 hqr hc
  have h3 := const_le k N c hk hN
  have hrn : 0 ≤ r ^ (2 * (k * k) + 2 * N - c) := by positivity
  rw [← hrk] at hL
  have hbr : ((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k / (p : ℝ) ^ c)) +
      2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k)) ≤
      (2 : ℝ) ^ (16 * (k + N)) * r ^ (2 * (k * k) + 2 * N - c) := by
    calc _ ≤ ((k + N : ℕ) : ℝ) ^ (2 * k) * ((k.factorial : ℝ) * 2 ^ k *
          3 ^ (k * k + 2 * N - c) * r ^ (2 * (k * k) + 2 * N - c)) +
          (2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) *
            r ^ (2 * (k * k) + 2 * N - c) := add_le_add (by gcongr) h2
      _ = (((k + N : ℕ) : ℝ) ^ (2 * k) * (k.factorial : ℝ) * 2 ^ k *
          3 ^ (k * k + 2 * N - c) + 2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) *
            r ^ (2 * (k * k) + 2 * N - c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hrn
  have hrX : r ^ (2 * (k * k) + 2 * N - c) =
      (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    have hcR : (2 : ℝ) * c = k * (k + 1) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    nlinarith
  calc (vinoJ (k + N) k P : ℝ)
      ≤ (((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k / (p : ℝ) ^ c)) +
      2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k))) * (vinoJ N k (P / p + 1) : ℝ) := hL
    _ ≤ ((2 : ℝ) ^ (16 * (k + N)) * r ^ (2 * (k * k) + 2 * N - c)) *
        (vinoJ N k (P / p + 1) : ℝ) := mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ (16 * (k + N)) * r ^ (2 * (k * k) + 2 * N - c)) *
        (vinoJ N k ⌈(P : ℝ) ^ (1 - 1 / (k : ℝ))⌉₊ : ℝ) := by
        gcongr
        exact vinoJ_mono N k hqQ
    _ = _ := by rw [hrX]

/-! ### The induction on `m` -/

/-- The statement of `VinoMVT` for fixed `k`, `m`, with `C₁ = 2^18` and `C₂ = 4`. -/
def Claim (k m : ℕ) : Prop :=
  ∀ ℓ P : ℕ, k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (4 * (k : ℝ) * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ ((2 : ℝ) ^ 18) ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

theorem claim_zero (k : ℕ) (hk : 2 ≤ k) : Claim k 0 := by
  intro ℓ P hℓ hP
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hP0 : (0 : ℝ) < P := by
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP
  simp only [Nat.mul_zero, pow_zero, one_mul, mul_one]
  have h1 : (2 * (ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2) = ((2 * ℓ : ℕ) : ℝ) := by
    push_cast; ring
  rw [h1, Real.rpow_natCast]
  exact_mod_cast vinoJ_le ℓ k P

theorem claim_succ (hpad : VinoPadic) (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (ih : Claim k m) :
    Claim k (m + 1) := by
  intro ℓ P hℓ hP
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkl : k ≤ ℓ := by nlinarith
  obtain ⟨N, rfl⟩ : ∃ N, ℓ = k + N := ⟨ℓ - k, by omega⟩
  have hN : k * (k + m) ≤ N := by nlinarith
  have hNk : k * k ≤ N := by nlinarith
  set θ : ℝ := 1 - 1 / (k : ℝ) with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  -- the exponent `a = θ^(-(m+1))`
  set a : ℝ := θ ^ (-((m + 1 : ℕ) : ℤ)) with ha
  have ha1 : 1 ≤ a := by
    rw [ha, zpow_neg, zpow_natCast]
    exact one_le_inv₀ (pow_pos hθ0 _) |>.2 (pow_le_one₀ hθ0.le hθ1)
  have haθ : a * θ = θ ^ (-(m : ℤ)) := by
    rw [ha, ← zpow_add_one₀ hθ0.ne']
    congr 1
    push_cast
    ring
  have hP' : (k : ℝ) ^ (4 * (k : ℝ) * a) ≤ P := by simpa [ha] using hP
  have hPnat : k ^ (4 * k) ≤ P := by
    have h1 : (k : ℝ) ^ (4 * k) ≤ (k : ℝ) ^ (4 * (k : ℝ) * a) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
      push_cast
      nlinarith
    have : ((k ^ (4 * k) : ℕ) : ℝ) ≤ P := by
      push_cast
      exact h1.trans hP'
    exact_mod_cast this
  have hPpos : (1 : ℝ) ≤ P := by
    have : 1 ≤ P := le_trans (Nat.one_le_pow _ _ (by omega)) hPnat
    exact_mod_cast this
  have hstep : (vinoJ (k + N) k P : ℝ) ≤ (2 : ℝ) ^ (16 * (k + N)) *
      (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
      (vinoJ N k ⌈(P : ℝ) ^ θ⌉₊ : ℝ) := step_bound hpad k N hk hNk P hPnat
  set Q : ℕ := ⌈(P : ℝ) ^ θ⌉₊ with hQ
  have hPθ : (1 : ℝ) ≤ (P : ℝ) ^ θ := Real.one_le_rpow hPpos hθ0.le
  have hQ2 : (Q : ℝ) ≤ 2 * (P : ℝ) ^ θ := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (P : ℝ) ^ θ)
    linarith
  have hQ3 : (k : ℝ) ^ (4 * (k : ℝ) * θ ^ (-(m : ℤ))) ≤ Q := by
    calc (k : ℝ) ^ (4 * (k : ℝ) * θ ^ (-(m : ℤ))) = ((k : ℝ) ^ (4 * (k : ℝ) * a)) ^ θ := by
          rw [← Real.rpow_mul hk0.le, ← haθ]
          congr 1
          ring
      _ ≤ (P : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) hP' hθ0.le
      _ ≤ Q := Nat.le_ceil _
  have hIH := ih N Q hN hQ3
  set c : ℝ := (k : ℝ) * (k + 1) / 2 with hc
  set E : ℝ := (2 * (N : ℝ)) - c + c * θ ^ m with hE
  have hθm : θ ^ m ≤ 1 := pow_le_one₀ hθ0.le hθ1
  have hθm0 : 0 ≤ θ ^ m := pow_nonneg hθ0.le m
  have hc0 : 0 ≤ c := by positivity
  have hNk' : (k : ℝ) * k ≤ N := by exact_mod_cast hNk
  have hE0 : 0 ≤ E := by
    rw [hE]
    nlinarith
  have hE1 : E ≤ 2 * (N : ℝ) := by
    rw [hE]
    nlinarith
  have hP0 : (0 : ℝ) < P := by linarith
  have h2E : (2 : ℝ) ^ E ≤ 4 ^ N := by
    calc (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1
      _ = 4 ^ N := by
          rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            pow_mul]
          norm_num
  have hexp : (2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E =
      (2 * ((k + N : ℕ) : ℝ)) - k * (k + 1) / 2 + k * (k + 1) / 2 * θ ^ (m + 1) := by
    rw [hE, hc, pow_succ, hθ]
    push_cast
    field_simp
    ring
  have hconst : (2 : ℝ) ^ (16 * (k + N)) * ((2 : ℝ) ^ 18) ^ (N * m) * 4 ^ N ≤
      ((2 : ℝ) ^ 18) ^ ((k + N) * (m + 1)) := by
    have e1 : ((2 : ℝ) ^ 18) ^ (N * m) = 2 ^ (18 * (N * m)) := by rw [← pow_mul]
    have e2 : ((2 : ℝ) ^ 18) ^ ((k + N) * (m + 1)) = 2 ^ (18 * ((k + N) * (m + 1))) := by
      rw [← pow_mul]
    have e3 : (4 : ℝ) ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
    rw [e1, e2, e3, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le (k * m)])
  calc (vinoJ (k + N) k P : ℝ)
      ≤ (2 : ℝ) ^ (16 * (k + N)) * (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
        (vinoJ N k Q : ℝ) := hstep
    _ ≤ (2 : ℝ) ^ (16 * (k + N)) * (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
        (((2 : ℝ) ^ 18) ^ (N * m) * (Q : ℝ) ^ E) := by gcongr
    _ ≤ (2 : ℝ) ^ (16 * (k + N)) * (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
        (((2 : ℝ) ^ 18) ^ (N * m) * (2 * (P : ℝ) ^ θ) ^ E) := by
        gcongr
    _ = (2 : ℝ) ^ (16 * (k + N)) * ((2 : ℝ) ^ 18) ^ (N * m) * (2 : ℝ) ^ E *
        (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hP0.le,
          Real.rpow_add hP0 ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) (θ * E)]
        ring
    _ ≤ (2 : ℝ) ^ (16 * (k + N)) * ((2 : ℝ) ^ 18) ^ (N * m) * 4 ^ N *
        (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E) := by
        gcongr
    _ ≤ ((2 : ℝ) ^ 18) ^ ((k + N) * (m + 1)) *
        (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E) := by
        gcongr
    _ = _ := by rw [hexp]

end VinoMVT

/-- **IK Theorem 8.21** (Vinogradov's mean value theorem) from the `p`-adic count, with
`C₁ = 2^18` and `C₂ = 4`. -/
theorem vino_mvt_of_padic (hp : VinoPadic) : VinoMVT := by
  refine ⟨(2 : ℝ) ^ 18, 4, by norm_num, by norm_num, ?_⟩
  intro k m ℓ P hk _ hℓ hP
  have claim : ∀ m, VinoMVT.Claim k m := fun m =>
    Nat.rec (VinoMVT.claim_zero k hk) (fun m ih => VinoMVT.claim_succ hp k hk m ih) m
  exact claim m ℓ P hℓ hP

end Singmaster
