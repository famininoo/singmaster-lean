import OAI.NumberTheory.ABC.Count.Concentration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC
open Finsupp (weight)
open scoped Classical

def yWt (p : ℕ) {s : ℕ} (i : Count.Slot s) : ℝ :=
  if i.1 = 1 then Witt.wt p i else 0

def slotOutside (D : ℕ) (z : ℝ) : Prop := z < 45/100 * D ∨ 55/100 * D < z

def badXSlots (p s D : ℕ) (L : ℝ) : Finset (Count.Exps s) :=
  (Count.grid p s D L).filter (fun a => slotOutside D (weight (Count.xWt p) a))

def badYSlots (p s D : ℕ) (L : ℝ) : Finset (Count.Exps s) :=
  (Count.grid p s D L).filter (fun a => slotOutside D (weight (yWt p) a))

def badSlots (p s D : ℕ) (L : ℝ) : Finset (Count.Exps s) :=
  badXSlots p s D L ∪ badYSlots p s D L

@[simp] theorem mem_badSlots_iff {p s D : ℕ} {L : ℝ} {a : Count.Exps s} :
    a ∈ badSlots p s D L ↔ a ∈ Count.grid p s D L ∧
      (slotOutside D (weight (Count.xWt p) a) ∨ slotOutside D (weight (yWt p) a)) := by
  simp only [badSlots, badXSlots, badYSlots, Finset.mem_union, Finset.mem_filter]
  exact and_or_left.symm

private def swapSlotsEquiv (s : ℕ) : Count.Slot s ≃ Count.Slot s :=
  (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin s))

private def swapExps (s : ℕ) : Count.Exps s ≃+ Count.Exps s :=
  Finsupp.domCongr (swapSlotsEquiv s)

private theorem weight_swap {s : ℕ} (w : Count.Slot s → ℝ) (a : Count.Exps s) :
    weight w (swapExps s a) = weight (fun i => w (swapSlotsEquiv s i)) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_fintype _ _ (fun i => zero_smul ℕ (w i)),
    Finsupp.sum_fintype _ _ (fun i => zero_smul ℕ (w (swapSlotsEquiv s i)))]
  rw [← (swapSlotsEquiv s).sum_comp (fun i => (swapExps s a i) • w i)]
  simp only [swapExps, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

private theorem swap_mem_grid {p s D : ℕ} {L : ℝ} {a : Count.Exps s}
    (ha : a ∈ Count.grid p s D L) : swapExps s a ∈ Count.grid p s D L := by
  obtain ⟨ha1,ha2⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, ?_⟩
  · intro i
    rw [swapExps, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    exact (Finset.mem_Iic.mp ha1) ((swapSlotsEquiv s).symm i)
  · rw [weight_swap]
    exact ha2

private theorem swap_y {p s : ℕ} (a : Count.Exps s) :
    weight (Count.xWt p) (swapExps s a) = weight (yWt p) a := by
  rw [weight_swap]
  congr 2
  funext i
  obtain ⟨i,j⟩ := i
  fin_cases i <;> simp [swapSlotsEquiv, Count.xWt, yWt, Witt.wt]

private theorem badY_card_le_badX (p s D : ℕ) (L : ℝ) :
    (badYSlots p s D L).card ≤ (badXSlots p s D L).card := by
  apply Finset.card_le_card_of_injOn (swapExps s)
  · intro a ha
    obtain ⟨hg,hbad⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    exact ⟨swap_mem_grid hg, by simpa only [swap_y] using hbad⟩
  · exact (swapExps s).injective.injOn

theorem badXSlots_small {p s D : ℕ} {K L M : ℝ} (hK : 1 ≤ K)
    (h : Count.Budget p s D (1/100) K L M) :
    2*K * ((badXSlots p s D L).card : ℝ) < (Count.grid p s D L).card := by
  let T : ℝ := (D:ℝ)^2 / 100
  have hbig := h.big
  have hD : 0 < (D:ℝ) := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hK₀ : 0 ≤ K := by linarith
  let H := Count.grid p s D L
  let F (a : Count.Exps s) := K*(16*(weight (Count.xWt p) a-M)^2)
  have hlow : ∀ a ∈ badXSlots p s D L, (2*K)*T ≤ F a := by
    intro a ha
    have hb := (Finset.mem_filter.mp ha).2
    have hMlow := h.slack
    have hMhi := h.half
    have hdev : (D:ℝ)/25 ≤ |weight (Count.xWt p) a - M| := by
      rcases hb with hb | hb
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (D:ℝ)/25) (abs_nonneg _)).mpr hdev
    rw [sq_abs] at hsq
    have haux : 2*T ≤ 16*(weight (Count.xWt p) a-M)^2 := by
      dsimp [T]
      nlinarith only [hsq, sq_nonneg (D:ℝ)]
    calc
      _ = K*(2*T) := by ring
      _ ≤ F a := mul_le_mul_of_nonneg_left haux hK₀
  have hF0 (a : Count.Exps s) : 0 ≤ F a := by dsimp [F]; positivity
  have hsumLow : ((badXSlots p s D L).card:ℝ) * ((2*K)*T) ≤ ∑ a ∈ H, F a := by
    calc
      _ = ∑ _a ∈ badXSlots p s D L, (2*K)*T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ badXSlots p s D L, F a := Finset.sum_le_sum hlow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hF0 a)
  have hsumHi : ∑ a ∈ H, F a < (H.card:ℝ)*T := by
    have hg := h.gain
    change 0 < ∑ a ∈ H, ((1/100:ℝ)*D*(D-weight (Witt.wt p) a) - F a) at hg
    rw [Finset.sum_sub_distrib, sub_pos] at hg
    refine hg.trans_le ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a _
    have hw : 0 ≤ weight (Witt.wt p) a := by
      simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Witt.wt]
      positivity
    dsimp [T]
    nlinarith only [mul_nonneg hD.le hw]
  have hf := hsumLow.trans_lt hsumHi
  rw [← mul_assoc, mul_comm ((badXSlots p s D L).card:ℝ) (2*K)] at hf
  exact lt_of_mul_lt_mul_right hf hT.le

theorem badSlots_small {p s D : ℕ} {K L M : ℝ} (hK : 1 ≤ K)
    (h : Count.Budget p s D (1/100) K L M) :
    K * ((badSlots p s D L).card : ℝ) < (Count.grid p s D L).card := by
  have hc : (badSlots p s D L).card ≤ 2 * (badXSlots p s D L).card := by
    exact (Finset.card_union_le ..).trans (by have := badY_card_le_badX p s D L; omega)
  calc
    _ ≤ K * (2 * ((badXSlots p s D L).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by linarith)
    _ = _ := by ring
    _ < _ := badXSlots_small hK h

theorem exists_slot_concentration {p s D : ℕ} {K : ℝ}
    (hp : 0 < p) (hs : 2 ≤ s) (hK : 1 ≤ K)
    (hscale : 120*K ≤ ((1/100:ℝ)*Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, 0 ≤ L ∧ L ≤ s*(D:ℝ) ∧ Count.Budget p s D (1/100) K L M ∧
      K*((badSlots p s D L).card:ℝ) < (Count.grid p s D L).card := by
  obtain ⟨L,M,h⟩ := Count.exists_budget hp hs (by norm_num : (0:ℝ)<1/100)
    (by norm_num) hK hscale hD
  have hL : 0 ≤ L := by
    by_contra! hneg
    have hgrid : Count.grid p s D L = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have henergy : 0 ≤ weight (Witt.energy p) a := by
        simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,Witt.energy,Witt.wt]
        positivity
      exact hneg.not_ge (henergy.trans (Finset.mem_filter.mp ha).2)
    have hg := h.gain
    simp [hgrid] at hg
  exact ⟨L,M,hL,h.cutoff,h,badSlots_small hK h⟩

end Singmaster
