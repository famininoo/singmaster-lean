import Singmaster.ShortTail

import Singmaster.SlotSelection

import Mathlib.Tactic.FieldSimp

import OAI.NumberTheory.ABC.Witt.WeightsSupport

/-!
# Narrow Witt source for the fixed–growing outer region

Only the concentration parameters change. A narrow two-axis tail window
allows the first side of the source rectangle to stay fixed (at least 2),
while leaving the differentiating and all-center quotient bounds intact.
The original `Singmaster.WittScale` and `Singmaster.WittSource` are not changed.

The individual source degree is `(q * m i + 230 * q) * p ^ (s - 1)`.
The dividing power remains `200 * q * p ^ (s - 1)`. The main interfaces
are `coordinated_scales` and `short_outer_checked`.
-/


set_option autoImplicit false

noncomputable section
namespace Singmaster.Sharp08

open OAI.NumberTheory.ABC
open Finsupp (weight)
open scoped Classical

def slotOutside (D : ℕ) (z : ℝ) : Prop := z < 49/100 * D ∨ 51/100 * D < z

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
    (h : Count.Budget p s D (1/2000) K L M) :
    2*K * ((badXSlots p s D L).card : ℝ) < (Count.grid p s D L).card := by
  let T : ℝ := (D:ℝ)^2 / 2000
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
    have hdev : (19/2000:ℝ)*(D:ℝ) ≤ |weight (Count.xWt p) a - M| := by
      rcases hb with hb | hb
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (19/2000:ℝ)*(D:ℝ)) (abs_nonneg _)).mpr hdev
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
    change 0 < ∑ a ∈ H, ((1/2000:ℝ)*D*(D-weight (Witt.wt p) a) - F a) at hg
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
    (h : Count.Budget p s D (1/2000) K L M) :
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
    (hscale : 120*K ≤ ((1/2000:ℝ)*Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, 0 ≤ L ∧ L ≤ s*(D:ℝ) ∧ Count.Budget p s D (1/2000) K L M ∧
      K*((badSlots p s D L).card:ℝ) < (Count.grid p s D L).card := by
  obtain ⟨L,M,h⟩ := Count.exists_budget hp hs (by norm_num : (0:ℝ)<1/2000)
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

end Singmaster.Sharp08



set_option autoImplicit false

noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC MvPolynomial
open scoped Classical

/-- Instantiate the dimension bound with good source tails and two sets of
constraints on the bad-tail rectangle at each center. -/
theorem exists_slot_rectangle_selection {K : Type*} [Field K] {s : ℕ} [NeZero s]
    {J : Type*} [Fintype J] (p A D a b : ℕ) (L : ℝ)
    (L₁ L₂ : J → Witt.WP (Fin 2) s K →ₗ[K] Witt.WP (Fin 2) s K)
    (hcard : Fintype.card J * (2 * ((badSlots p s D L).card * (7*A)*(7*A))) <
      ((Count.grid p s D L).card - (badSlots p s D L).card) * a * b) :
    ∃ f : Witt.WP (Fin 2) s K, f ≠ 0 ∧
      f.support ⊆ slotRect ((Count.grid p s D L) \ badSlots p s D L) a b ∧
      ∀ j m, m ∈ slotRect (badSlots p s D L) (7*A) (7*A) →
        (L₁ j f).coeff m = 0 ∧ (L₂ j f).coeff m = 0 := by
  classical
  have hbad : badSlots p s D L ⊆ Count.grid p s D L :=
    fun _ hx => (mem_badSlots_iff.mp hx).1
  apply exists_slot_selection _ _ L₁ L₂
  rw [slotRect_card hbad, slotRect_card (Finset.sdiff_subset (s := Count.grid p s D L)),
    Finset.card_sdiff_of_subset hbad]
  exact hcard

end Singmaster.Sharp08



set_option autoImplicit false

noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]

omit [Fact p.Prime] [NeZero s] in
private theorem nonbad_axis {D : ℕ} {L : ℝ} {m : Count.Exps s}
    (hm : m ∈ Count.grid p s D L) (hn : m ∉ badSlots p s D L) :
    (49/100 : ℝ)*D ≤ weight (Count.xWt p) m ∧
    weight (Count.xWt p) m ≤ (51/100 : ℝ)*D ∧
    (49/100 : ℝ)*D ≤ weight (yWt p) m ∧
    weight (yWt p) m ≤ (51/100 : ℝ)*D := by
  rw [mem_badSlots_iff] at hn
  simp only [hm, true_and, slotOutside, not_or, not_lt] at hn
  exact ⟨hn.1.1,hn.1.2,hn.2.1,hn.2.2⟩

/-- The low-base window, after the triangular Witt chart, is divisible
by the required first base power in the support sense. -/
theorem low_xBase_wChart_slotWindow {A D : ℕ} {L : ℝ} (hA : 0 < A)
    (hclear : (A:ℝ) ≤ (47/100:ℝ)*D)
    (hrect : (102/100:ℝ)*D + 2*A < 7*A)
    (hL : L ≤ s*(D:ℝ)) (f : WP (Fin 2) s K) (hf : Deg (energy p) L f)
    (hbad : ∀ m ∈ slotRect (badSlots p s D L) (7*A) (7*A),
      f.coeff m = 0 ∧ (wChart p (keep (slotWindow s A) f)).coeff m = 0) :
    Low Count.xBase (A:ℝ) (wChart p (keep (slotWindow s A) f)) := by
  let g := keep (slotWindow s A) f
  let F := wChart p g
  have hD : badSlots p s D L ⊆ Count.grid p s D L :=
    fun _ hm => (mem_badSlots_iff.mp hm).1
  have hgE : Deg (energy p) L g := hf.keep _
  have hFE : Deg (energy p) L F := deg_energy_wChart hgE
  have hwin (m : Count.Exps s) (hm : m ∈ g.support) :
      (98/100 : ℝ)*D ≤ weight (wt p) m ∧ weight (wt p) m ≤ (102/100 : ℝ)*D + 2*A := by
    obtain ⟨hmf, hmw⟩ := mem_support_keep.mp hm
    have hgrid := slot_tail_mem_grid (Fact.out : p.Prime).pos hL (hf m hmf)
    have hgood : slotTail m ∉ badSlots p s D L := by
      intro hb
      have hm' : m ∈ slotRect (badSlots p s D L) (7*A) (7*A) :=
        (mem_slotRect_iff hD).mpr
          ⟨hb, by have := hmw.1; omega, by have := hmw.2; omega⟩
      exact mem_support_iff.mp hmf (hbad m hm').1
    obtain ⟨hxl,hxu,hyl,hyu⟩ := nonbad_axis hgrid hgood
    rw [slot_weight_add_axes, slot_weight_x, slot_weight_y]
    have hx : (m (0,0):ℝ) < A := by exact_mod_cast hmw.1
    have hy : (m (1,0):ℝ) < A := by exact_mod_cast hmw.2
    have hx0 : (0:ℝ) ≤ m (0,0) := by positivity
    have hy0 : (0:ℝ) ≤ m (1,0) := by positivity
    constructor <;> linarith
  have hFxL : Low (Count.xWt p) ((98/100 : ℝ)*D) F :=
    low_xWt_wChart (fun m hm => (hwin m hm).1)
  have hFxU : Deg (Count.xWt p) ((102/100 : ℝ)*D + 2*A) F :=
    deg_xWt_wChart (fun m hm => (hwin m hm).2)
  have hFyU : Deg (yWt p) ((102/100 : ℝ)*D + 2*A) F :=
    deg_yWt_wChart (fun m hm => (hwin m hm).2)
  intro m hm
  have hgrid := slot_tail_mem_grid (Fact.out : p.Prime).pos hL (hFE m hm)
  have hxl := hFxL m hm
  have hxu := hFxU m hm
  have hyu := hFyU m hm
  change (98/100 : ℝ)*D ≤ weight (Count.xWt p) m at hxl
  change weight (Count.xWt p) m ≤ (102/100 : ℝ)*D + 2*A at hxu
  change weight (yWt p) m ≤ (102/100 : ℝ)*D + 2*A at hyu
  rw [slot_weight_x] at hxl hxu
  rw [slot_weight_y] at hyu
  have hx0 : 0 ≤ weight (Count.xWt p) (slotTail m) :=
    weight_nonneg (fun i => by unfold Count.xWt wt; split <;> positivity) _
  have hy0 : 0 ≤ weight (yWt p) (slotTail m) := weight_nonneg
    (fun i => by unfold yWt wt; split <;> positivity) _
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hx7 : m (0,0) < 7*A := by
    exact_mod_cast (show (m (0,0):ℝ) < 7*(A:ℝ) by linarith)
  have hy7 : m (1,0) < 7*A := by
    exact_mod_cast (show (m (1,0):ℝ) < 7*(A:ℝ) by linarith)
  have hgood : slotTail m ∉ badSlots p s D L := by
    intro hb
    have hm' := (mem_slotRect_iff hD).mpr ⟨hb,hx7,hy7⟩
    exact mem_support_iff.mp hm (hbad m hm').2
  have hxu' := (nonbad_axis hgrid hgood).2.1
  show (A:ℝ) ≤ weight Count.xBase m
  rw [slot_weight_xBase]
  linarith

end Singmaster.Sharp08



set_option autoImplicit false

noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Classical

theorem slot_source_bounds {K : Type*} [CommRing K] {p s D a b : ℕ} [NeZero s]
    {L : ℝ} {f : WP (Fin 2) s K}
    (hf : f.support ⊆ slotRect ((Count.grid p s D L) \ badSlots p s D L) a b) :
    Deg (energy p) L f ∧
      Deg (Count.xWt p) ((a:ℝ)+(51/100:ℝ)*D) f ∧ Deg (yWt p) ((b:ℝ)+(51/100:ℝ)*D) f := by
  have hmemb (m : Count.Exps s) (hm : m ∈ f.support) :
      slotTail m ∈ Count.grid p s D L ∧ slotTail m ∉ badSlots p s D L ∧
      m (0,0) < a ∧ m (1,0) < b := by
    have ht : Count.grid p s D L \ badSlots p s D L ⊆ Count.grid p s D L :=
      Finset.sdiff_subset
    obtain ⟨hh,ha,hb⟩ := (mem_slotRect_iff ht).mp (hf hm)
    obtain ⟨hg,hbad⟩ := Finset.mem_sdiff.mp hh
    exact ⟨hg,hbad,ha,hb⟩
  have hweights (m : Count.Exps s) (hm : m ∈ f.support) :
      weight (Count.xWt p) (slotTail m) ≤ (51/100:ℝ)*D ∧
      weight (yWt p) (slotTail m) ≤ (51/100:ℝ)*D := by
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
    linarith
  · intro m hm
    rw [slot_weight_y]
    have hhigh := (hweights m hm).2
    have hbase : (m (1,0):ℝ) < b := by exact_mod_cast (hmemb m hm).2.2.2
    linarith

/-- Select a nonzero source whose translated low windows satisfy the
required first-base-slot bound after the chart. -/
theorem exists_slot_source_low_windows {K : Type*} [Field K] {p s A D a b : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero s] {J : Type*} [Fintype J]
    (z : J → Fin 2 → W p s K) {L : ℝ} (hA : 0 < A)
    (hclear : (A:ℝ) ≤ (47/100:ℝ)*D)
    (hrect : (102/100:ℝ)*D + 2*A < 7*A) (hL : L ≤ s*(D:ℝ))
    (hcard : Fintype.card J * (2 * ((badSlots p s D L).card * (7*A)*(7*A))) <
      ((Count.grid p s D L).card - (badSlots p s D L).card) * a * b) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (energy p) L f ∧
      Deg (Count.xWt p) ((a:ℝ)+(51/100:ℝ)*D) f ∧ Deg (yWt p) ((b:ℝ)+(51/100:ℝ)*D) f ∧
      ∀ j, Low Count.xBase (A:ℝ) (wChart p (keep (slotWindow s A) (shift (z j) f))) := by
  let L₁ (j : J) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K := (shift (z j)).toLinearMap
  let L₂ (j : J) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K :=
    (wChart p).toLinearMap.comp ((keep (slotWindow s A)).comp (L₁ j))
  obtain ⟨f,hf0,hsupp,hvan⟩ := exists_slot_rectangle_selection p A D a b L L₁ L₂ hcard
  obtain ⟨he,hx,hy⟩ := slot_source_bounds hsupp
  refine ⟨f,hf0,he,hx,hy,?_⟩
  intro j
  exact low_xBase_wChart_slotWindow hA hclear hrect hL (shift (z j) f) (he.shift_energy (z j))
    (fun m hm => hvan j m hm)

end Singmaster.Sharp08



set_option autoImplicit false

noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

/-- The scale hypothesis can be met by taking the number of Witt slots large. -/
theorem exists_slot_scale : ∃ s : ℕ, 2 ≤ s ∧
    120*(slotBudgetK:ℝ) ≤ ((1/2000:ℝ)*Real.log s)^2 := by
  let c : ℝ := 120*(slotBudgetK:ℝ)+1
  have hc : 0 < c := by positivity
  obtain ⟨s,hs⟩ := exists_nat_ge (max (2:ℝ) (Real.exp (2000*c)))
  have hs2 : 2 ≤ s := by
    exact_mod_cast (le_max_left (2:ℝ) (Real.exp (2000*c))).trans hs
  have hl := Real.log_le_log (Real.exp_pos (2000*c)) ((le_max_right (2:ℝ) _).trans hs)
  rw [Real.log_exp] at hl
  have h1 : c ≤ (1/2000:ℝ)*Real.log s := by linarith
  have h2 := pow_le_pow_left₀ hc.le h1 2
  refine ⟨s,hs2,?_⟩
  exact (show 120*(slotBudgetK:ℝ) ≤ c^2 by dsimp [c,slotBudgetK]; norm_num).trans h2

/-- Quantitative source selection with the parameter choices of the
rectangular two-column argument. -/
theorem exists_slot_source_parameters {K : Type*} [Field K]
    {p s q m n : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]
    {J : Type*} [Fintype J] (z : J → Fin 2 → W p s K)
    (hs : 2 ≤ s) (hq : 0 < q) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hsq : s*(4*s+1) ≤ 2*q) (hsq' : s^2 ≤ 200*q)
    (hJ : Fintype.card J ≤ 25*m*n)
    (hscale : 120*(slotBudgetK:ℝ) ≤ ((1/2000:ℝ)*Real.log s)^2) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧
      Deg (energy p) ((1600*s*q*p^(s-1):ℕ):ℝ) f ∧
      Deg (Count.xWt p) (((q*m+230*q)*p^(s-1):ℕ):ℝ) f ∧
      Deg (yWt p) (((q*n+230*q)*p^(s-1):ℕ):ℝ) f ∧
      ∀ j, Low Count.xBase (slotParameterA p s q : ℝ)
        (wChart p (keep (slotWindow s (slotParameterA p s q)) (shift (z j) f))) := by
  let P : ℕ := p^(s-1)
  let A : ℕ := slotParameterA p s q
  let D : ℕ := 440*q*P
  let a : ℕ := q*m*P
  let b : ℕ := q*n*P
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < P := pow_pos hp _
  have hA : 0 < A := Nat.mul_pos (by omega) hP
  have halow : 200*q*P ≤ A := Nat.mul_le_mul_right P (by omega)
  have haup : A ≤ 202*q*P := Nat.mul_le_mul_right P (by omega)
  have hAup : A ≤ 400*q*P := haup.trans (Nat.mul_le_mul_right P (by omega))
  have hprod : (0:ℝ) < (q:ℝ)*(P:ℝ) := by positivity
  have hclear : (A:ℝ) ≤ (47/100:ℝ)*D := by
    have h : (A:ℝ) ≤ 202*(q:ℝ)*(P:ℝ) := by exact_mod_cast haup
    dsimp [D]
    push_cast
    linarith
  have hrect : (102/100:ℝ)*D + 2*A < 7*A := by
    have h : 200*(q:ℝ)*(P:ℝ) ≤ (A:ℝ) := by exact_mod_cast halow
    dsimp [D]
    push_cast
    linarith
  have hD : s^2 * P ≤ D := by
    calc
      _ ≤ (200*q)*P := Nat.mul_le_mul_right P hsq'
      _ ≤ _ := Nat.mul_le_mul_right P (by omega)
  obtain ⟨L,M,_,hL,hbud,hsmall⟩ := exists_slot_concentration hp hs
    (show (1:ℝ) ≤ (slotBudgetK:ℝ) by norm_num [slotBudgetK]) hscale hD
  let d := (badSlots p s D L).card
  let g := (Count.grid p s D L).card
  have hsmallN : slotBudgetK*d < g := by exact_mod_cast hsmall
  have hcount :
      Fintype.card J * (2*(d*(7*A)*(7*A))) < (g-d)*a*b := by
    have h7 : 7*A ≤ 7*(400*q*P) := Nat.mul_le_mul_left 7 hAup
    have hcost : Fintype.card J * (2*(d*(7*A)*(7*A))) ≤ 392000000*d*a*b := by
      calc
        _ ≤ (25*m*n) * (2*(d*(7*(400*q*P))*(7*(400*q*P)))) :=
          Nat.mul_le_mul hJ
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left d h7) h7))
        _ = _ := by dsimp [a,b]; ring
    have hcount' : 392000000*d < g-d := by
      unfold slotBudgetK at hsmallN
      omega
    exact hcost.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hcount' (by dsimp [a]; positivity))
      (by dsimp [b]; positivity))
  obtain ⟨f,hf,he,hx,hy,hwin⟩ := exists_slot_source_low_windows z hA hclear hrect hL hcount
  refine ⟨f,hf,?_,?_,?_,hwin⟩
  · refine he.mono (hL.trans ?_)
    have hup : s*D ≤ 1600*s*q*P := by
      calc
        _ = 440*(s*q*P) := by dsimp [D]; ring
        _ ≤ 1600*(s*q*P) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    exact_mod_cast hup
  · refine hx.mono ?_
    change _ ≤ (((q*m+230*q)*P:ℕ):ℝ)
    dsimp [a,D]
    push_cast
    linarith
  · refine hy.mono ?_
    change _ ≤ (((q*n+230*q)*P:ℕ):ℝ)
    dsimp [b,D]
    push_cast
    linarith

end Singmaster.Sharp08



/-!
# The growing-degree source and its differentiated common-factor condition

We use the narrow 08a concentration window, with counting slack 1/2000.
Write b₀ = 200q and P = p^(s-1).
The explicit surplus sP after differentiation pays for one more Taylor expansion.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

variable {K : Type*} [Field K] {p s q : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {m : Fin 2 → ℕ} {f : WP (Fin 2) s K}


structure SlimSource (p : ℕ) [Fact p.Prime] (m : Fin 2 → ℕ)
    (q : ℕ) (f : WP (Fin 2) s K) : Prop where
  ne : f ≠ 0
  pos : ∀ i, 0 < m i
  en : Deg (energy p) (slotFactor s q * (p:ℝ)^(s-1)) f
  tightAxis : ∀ i, Deg (wAxis p i) (((q:ℝ)*m i+230*q)*(p:ℝ)^(s-1)) f
  order : ∀ a : Count.Exps s, weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1) →
    ∀ u : Fin 2 → ℕ, (∀ i, u i < 5*m i) →
      WPairLow p (slotOrder p s q : ℝ)
        (shift (fun i => (u i : W p s K)) (invDeriv p a f))

theorem exists_slim_source (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : 2 ≤ s) (hq : 0 < q) (hm : ∀ i, 2 ≤ m i)
    (hsq : s*(4*s+1) ≤ 2*q) (hsq' : s^2 ≤ 200*q)
    (hscale : 120*(slotBudgetK:ℝ) ≤ ((1/2000:ℝ)*Real.log s)^2) :
    ∃ f : WP (Fin 2) s K, SlimSource p m q f := by
  let J := Fin (5*m 0) × Fin (5*m 1)
  let z : J → Fin 2 → W p s K := fun j => ![(j.1.val:W p s K), (j.2.val:W p s K)]
  have hJ : Fintype.card J ≤ 25*m 0*m 1 := by
    simp only [J,Fintype.card_prod,Fintype.card_fin]
    apply le_of_eq
    ring
  obtain ⟨f,hne,he,hx,hy,hwin⟩ :=
    exists_slot_source_parameters z hs hq (hm 0) (hm 1) hsq hsq' hJ hscale
  refine ⟨f,hne,(fun i => lt_of_lt_of_le (by decide) (hm i)),?_,?_,?_⟩
  · simpa only [slotFactor,Nat.cast_mul,Nat.cast_pow] using he
  · refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
    · rw [wAxis_zero_eq_xWt]
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using hx
    · rw [wAxis_one_eq_yWt]
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using hy
  · intro a ha u hu
    let j : J := (⟨u 0,hu 0⟩,⟨u 1,hu 1⟩)
    have hz : (fun i => (u i : W p s K)) = z j :=
      funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
    rw [hz,shift_invDeriv]
    have h0 : WPairLow p (slotParameterA p s q : ℝ) (shift (z j) f) :=
      (wPairLow_iff_window _ _).mpr (wPairLow_of_low_xBase_wChart (hwin j))
    apply WPairLow.mono (WPairLow.inv h0 a)
    unfold slotOrder slotParameterA
    push_cast
    have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg s)
    linarith

/- An additive constant in the first-axis bound allows it to have fixed small length. -/
omit [CharP K p] in
theorem SlimSource.axis (hf : SlimSource p m q f) (i : Fin 2) :
    Deg (wAxis p i) ((2*q*(m i:ℝ)+230*q)*(p:ℝ)^(s-1)) f := by
  refine (hf.tightAxis i).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h : (0:ℝ) ≤ (q:ℝ)*(m i:ℝ) := by positivity
  linarith

/- For a sufficiently long axis, the original multiplicative bound is recovered. -/
omit [CharP K p] in
theorem SlimSource.axis_large (hf : SlimSource p m q f) (i : Fin 2) (hi : 230 ≤ m i) :
    Deg (wAxis p i) (2*q*(p:ℝ)^(s-1)*m i) f := by
  have hiR : (230:ℝ) ≤ (m i:ℝ) := by exact_mod_cast hi
  have hm := mul_le_mul_of_nonneg_right hiR (Nat.cast_nonneg (α:=ℝ) q)
  refine (hf.tightAxis i).mono ?_
  calc
    _ ≤ (2*(q:ℝ)*m i)*(p:ℝ)^(s-1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

omit [CharP K p] in
theorem SlimSource.box (hf : SlimSource p m q f) :
    WBox p m (slotFactor s q * (p:ℝ)^(s-1)) f := by
  refine ⟨hf.en,fun i => (hf.tightAxis i).mono ?_⟩
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s)
  have hm : (1:ℝ) ≤ m i := by exact_mod_cast (hf.pos i)
  have h₁ := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) q)
  have h₂ := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ (q:ℝ)*(m i:ℝ) by positivity)
  unfold slotFactor
  push_cast
  calc
    _ ≤ (1600*(s:ℝ)*q*m i)*(p:ℝ)^(s-1) :=
      mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) (by positivity)
    _ = _ := by ring

/- Translation and invariant differentiation do not increase either weight. -/
omit [CharP K p] in
theorem SlimSource.shiftInv_tightAxis (hf : SlimSource p m q f)
    (u : Fin 2 → W p s K) (a : Count.Exps s) (i : Fin 2) :
    Deg (wAxis p i) (((q:ℝ)*m i+230*q)*(p:ℝ)^(s-1))
      (shift u (invDeriv p a f)) := by
  have hh := ((hf.tightAxis i).invDeriv_scaled a).mono
    (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))
  exact hh.shift_scaled (fun _ => by split <;> norm_num) u

/- Two-axis weighted rate, with each actual side length kept explicit. -/
omit [CharP K p] in
theorem SlimSource.shiftInv_rate (hf : SlimSource p m q f)
    (u : Fin 2 → W p s K) (a : Count.Exps s) (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v)
      (((q:ℝ)*((v 0)*((m 0:ℝ)+230)+(v 1)*((m 1:ℝ)+230)))*(p:ℝ)^(s-1))
      (shift u (invDeriv p a f)) := by
  intro t ht
  rw [weight_scaledWt_two_axes]
  have h0 := hf.shiftInv_tightAxis u a 0 t ht
  have h1 := hf.shiftInv_tightAxis u a 1 t ht
  change Finsupp.weight (wAxis p 0) t ≤ _ at h0
  change Finsupp.weight (wAxis p 1) t ≤ _ at h1
  rw [wAxis_zero_eq_xWt] at h0
  rw [wAxis_one_eq_yWt] at h1
  refine (add_le_add (mul_le_mul_of_nonneg_left h0 (hv 0))
    (mul_le_mul_of_nonneg_left h1 (hv 1))).trans ?_
  apply le_of_eq
  ring

/- For fixed small d≥2 and growing second axis n≤2ℓ, the initial
   rate is at most 3b₀/5. Here k is the number of digit slots. -/
omit [CharP K p] in
theorem SlimSource.shiftInv_rate_fixed_first (hf : SlimSource p m q f)
    (u : Fin 2 → W p s K) (a : Count.Exps s) (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
    {k ℓ : ℝ} (hd : 2 ≤ m 0) (hk : 2*((m 0:ℝ)+230) ≤ k)
    (hℓ : 230 ≤ ℓ) (hn : (m 1:ℝ) ≤ 2*ℓ)
    (hv0 : v 0 ≤ 1/(m 0:ℝ) + 2/k) (hv1 : v 1 ≤ 1/ℓ) :
    Deg (scaledWt p v) (120*(q:ℝ)*(p:ℝ)^(s-1)) (shift u (invDeriv p a f)) := by
  have hdR : (2:ℝ) ≤ (m 0:ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (m 0:ℝ) := by linarith
  have hkpos : 0 < k := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have hratioD : (230:ℝ)/(m 0:ℝ) ≤ 115 := (div_le_iff₀ hdpos).mpr (by linarith)
  have hratioK : (2*((m 0:ℝ)+230))/k ≤ 1 := (div_le_iff₀ hkpos).mpr (by linarith)
  have hfirst : v 0*((m 0:ℝ)+230) ≤ 117 := by
    calc
      _ ≤ (1/(m 0:ℝ) + 2/k)*((m 0:ℝ)+230) := mul_le_mul_of_nonneg_right hv0 (by positivity)
      _ = 1+230/(m 0:ℝ)+2*((m 0:ℝ)+230)/k := by field_simp
      _ ≤ _ := by linarith
  have hsecond : v 1*((m 1:ℝ)+230) ≤ 3 := by
    calc
      _ ≤ (1/ℓ)*((m 1:ℝ)+230) := mul_le_mul_of_nonneg_right hv1 (by positivity)
      _ = ((m 1:ℝ)+230)/ℓ := by ring
      _ ≤ _ := (div_le_iff₀ hℓpos).mpr (by linarith)
  refine (hf.shiftInv_rate u a v hv).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [hsum]

omit [CharP K p] in
theorem SlimSource.translated (hf : SlimSource p m q f) (a : Count.Exps s)
    (ha : weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1)) (u : Fin 2 → ℕ) (hu : ∀ i, u i ≤ 4*m i)
    (j : Fin 2 → ℕ) (hj : ∀ i, j i < m i) :
    WPairLow p (slotOrder p s q : ℝ)
      (shift (fun i => (j i : W p s K))
        (shift (fun i => (u i : W p s K)) (invDeriv p a f))) := by
  rw [shift_shift]
  have h : (fun i => (u i : W p s K)) + (fun i => (j i : W p s K)) =
      (fun i => ((u i+j i:ℕ):W p s K)) := funext (fun i => (Nat.cast_add _ _).symm)
  rw [h]
  apply hf.order a ha (fun i => u i+j i)
  intro i
  specialize hu i; specialize hj i
  omega

end Singmaster.Sharp08




set_option autoImplicit false
noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

variable {n : Fin 2 → ℕ} {x y : Fin 2 → σ}

variable {q : ℕ}

/-- The local divisibility part, with the weight and all degree bounds made explicit. -/
theorem SlimSource.quotient
    (hf : SlimSource p n q f)
    (hi : 1 ≤ m i) (hx : Function.Injective x) (hn : ∀ j, 0 < n j)
    (hnp : ∀ j, n j ≤ p) (hm : ∀ j, n j ≤ m (x j)) (hy : ∀ j, 1 ≤ m (y j))
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1))
    (u : Fin 2 → ℕ) (hu : ∀ j, u j ≤ 4*n j) :
    JetFactor (wCenters p s K x i y n) m i (200*q*p^(s-1)) ((p:ℝ)^(s-1)/2)
      (wQuotCost s q * (p:ℝ)^(s-1))
      (waeval (p := p) (fun j => wx (x j))
        (shift (fun j => (u j : W p s K)) (invDeriv p a f))) := by
  let N := wWindowCost s q * p^(s-1)
  have hb : 200*q*p^(s-1) ≤ slotOrder p s q := Nat.mul_le_mul_right _ (by omega)
  have hp : p^(s-1) ∣ slotOrder p s q := dvd_mul_left _ _
  have h1 : ((200*q*p^(s-1):ℕ):ℝ)+s*((p:ℝ)^(s-1)/2) ≤ (slotOrder p s q : ℝ) := by
    unfold slotOrder
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (pow_nonneg (Nat.cast_nonneg p) (s-1))]
  have h2 : slotFactor s q * (p:ℝ)^(s-1) + 2*(slotOrder p s q:ℝ) ≤ (N:ℝ) := by
    unfold N wWindowCost slotOrder
    push_cast
    apply le_of_eq
    ring
  have hglobal := jetFactor_global hb hp h1 (by positivity) h2 hi hx hn hnp hm hy
    ((hf.box.inv a).shift (fun j => (u j : W p s K))) (hf.translated a ha u hu)
  refine hglobal.mono ?_ le_rfl
  unfold N wQuotCost
  push_cast
  apply le_of_eq
  ring

end Singmaster.Sharp08


set_option autoImplicit false
noncomputable section
namespace Singmaster.Sharp08
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped Classical

/-- One choice of parameters meets both the original and the sharpened requirements. -/
theorem coordinated_scales : ∃ s q : ℕ, Singmaster.WittScale s q ∧
    Singmaster.Probes.NarrowScale s q := by
  obtain ⟨s,hs,hstrong⟩ := exists_slot_scale
  let q := s*(4*s+1)+s^2+1
  have hq : 0 < q := by dsimp [q]; omega
  have htax : s*(4*s+1) ≤ 2*q := by dsimp [q]; omega
  have htaxOld : s*(4*s+1) ≤ 200*q := by omega
  have henergy : s^2 ≤ 200*q := by dsimp [q]; omega
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hlog : 0 ≤ Real.log (s:ℝ) := Real.log_nonneg hs1
  have hweak : 120*(Singmaster.slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2 :=
    hstrong.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) hlog) 2)
  refine ⟨s,q,⟨hs,hq,htaxOld,henergy,hweak⟩,?_⟩
  intro d k E n l η p t _ _ u
  let len : Fin 2 → ℕ := ![d,n]
  obtain ⟨F,hF⟩ := exists_slim_source (m:=len) (ZMod p) p hs hq u.lengths htax henergy hstrong
  refine ⟨F,⟨hF.ne,hF.box,?_⟩⟩
  intro a ha i hi
  let v := Probes.Extra.pull l d k
  have hv : ∀ j, 0 ≤ v j := by
    intro j
    fin_cases j
    · simp [v,Probes.Extra.pull]
      positivity
    · simp [v,Probes.Extra.pull]
  have hk : (2:ℝ)*((len 0:ℝ)+230) ≤ (k:ℝ) := by
    change (2:ℝ)*((d:ℝ)+230) ≤ (k:ℝ)
    exact_mod_cast u.hk
  have hl : (230:ℝ) ≤ (l 1:ℝ) := by exact_mod_cast u.hlong
  have hn : ((len 1:ℕ):ℝ) ≤ 2*(l 1:ℝ) := by
    change (n:ℝ) ≤ 2*(l 1:ℝ)
    exact_mod_cast u.hn
  have hv0 : v 0 ≤ 1/(len 0:ℝ) + 2/(k:ℝ) := by rfl
  have hv1 : v 1 ≤ 1/(l 1:ℝ) := by rfl
  refine ⟨hF.shiftInv_rate_fixed_first _ a v hv u.hd hk hl hn hv0 hv1,?_⟩
  have hx : Function.Injective Probes.sx := by intro j j' h; simpa [Probes.sx] using h
  exact hF.quotient (by simp [Probes.size,Probes.sg] : 1 ≤ Probes.size len Probes.sg) hx
    u.pos u.below (fun _ => le_rfl) (fun _ => le_rfl) a ha i hi

/-- A fixed nontrivial left-half column cannot collide along a growing outer sequence. -/
theorem short_outer_checked : ∀ d : ℕ, 2 ≤ d → ¬ Nonempty (Singmaster.Roots.FixedSequence d) := by
  obtain ⟨s,q,h,hn⟩ := coordinated_scales
  exact Singmaster.short_outer_of h hn





end Singmaster.Sharp08
