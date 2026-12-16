module

public import Growing07.Price.Cuts
public import OAI.NumberTheory.ABC.Cost.Copy
public import OAI.NumberTheory.ABC.Cost.Switch
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat MeasureTheory
open scoped Classical RealInnerProductSpace

/-!
An arbitrary partial direct sum, via excess copy sites. For each missing
site x, take a point z beyond x on a ray through an already tagged site.
Cap.chain reaches z, paying exactly its increase of width. Copy to x
for free along the segment. Keep every intermediate copy; monotonicity
of width only improves the final direct-sum lower bound. This eliminates
the separate characteristic-zero degeneration in the copy argument.

The single-copy subargument (detector and upper restriction) adapts
openai/math, commit d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/ABC/Cost/Copy.lean, Apache-2.0.
-/

theorem width_mono {s t : Finset Plane} (hs : s.Nonempty) (hst : s ⊆ t) :
    width s ≤ width t := by
  rw [Cap.width_eq, Cap.width_eq]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply integral_mono (Cap.integrable _) (Cap.integrable _)
  intro v
  rw [Cap.support, dite_eq_left hs]
  exact Finset.sup'_le _ _ fun _ h => Cap.le_support (hst h) v

theorem avg_le_soft {I : Type} [Fintype I] [Nonempty I] {w : ℝ} (hw : 0 ≤ w)
    (b : I → ℝ) :
    ↑((∑ i, b i) / Fintype.card I + w * log (Fintype.card I)) ≤ soft w (fun i => ↑(b i)) := by
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases hw.eq_or_lt with rfl|hp
  · rw [zero_mul, add_zero]
    have h : ∑ _ : I, ((∑ i, b i) / Fintype.card I) ≤ ∑ i, b i := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hi.ne']
    obtain ⟨i,_,h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
    exact le_trans (WithBot.coe_le_coe.mpr h) (le_soft le_rfl (fun i => ↑(b i)) i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
    scaleBot_coe,expBot_coe,mul_add, inv_mul_cancel_left₀ hp.ne',exp_add,exp_log hi]
  simp only [scaleBot_coe,expBot_coe]
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : I => (Fintype.card I : ℝ)⁻¹) (p := fun i => w⁻¹ * b i)
    (fun _ _ => (inv_pos.mpr hi).le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hi.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  rw [← le_div_iff₀ hi,div_eq_inv_mul,div_eq_inv_mul,mul_left_comm]
  exact h

/-- A far endpoint beyond x; choosing its radius this way allows
Cap.chain to reach it from any initial tag set. -/
lemma ray_end {s : Finset Plane} {a x : Plane} (ha : a ∈ s) (hx : x ≠ a) :
    ∃ z : Plane, (∀ b ∈ s, ‖b‖ ≤ ‖z‖) ∧ dist a x + dist z x = dist a z := by
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image s (fun y => ‖y‖) ⟨a,ha⟩
  let d := x-a
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let r := (‖b‖ + ‖x‖) / ‖d‖
  have hr : 0 ≤ r := by unfold r; positivity
  let z := x + r • d
  have hz : z-x = r • d := by unfold z; abel
  have ht : z-a = (1+r) • d := by rw [add_smul, one_smul]; unfold z d; abel
  refine ⟨z, fun y hy => (hb y hy).trans ?_, ?_⟩
  · have h := norm_sub_le z x
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,show r * ‖d‖ = ‖b‖ + ‖x‖ from
      div_mul_cancel₀ _ hd.ne'] at h
    exact le_of_add_le_add_right h
  · rw [dist_comm a x,dist_comm a z,dist_eq_norm,dist_eq_norm,dist_eq_norm,hz,ht,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,
      abs_of_nonneg (by positivity : 0 ≤ 1+r),add_mul,one_mul]

private lemma detector {K X I : Type} [Zero K] [Nonempty I] {L : Layout Plane X}
    {t : I → X → K} {s : Finset Plane} (block : IsBlock s L t) {a : Plane} (ha : a ∈ s) :
    ∃ f, L.At a f ∧ ∀ i x, t i x ≠ 0 → f x = i := by
  let ok (x : X) (i : I) := ∃ y, L.rel a x y ∧ t i y ≠ 0
  refine ⟨fun x => Classical.epsilon (ok x), ?_, ?_⟩
  · intro x y h
    refine congrArg _ (funext fun i => propext (exists_congr fun z => and_congr_left
      (fun _ => ⟨fun hx => L.trans (L.symm h) hx, fun hy => L.trans h hy⟩)))
  · intro i x h
    obtain ⟨y, hxy, hy⟩ := Classical.epsilon_spec
      (show ∃ i, ok x i from ⟨i, x, L.refl .., h⟩)
    exact block a ha _ _ _ _ (L.symm hxy) hy h


/-- The set s is the accounted set. u tracks all tags actually kept,
including duplicates from earlier chain steps. P contains the sites
of the original tensor, not necessarily tagged yet. -/
private def Strong (s P : Finset Plane) : Prop :=
  ∀ {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {u : Finset Plane} {L : Layout Plane X} {t : I → X → K} (z : I → ℝ),
    s ⊆ u → L.supp ⊆ ↑(P ∪ u) → IsBlock u L t →
    (∀ i, (z i : WithBot ℝ) ≤ p.val L (t i)) →
    ↑((∑ i, z i) / Fintype.card I + width s * log (Fintype.card I)) ≤ p.val L (∑ i,t i)

private lemma strong_step {s s' P P' : Finset Plane} {a b c : Plane}
    (ha : a ∈ s) (hb : b ∈ s)
    (hset : s' ⊆ insert c s) (hP : P ⊆ insert c P')
    (hgain : width s + (dist a c + dist b c - dist a b) / 2 ≤ width s')
    (h : Strong s' P') : Strong s P := by
  intro K I X _ _ _ _ v p w L t z sw supp block cost
  let M := L.prod (Layout.atom c I)
  let T : X × I → K := (∑ i, t i) ∘ Prod.fst
  let u := fun i => tmul (t i) (fun j : I => if j = i then (1 : K) else 0)
  obtain ⟨f, hf, hf'⟩ := detector block (sw ha)
  obtain ⟨g, hg, hg'⟩ := detector block (sw hb)
  have upper : p.val M (∑ i, u i) ≤ p.val L (∑ i, t i) +
      (↑((dist a c + dist b c - dist a b) / 2 * Real.log (Fintype.card I)) : WithBot ℝ) := by
    have hd : p.val M T ≤ p.val L (∑ i, t i) :=
      p.val_pull_le _ (fun _ _ _ r => r.1)
    refine le_trans ?_ (add_le_add hd le_rfl)
    refine copy_filter_bound (f := f ∘ Prod.fst) (g := g ∘ Prod.fst) (h := Prod.snd) p
      (fun _ _ r => hf _ _ r.1) (fun _ _ r => hg _ _ r.1) (fun _ _ r => r.2 rfl) ?_ ?_
    · rintro ⟨x, j⟩ h
      obtain ⟨i, hi⟩ : ∃ i, t i x ≠ 0 := by
        by_contra! hh
        exact h (by simp [T, hh])
      exact (hf' i x hi).trans (hg' i x hi).symm
    · rintro ⟨x, j⟩
      simp only [Finset.sum_apply, u, T, tmul_apply, Function.comp_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split
      · rename_i he
        subst j
        refine (Finset.sum_eq_single (f x)
          (fun i _ hi => Classical.byContradiction fun h => hi (hf' i x h).symm)
          (by simp)).symm
      · rename_i he
        exact Classical.byContradiction fun h => he (hf' j x h)
  have suppM : M.supp ⊆ ↑(P' ∪ insert c w) := by
    apply (L.supp_prod _).trans
    refine Set.union_subset (supp.trans ?_) ((Layout.supp_atom ..).trans
      (Set.singleton_subset_iff.mpr (by simp)))
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_insert.mp (hP h) with rfl|h <;> simp [*]
    · simp [h]
  have direct : IsBlock (insert c w) M u := by
    intro z hz i j x y r hx hy
    simp [u] at hx hy
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact block _ hz _ _ _ _ r.1 hx.2 hy.2
  have lower := h p z (hset.trans (Finset.insert_subset_insert _ sw)) suppM direct
    (fun i => by simpa only [M, u, p.val_tmul, p.val_delta, add_zero] using cost i)
  refine (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a :=
    (dist a c + dist b c - dist a b) / 2 * log (Fintype.card I)))).mp ?_
  refine le_trans ?_ (lower.trans upper)
  rw [←WithBot.coe_add,WithBot.coe_le_coe, add_assoc,←add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hgain (log_natCast_nonneg _))

private lemma strong_chain {s t P : Finset Plane} {n : ℕ}
    (h : Cap.Chain s t n) (ht : Strong t P) : Strong s P := by
  induction h with
  | refl => exact ht
  | @cons s t u a b c n hs _ ih =>
    refine strong_step hs.left hs.right hs.sub (Finset.subset_insert c P) ?_ (ih ht)
    have hh := hs.exact_gain
    rw [perim3,dist_comm c a] at hh
    linarith only [hh]

private theorem strong_all (s P : Finset Plane) (hs : s.Nonempty) : Strong s P := by
  induction P using Finset.induction_on generalizing s with
  | empty =>
    intro K I X _ _ _ _ v p w L t z sw supp block cost
    rw [Finset.empty_union] at supp
    have hw := hs.mono sw
    rw [p.direct hw supp block]
    refine le_trans ?_ ((avg_le_soft (p.width_nonneg _ hw) z).trans
      (soft_mono (p.width_nonneg _ hw) cost))
    exact WithBot.coe_le_coe.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (width_mono hs sw) (log_natCast_nonneg _)))
  | @insert x P _ ih =>
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun y => ‖y‖) hs
    obtain ⟨d,hd,hx⟩ : ∃ d : Plane, (∀ b ∈ s, ‖b‖ ≤ ‖d‖) ∧
        dist a x + dist d x = dist a d := by
      rcases eq_or_ne x a with rfl|he
      · exact ⟨x,hmax,by simp⟩
      · exact ray_end ha he
    refine strong_chain (Cap.chain ⟨a,ha⟩ hd) ?_
    refine strong_step (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self d s)
      (Finset.Subset.refl (insert x (insert d s)))
      (Finset.Subset.refl (insert x P)) ?_ (ih _ (Finset.insert_nonempty ..))
    rw [hx,sub_self,zero_div,add_zero]
    exact width_mono (Finset.insert_nonempty ..) (Finset.subset_insert ..)


/-- Strong shared-label inequality (comparison.tex, Lemma "Shared label").
The t_i may have arbitrary layouts on the original support; the only
directness needed is on the chosen nonempty tag set. -/
theorem shared_average {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {s : Finset Plane} {L : Layout Plane X} {t : I → X → K}
    (hs : s.Nonempty) (block : IsBlock s L t) (hn : ∀ i, t i ≠ 0) :
    ↑((∑ i, p.real L (t i)) / Fintype.card I + width s * log (Fintype.card I)) ≤
      p.val L (∑ i,t i) := by
  refine strong_all s (L.finite_supp.toFinset) hs p (fun i => p.real L (t i))
    (Finset.Subset.refl s) ?_ block (fun i => (p.val_eq_real _ (hn i)).ge)
  intro x hx
  exact Finset.mem_union_left _ (L.finite_supp.mem_toFinset.mpr hx)

/-- Useful uniform-lower-bound version: no requirement to prove
nonzero separately and no hypothesis bounding the entire support. -/
theorem shared_lower {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {s : Finset Plane} {L : Layout Plane X} {t : I → X → K} {b : ℝ}
    (hs : s.Nonempty) (block : IsBlock s L t) (hb : ∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) :
    ↑(b + width s * log (Fintype.card I)) ≤ p.val L (∑ i,t i) := by
  have h := strong_all s (L.finite_supp.toFinset) hs p (fun _ : I => b)
    (Finset.Subset.refl s)
    (fun _ hx => Finset.mem_union_left _ (L.finite_supp.mem_toFinset.mpr hx)) block hb
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)] at h
  exact h

end Singmaster.Growing.Price
