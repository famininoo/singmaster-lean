import Singmaster.WittWindowSplit

set_option autoImplicit false
noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem slotTail_le_self (a : Count.Exps s) : slotTail a ≤ a := by
  intro i
  rw [slotTail, Finsupp.filter_apply]
  split <;> simp

omit [Fact p.Prime] in
/-- Total Witt weight on positive slots is bounded by the original energy. -/
theorem weight_wt_slotTail_le_energy (a : Count.Exps s) :
    Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) a := by
  classical
  have hm : Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) (slotTail a) := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ hj
    rw [slotTail, Finsupp.support_filter, Finset.mem_filter] at hj
    have hk : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj.2 (Fin.ext h))
    have hk' : 1 ≤ (j.val:ℝ) := by exact_mod_cast hk
    apply nsmul_le_nsmul_right
    change (p:ℝ)^j.val ≤ (j.val:ℝ)*(p:ℝ)^j.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' (pow_nonneg (Nat.cast_nonneg _) _)
  exact hm.trans (weight_monotone (energy_nonneg p) (slotTail_le_self a))

omit [Fact p.Prime] in
theorem WBox.base_exponent_le {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {C P : ℕ}
    (hf : WBox p m (C*(P:ℝ)) f) {a : Count.Exps s} (ha : a ∈ f.support) (i : Fin 2) :
    a (i,0) ≤ C*P*m i := by
  have h₀ := nsmul_le_weight (wAxis_nonneg (p := p) i) a (i,(0 : Fin s))
  have h₁ := (hf.axis i) a ha
  have he : wAxis p i (i,(0 : Fin s)) = 1 := by simp [wAxis,scaledWt,wt]
  rw [he, nsmul_eq_mul, mul_one] at h₀
  exact_mod_cast h₀.trans h₁

omit [Fact p.Prime] in
theorem WBox.deg_wt_slotTail_monomial {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {d : ℝ}
    (hf : WBox p m d f) {a : Count.Exps s} (ha : a ∈ f.support) :
    Deg (wt p) d (monomial (slotTail a) (f.coeff a)) :=
  Deg.monomial ((weight_wt_slotTail_le_energy (p := p) a).trans (hf.en a ha))

omit [Fact p.Prime] in
theorem WBox.slotTail_monomial {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {d : ℝ}
    (hf : WBox p m d f) {a : Count.Exps s} (ha : a ∈ f.support) :
    WBox p m d (monomial (slotTail a) (f.coeff a)) := by
  refine ⟨Deg.monomial ((weight_monotone (energy_nonneg p) (slotTail_le_self a)).trans
    (hf.en a ha)), ?_⟩
  intro i
  exact Deg.monomial ((weight_monotone (wAxis_nonneg i) (slotTail_le_self a)).trans
    (hf.axis i a ha))

omit [Fact p.Prime] in
/-- Expand in the two ordinary base variables, with coefficients supported
only on positive slots. -/
theorem expand_two_base_slots (f : WP (Fin 2) s K) :
    f = ∑ a ∈ f.support, X (0,0)^(a (0,0)) * X (1,0)^(a (1,0)) *
      monomial (slotTail a) (f.coeff a) := by
  conv_lhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro a ha
  conv_lhs =>
    arg 1
    rw [← slot_reconstruct a, slotExtend]
  rw [monomial_add_single, monomial_add_single]
  ring

omit [Fact p.Prime] in
theorem WBox.deg_scaledWt_slotTail_monomial {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {d ρ : ℝ}
    (hf : WBox p m d f) {a : Count.Exps s} (ha : a ∈ f.support)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ρ) :
    Deg (scaledWt p v) (ρ*d) (monomial (slotTail a) (f.coeff a)) := by
  have hρ : 0 ≤ ρ := (hv 0).1.trans (hv 0).2
  apply ((hf.deg_wt_slotTail_monomial ha).scaled hρ).mono_weight
  intro i
  exact mul_le_mul_of_nonneg_right (hv i.1).2 (wt_nonneg p i)

omit [Fact p.Prime] [NeZero s] in
/-- Decompose the scaled weight by axis, for every monomial. -/
theorem weight_scaledWt_two_axes (v : Fin 2 → ℝ) (a : Count.Exps s) :
    Finsupp.weight (scaledWt p v) a =
      v 0 * Finsupp.weight (Count.xWt p) a + v 1 * Finsupp.weight (yWt p) a := by
  rw [← weight_smul, ← weight_smul, ← weight_add]
  apply congrArg (fun w => Finsupp.weight w a)
  funext ⟨i,j⟩
  fin_cases i <;> simp [scaledWt, Count.xWt, yWt]

end Singmaster
