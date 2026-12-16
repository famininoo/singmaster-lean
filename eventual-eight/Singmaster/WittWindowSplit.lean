import Singmaster.WittBox
import Singmaster.SlotWindow
import OAI.NumberTheory.ABC.Witt.AxisPowers

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ}
variable {f : WP σ s K} {m : σ → ℕ} {d : ℝ}

theorem WBox.keep (hf : WBox p m d f) (P : (σ × Fin s →₀ ℕ) → Prop) :
    WBox p m d (Witt.keep P f) :=
  ⟨hf.en.keep P, fun i => (hf.axis i).keep P⟩

theorem WBox.divMonomial (hf : WBox p m d f) (a : σ × Fin s →₀ ℕ) :
    WBox p m d (MvPolynomial.divMonomial f a) :=
  ⟨(hf.en.divMonomial a).mono (sub_le_self _ (weight_nonneg (energy_nonneg p) a)),
    fun i => ((hf.axis i).divMonomial a).mono (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))⟩

private theorem single_mul_divMonomial_exact {η : Type*} {f : MvPolynomial η K}
    (i : η) (A : ℕ) (hf : ∀ a ∈ f.support, A ≤ a i) :
    (X i)^A * divMonomial f (Finsupp.single i A) = f := by
  classical
  have he : Function.Injective (fun _ : Unit => i) := fun a b _ => Subsingleton.elim a b
  have h := prod_mul_divAxes (f := f) (b := fun _ : Unit => A) he
    (fun m hm _ => hf m hm)
  simpa [divAxes] using h

/-- Split away the two high-base windows, preserving the original WBox
bounds on both quotients. -/
theorem WBox.slotWindow_split [NeZero s] {f : WP (Fin 2) s K} {m : Fin 2 → ℕ}
    (hf : WBox p m d f) (A : ℕ) :
    ∃ g h : WP (Fin 2) s K, WBox p m d g ∧ WBox p m d h ∧
      f = Witt.keep (slotWindow s A) f + X (0,0)^A * g + X (1,0)^A * h := by
  classical
  let F₀ := Witt.keep (fun a : Count.Exps s => A ≤ a (0,0)) f
  let F₁ := Witt.keep (fun a : Count.Exps s => a (0,0) < A ∧ A ≤ a (1,0)) f
  let g := MvPolynomial.divMonomial F₀ (Finsupp.single (0,0) A)
  let h := MvPolynomial.divMonomial F₁ (Finsupp.single (1,0) A)
  have hg : X (0,0)^A * g = F₀ :=
    single_mul_divMonomial_exact _ _ (fun a ha => (mem_support_keep.mp ha).2)
  have hh : X (1,0)^A * h = F₁ :=
    single_mul_divMonomial_exact _ _ (fun a ha => (mem_support_keep.mp ha).2.2)
  refine ⟨g,h,(hf.keep _).divMonomial _,(hf.keep _).divMonomial _,?_⟩
  rw [hg,hh]
  ext a
  simp only [F₀,F₁, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_keep, slotWindow]
  by_cases ha : a (0,0) < A <;> by_cases hb : a (1,0) < A <;>
    simp [ha,hb,le_of_not_gt,not_le_of_gt]

private theorem wt_slotTail_le_energy {s p : ℕ} [NeZero s] (a : Count.Exps s) :
    Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) a := by
  classical
  have hm : Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) (slotTail a) := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ hj
    rw [slotTail, Finsupp.support_filter, Finset.mem_filter] at hj
    have hj' : j ≠ 0 := hj.2
    have hp : 0 ≤ (p:ℝ)^j.val := pow_nonneg (Nat.cast_nonneg _) _
    have hk : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj' (Fin.ext h))
    have hk' : 1 ≤ (j.val:ℝ) := by exact_mod_cast hk
    apply nsmul_le_nsmul_right
    change (p:ℝ)^j.val ≤ (j.val:ℝ)*(p:ℝ)^j.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hp
  exact hm.trans (weight_monotone (energy_nonneg p) (show slotTail a ≤ a from fun i => by
    rw [slotTail, Finsupp.filter_apply]
    split <;> simp))

/-- The low-base window has total weight at most its energy plus the
two bounded base-slot contributions. -/
theorem deg_wt_keep_slotWindow [NeZero s] {f : WP (Fin 2) s K}
    (hf : Deg (energy p) d f) (A : ℕ) :
    Deg (wt p) (d+2*(A:ℝ)) (Witt.keep (slotWindow s A) f) := by
  intro a ha
  have hs : a ∈ f.support ∧ slotWindow s A a := mem_support_keep.mp ha
  have he : Finsupp.weight (energy p) a ≤ d := hf _ hs.1
  have hwt : Finsupp.weight (wt p) a ≤ d + (a (0,0):ℝ) + (a (1,0):ℝ) := by
    nth_rw 1 [← slot_reconstruct a]
    simp only [slotExtend, map_add, Finsupp.weight_single, nsmul_eq_mul, wt, Fin.val_zero,
      pow_zero, mul_one]
    have htail := (wt_slotTail_le_energy a).trans he
    linarith
  have h₀ : (a (0,0):ℝ) ≤ A := by exact_mod_cast hs.2.1.le
  have h₁ : (a (1,0):ℝ) ≤ A := by exact_mod_cast hs.2.2.le
  exact hwt.trans (by linarith)

end Singmaster
