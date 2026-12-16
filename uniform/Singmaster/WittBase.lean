import OAI.NumberTheory.ABC.Witt.Determinant
import Singmaster.WittEnergy
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Expand

set_option autoImplicit false
namespace Singmaster
open MvPolynomial OAI.NumberTheory.ABC.Witt

private theorem selector_weight {σ : Type*} [DecidableEq σ] (i : σ) (t : σ →₀ ℕ) :
    Finsupp.weight (fun j : σ => if j = i then (1:ℝ) else 0) t = (t i : ℝ) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hi : i ∈ t.support
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [hj]
  · have hzero := Finsupp.notMem_support_iff.mp hi
    rw [hzero, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    simp [hne]

/-- Energy below the characteristic excludes all positive slots, while
single-axis weighted bounds descend to the ordinary polynomial. -/
theorem base_of_energy {σ K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [NeZero s]
    [Fact p.Prime] {a : ℕ} {m : σ → ℕ} {f : WP σ s K}
    (ha : a < p) (he : Deg (energy p) (a:ℝ) f)
    (hd : ∀ i, Deg (scaledWt p (fun j => if j=i then 1 else 0)) ((a:ℝ)*(m i:ℝ)) f) :
    ∃ B : MvPolynomial σ K, rename (fun i => (i,(0:Fin s))) B = f ∧
      ∀ i, B.degreeOf i ≤ a*m i := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  obtain ⟨B,rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i,(0:Fin s)))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i,k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have hk' : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have hkp : (1:ℝ) ≤ (k.val:ℝ) := by exact_mod_cast hk'
        have hpow : (p:ℝ) ≤ (p:ℝ)^k.val := by
          simpa only [pow_one] using pow_le_pow_right₀ hp hk'
        have hw : (p:ℝ)^k.val ≤ energy p (i,k) := by
          change (p:ℝ)^k.val ≤ (k.val:ℝ)*(p:ℝ)^k.val
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hkp (pow_nonneg (by positivity) _)
        have hb := he.le_of_mem_vars (energy_nonneg p) hik
        have ha' : (a:ℝ) < p := by exact_mod_cast ha
        exact (ha'.not_ge ((hpow.trans hw).trans hb)).elim)
  refine ⟨B,rfl,?_⟩
  intro i
  have h := (hd i).rename (v := fun j => if j = i then (1:ℝ) else 0) (j := Prod.fst)
    (fun j => by
      change (if j.1 = i then (1:ℝ) else 0) ≤
        (if j.1 = i then (1:ℝ) else 0) * (p:ℝ)^j.2.val
      split <;> simp [one_le_pow₀ hp])
  rw [rename_rename, show Prod.fst ∘ (fun i : σ => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  rw [degreeOf_le_iff]
  intro t ht
  have h' := h t ht
  change Finsupp.weight (fun j => if j = i then (1:ℝ) else 0) t ≤ _ at h'
  rw [selector_weight] at h'
  exact_mod_cast h'

/-- Raising a base polynomial to a characteristic power both twists its
coefficients by Frobenius and substitutes the corresponding variable powers. -/
theorem rename_base_pow_eq_eval₂_frobenius {σ K : Type*} [Field K] {p s : ℕ}
    [NeZero s] [Fact p.Prime] [CharP K p] (B : MvPolynomial σ K) (k : ℕ) :
    (rename (fun i => (i,(0:Fin s))) B)^(p^k) =
      eval₂ (C.comp (iterateFrobenius K p k)) (fun i => (X (i,(0:Fin s)))^(p^k)) B := by
  let F := (iterateFrobenius (WP σ s K) p k).comp
    (rename (fun i : σ => (i,(0:Fin s)))).toRingHom
  have hF : F = eval₂Hom (C.comp (iterateFrobenius K p k))
      (fun i => (X (i,(0:Fin s)))^(p^k)) := by
    apply ringHom_ext
    · intro c
      change (rename (fun i : σ => (i,(0:Fin s))) (C c))^(p^k) = _
      rw [rename_C, eval₂Hom_C, RingHom.comp_apply]
      exact (map_pow (C : K →+* WP σ s K) c (p^k)).symm
    · intro i
      change (rename (fun i : σ => (i,(0:Fin s))) (X i : MvPolynomial σ K))^(p^k) = _
      simp
  exact DFunLike.congr_fun hF B

theorem rename_base_pow_eq_aeval_map_frobenius {σ K : Type*} [Field K] {p s : ℕ}
    [NeZero s] [Fact p.Prime] [CharP K p] (B : MvPolynomial σ K) (k : ℕ) :
    (rename (fun i => (i,(0:Fin s))) B)^(p^k) =
      aeval (fun i => ((X (i,(0:Fin s))) : WP σ s K)^(p^k))
        (MvPolynomial.map (iterateFrobenius K p k) B) := by
  rw [rename_base_pow_eq_eval₂_frobenius, aeval_def, algebraMap_eq, eval₂_map]

/-- Frobenius on coefficients alone does not increase any axis degree. -/
theorem degreeOf_map_iterateFrobenius_le {σ K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (B : MvPolynomial σ K) (k : ℕ) (i : σ) :
    (MvPolynomial.map (iterateFrobenius K p k) B).degreeOf i ≤ B.degreeOf i := by
  rw [degreeOf_le_iff]
  intro t ht
  exact (degreeOf_le_iff.mp le_rfl) t (support_map_subset _ _ ht)

end Singmaster
