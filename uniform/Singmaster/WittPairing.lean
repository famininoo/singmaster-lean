import OAI.NumberTheory.ABC.Split.Pairing

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ}

/-- Pair a mixed polynomial with a translated ordinary probe on any finite
index set containing its ordinary support. -/
theorem wPairing_coeff (f : Split.Mixed σ s K) (h : MvPolynomial σ K)
    (T : Finset (σ →₀ ℕ)) (hT : f.support ⊆ T) (x : σ → K) (m : σ →₀ ℕ) :
    ∑ i : ↥T, f.coeff i.val * C ((translate x (h * monomial i.val 1)).coeff m) =
      (Split.ordShift x (Split.ordinary h * f)).coeff m := by
  classical
  have he : f = ∑ i ∈ T, monomial i (f.coeff i) := by
    calc
      f = ∑ i ∈ f.support, monomial i (f.coeff i) := f.as_sum
      _ = _ := Finset.sum_subset hT (fun i _ hi => by
        have hz : f.coeff i = 0 := by
          by_contra hn
          exact hi (mem_support_iff.mpr hn)
        simp [hz])
  rw [Finset.sum_coe_sort T (fun i => f.coeff i * C ((translate x (h * monomial i 1)).coeff m))]
  conv_rhs => rw [he,Finset.mul_sum,map_sum,coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hmon : (Split.ordinary h : Split.Mixed σ s K) * monomial i (f.coeff i) =
      C (f.coeff i) * Split.ordinary (h * monomial i 1) := by
    rw [map_mul,Split.ordinary_monomial,map_one,← mul_assoc,
      mul_comm (C (f.coeff i)),mul_assoc,C_mul_monomial,mul_one]
  conv_rhs => rw [hmon,map_mul,Split.ordShift_C,← Split.ordinary_translate,coeff_C_mul_apply]
  rfl

/-- The signed, tagged pairing with two potentially different finite
ordinary index sets is the difference of the two shifted mixed coefficients. -/
theorem wPairing_coeff_two_blocks
    (f₁ f₂ : Split.Mixed σ s K) (h₁ h₂ : MvPolynomial σ K)
    (T₁ T₂ : Finset (σ →₀ ℕ)) (hT₁ : f₁.support ⊆ T₁) (hT₂ : f₂.support ⊆ T₂)
    (x : σ → K) (m : σ →₀ ℕ) :
    (∑ i : ↥T₁ ⊕ ↥T₂, Sum.elim
      (fun j => f₁.coeff j.val * C ((translate x (h₁ * monomial j.val 1)).coeff m))
      (fun j => -(f₂.coeff j.val * C ((translate x (h₂ * monomial j.val 1)).coeff m))) i) =
      (Split.ordShift x (Split.ordinary h₁ * f₁ - Split.ordinary h₂ * f₂)).coeff m := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_neg_distrib,← sub_eq_add_neg]
  rw [wPairing_coeff f₁ h₁ T₁ hT₁ x m, wPairing_coeff f₂ h₂ T₂ hT₂ x m, map_sub,MvPolynomial.coeff_sub_apply]

end Singmaster
