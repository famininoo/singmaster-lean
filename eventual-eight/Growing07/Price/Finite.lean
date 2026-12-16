import OAI.NumberTheory.Transcendence.Arith.Place.Product

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

/-!
Finite-place bookkeeping for §§5–6 of the candidate proof.  Absolute values
and weights here are the OAI ones; in particular the ideal exponent at a
ramified place must be multiplied, not divided, by its ramification index.
-/

variable {K : Type*} [Field K] [NumberField K]

theorem mem_ramified_iff (v : FinPlace K) (x : 𝓞 K) (b : ℕ) :
    x ∈ v.asIdeal ^ (v.e * b) ↔ v.abv (x : K) ≤ ((v.resPrime.val : ℝ)⁻¹)^b := by
  rw [v.mem_pow_iff, zpow_neg, zpow_natCast, pow_mul, v.step_pow_e, inv_pow]

theorem mem_ramified_sub_iff {ℓ : ℕ} (v : FinPlace K) (hℓ : v.resPrime.val = ℓ)
    (x y : 𝓞 K) (b : ℕ) :
    x - y ∈ (v.asIdeal ^ v.e) ^ b ↔
    v.abv ((x : K) - (y : K)) ≤ Real.exp (-(b * Real.log ℓ)) := by
  have hp : 0 < (ℓ : ℝ) := by
    rw [← hℓ]
    exact_mod_cast v.resPrime.property.pos
  rw [← pow_mul, mem_ramified_iff, hℓ, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, inv_pow]
  rfl

/-- The complete finite set of places over any selected rational primes. -/
def above (K : Type*) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    Finset (FinPlace K) :=
  (S.finite_toSet.preimage' (f := fun v : FinPlace K => v.resPrime) fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset (fun _ hv => congrArg Subtype.val hv)).toFinset

@[simp] theorem mem_above {S : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ above K S ↔ v.resPrime ∈ S := by
  simp [above]

/-- Summing all local weights gives the number of simulation primes. -/
theorem sum_weight_above (K : Type*) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    (∑ v ∈ above K S, v.place.weight) = (S.card : ℝ) := by
  let F := S.image (@some Nat.Primes)
  let f (b : Option Nat.Primes) : ℝ := if b ∈ F then 1 else 0
  have hf : Function.support f ⊆ F := fun b hb => by
    by_contra h
    exact hb (ite_eq_right h)
  have hfin := F.finite_toSet.subset hf
  have hs := Place.weighted_base K hfin
  have hwb : Function.HasFiniteSupport (fun v : Place K => v.weight * f v.base) :=
    (Place.hasFiniteSupport_base (K := K) hfin).mul_right Place.weight
  rw [Place.finsum_split hwb,
    finsum_eq_sum_of_support_subset _ hf,
    finsum_eq_sum_of_support_subset _ (s := above K S) (by
      intro v hv
      by_contra h
      exact hv (by simp [f, F, show v.resPrime ∉ S from mt mem_above.mpr h]))] at hs
  have hS : (∑ b ∈ F, f b) = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun b hb => ite_eq_left hb)]
    simp [F, Finset.card_image_of_injective _ (Option.some_injective _)]
  rw [hS] at hs
  rw [← hs]
  simp only [Place.base_inf, show f none = 0 by simp [f, F], mul_zero, Finset.sum_const_zero,
    zero_add]
  exact Finset.sum_congr rfl fun v hv => by simp [f, F, mem_above.mp hv]

end Singmaster.Growing.Price
