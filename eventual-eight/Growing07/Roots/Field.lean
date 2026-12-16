import Growing07.Roots.Match
import Growing07.Price.Finite
import Mathlib.FieldTheory.Normal.Basic

/-! One normal number field for all simulation tables (and a square root
of -1).  Root sets and their local matches live in the ring of integers
itself and use the same finite places as OAI's comparison theorem. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

open NumberField OAI.NumberTheory.Transcendence.Arith

theorem split_integral {K : Type*} [Field K] [NumberField K] {F : ℤ[X]} (hF : F.Monic)
    (hs : (F.map (algebraMap ℤ K)).Splits) :
    (F.map (Int.castRingHom (𝓞 K))).Splits := by
  apply Splits.of_splits_map_of_injective (i := algebraMap (𝓞 K) K)
    RingOfIntegers.coe_injective
  · rw [Polynomial.map_map]
    convert hs using 2
    exact RingHom.ext_int _ _
  · intro a ha
    rw [Polynomial.map_map] at ha
    rw [RingHom.ext_int ((algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K))) (algebraMap ℤ K)] at ha
    have hi : IsIntegral ℤ a := by
      refine ⟨F,hF,?_⟩
      rw [eval₂_eq_eval_map]
      exact isRoot_of_mem_roots ha
    exact ⟨⟨a,hi⟩,rfl⟩

theorem single_field {F : ℤ[X]} (hF : F.Monic) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Normal ℚ K ∧ (F.map (Int.castRingHom (𝓞 K))).Splits := by
  let P := F.map (algebraMap ℤ ℚ)
  let K := P.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K,inferInstance,inferInstance,inferInstance,split_integral hF ?_⟩
  have h := SplittingField.splits P
  unfold P at h
  rw [Polynomial.map_map] at h
  convert h using 2
  exact RingHom.ext_int _ _

theorem simultaneous_field {ι : Type*} [Fintype ι] (F : ι → ℤ[X]) (hF : ∀ i, (F i).Monic) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Normal ℚ K ∧ (∃ ι₀ : 𝓞 K, ι₀^2 = -1) ∧
        ∀ i, ((F i).map (Int.castRingHom (𝓞 K))).Splits := by
  let J := X^2 + C (1:ℤ)
  let A := J * ∏ i, F i
  have ha : A.Monic := (monic_X_pow_add_C _ (by decide : (2:ℕ) ≠ 0)).mul
    (monic_prod_of_monic _ _ (fun i _ => hF i))
  obtain ⟨K,hK,hN,hn,hs⟩ := single_field ha
  let φ := Int.castRingHom (𝓞 K)
  have hd {Q : ℤ[X]} (hQ : Q ∣ A) : (Q.map φ).Splits :=
    hs.of_dvd (ha.map φ).ne_zero (Polynomial.map_dvd φ hQ)
  refine ⟨K,hK,hN,hn,?_,?_⟩
  · have hj := hd (dvd_mul_right J (∏ i, F i))
    unfold J at hj
    rw [Polynomial.map_add,Polynomial.map_pow,map_X,map_C,map_one] at hj
    obtain ⟨i,hi⟩ := hj.exists_eval_eq_zero (by
      rw [degree_X_pow_add_C (by decide : 0 < 2)]; norm_num)
    rw [eval_add,eval_pow,eval_X,eval_C] at hi
    exact ⟨i,eq_neg_of_add_eq_zero_left hi⟩
  · intro i
    exact hd ((dvd_prod_of_mem F (mem_univ i)).trans (dvd_mul_left _ _))

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {ℓ r : ℕ}

theorem prime_power_mem (hv : v.resPrime.val = ℓ) (r : ℕ) :
    ((ℓ^r : ℕ) : 𝓞 K) ∈ v.asIdeal ^ (v.e * r) := by
  rw [← hv, Price.mem_ramified_iff]
  simp only [Nat.cast_pow, map_natCast,
    map_pow, v.abv_resPrime, le_refl]

namespace Star
variable {G a U u : ℕ} (S : Star a U) (h : G.Coprime (ℓ^r))
local notation "ι" => Int.castRingHom (𝓞 K)

theorem atPlace (hv : v.resPrime.val = ℓ) (hr : 0 < r) (hbad : ¬ ℓ ∣ S.bad)
    (hu : u < U) (hs : ((S.sim h).map ι).Splits) :
    ∃ t ∈ S.active h (𝓞 K), t - (node a u : 𝓞 K) ∈ (v.asIdeal ^ v.e)^r ∧
      ∀ t' : 𝓞 K, ((S.sim h).map ι).eval t' = 0 → t' - (node a u : 𝓞 K) ∈ v.asIdeal → t' = t := by
  have hp : ℓ.Prime := hv ▸ v.resPrime.property
  let : Fact ℓ.Prime := ⟨hp⟩
  rw [← pow_mul]
  exact S.match_active v.asIdeal h (S.good_power hp hbad r) hu (Nat.mul_pos v.e_pos hr)
    (prime_power_mem v hv r) hs

end Star

end Singmaster.Growing.Roots
