import Growing07.Price.Geom
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y] {H : ColdPrice K}
open Real

/-!
Archimedean bookkeeping. The square-root estimate follows the argument
of openai/math (d8a83e95f2784780115951f4e26343f0de305676),
lean/OAI/NumberTheory/ABC/HeightPrice/Menu.lean, Apache-2.0.
We retain the exact 1/2 coefficient in front of the format log.
-/
omit [NumberField K] in
theorem archEu_bound (v : InfinitePlace K) {T : X → K} {b : ℝ}
    (hn : T ≠ 0) (hb : ∀ x, v (T x) ≤ exp b) :
    log (Price.archEu v T) ≤ b + log (Nat.card X) / 2 := by
  apply (log_le_iff_le_exp (Price.archEu_pos v hn)).mpr
  let := Fintype.ofFinite X
  rw [Price.archEu, finsum_eq_sum_of_fintype]
  refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
  calc
    _ ≤ ∑ _x : X, exp b ^ 2 := Finset.sum_le_sum fun x _ =>
      pow_le_pow_left₀ (v.val.nonneg _) (hb x) _
    _ = Nat.card X * exp b ^ 2 := by simp [Nat.card_eq_fintype_card]
    _ ≤ exp (log (Nat.card X)) * exp b ^ 2 :=
      mul_le_mul_of_nonneg_right (le_exp_log _) (sq_nonneg _)
    _ = exp (b + log (Nat.card X) / 2) ^ 2 := by
      simp only [sq, ← exp_add]
      congr 1
      ring

theorem arch_bound {T : X → K} {b : ℝ} (hn : T ≠ 0)
    (hb : ∀ v : InfinitePlace K, ∀ x, v (T x) ≤ exp b) :
    Price.arch T ≤ b + log (Nat.card X) / 2 := by
  unfold Price.arch
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * (b + log (Nat.card X) / 2) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (archEu_bound v hn (hb v)) (Place.inf v).weight_pos.le
    _ = _ := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]

omit [Finite X] in
theorem arch_all_places {T : X → K} {b : ℝ}
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hb : ∀ v : InfinitePlace K, ∀ x, v (T x) ≤ exp b) :
    ∀ v : Place K, ∀ x, v.abv (T x) ≤ exp (Gauge.arch v b) := by
  rintro (v|v) x
  · rw [Gauge.arch_eq ((Gauge.isArch_place _).mpr (Place.isInf_inf _))]
    exact hb v x
  · rw [Gauge.arch_eq_zero ((Gauge.isArch_place _).not.mpr (Place.not_isInf_fin _)), exp_zero]
    exact v.abv_le_one ⟨T x, hi x⟩

end Singmaster.Growing.Price
