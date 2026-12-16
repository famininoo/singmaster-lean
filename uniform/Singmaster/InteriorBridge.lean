import Singmaster.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace Singmaster

/-!
# Exact interface to the interior theorem

`InteriorInput` expresses the main assertion of MRSTT, Theorem 1.3.
It is definitionally compatible with the statement named `MRSTT` in
Mohammad Razeghi's SingmasterBounds repository (commit 6bbbb9385706b1188192799e5a863deb31f4d0e1).
This module does not import that repository or assume its result as an axiom.
-/

def InteriorInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    {x : ℕ × ℕ | x.1.choose x.2 = t ∧
      Real.exp (Real.log (x.1:ℝ) ^ ((2:ℝ)/3+ε)) ≤ (x.2:ℝ) ∧ 2*x.2 ≤ x.1}.ncard ≤ 2

theorem threshold_iff {a k : ℕ} (hk : 1 ≤ k) (ha : 2*k ≤ a) :
    Real.exp (Real.log (a:ℝ) ^ ((2:ℝ)/3+1/30)) ≤ (k:ℝ) ↔
      Real.log (a:ℝ)^7 ≤ Real.log (k:ℝ)^10 := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hp := Real.log_nonneg h₂
  have hq := Real.log_nonneg h₁
  rw [←Real.log_le_log_iff (Real.exp_pos _) (zero_lt_one.trans_le h₁),
    Real.log_exp, ← pow_le_pow_iff_left₀ (Real.rpow_nonneg hp _) hq (by decide : 10 ≠ (0:ℕ)),
    ←Real.rpow_mul_natCast hp,
    show ((2:ℝ)/3+1/30)*((10:ℕ):ℝ)=((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem exact_inner_region (t : ℕ) :
    innerRange t =
    {x : ℕ × ℕ | x.1.choose x.2 = t ∧
      Real.exp (Real.log (x.1:ℝ) ^ ((2:ℝ)/3+1/30)) ≤ (x.2:ℝ) ∧ 2*x.2 ≤ x.1} := by
  ext x
  constructor
  · rintro ⟨⟨hk,ha,ht⟩,he⟩
    exact ⟨ht,(threshold_iff hk ha).mpr he,ha⟩
  · rintro ⟨ht,he,ha⟩
    have hk : 1 ≤ x.2 := Nat.cast_pos.mp ((Real.exp_pos _).trans_le he)
    exact ⟨⟨hk,ha,ht⟩,(threshold_iff hk ha).mp he⟩

theorem publishedInner_of_input (h : InteriorInput) : PublishedInner := by
  obtain ⟨T,hT⟩ := h (1/30) (by norm_num) (by norm_num)
  refine ⟨T,fun t ht => ?_⟩
  rw [exact_inner_region]
  exact hT t ht

theorem of_conflict_and_interior (h : Outer) (hi : InteriorInput) : Statement :=
  of_regions h (interior_of_published (publishedInner_of_input hi))

theorem of_outer_and_interior (h : OuterAsymptotic) (hi : InteriorInput) : Statement :=
  of_conflict_and_interior (outer_of_asymptotic h) hi

end Singmaster
