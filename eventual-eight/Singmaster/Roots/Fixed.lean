import Singmaster.Asymptotic

/-! Cofinal counterexample sequence for a fixed nontrivial column and
a growing outer column. -/

set_option autoImplicit false
namespace Singmaster.Roots
open Real Filter Topology

structure FixedSequence (d : ℕ) where
  N : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  K : ℕ → ℕ
  spec : ∀ n, 2*d ≤ a n ∧ 2*K n ≤ b n ∧ d < K n ∧
    (a n).choose d = N n ∧ (b n).choose (K n) = N n ∧
    n+2 ≤ K n ∧ K n^(n*K n) ≤ N n

namespace FixedSequence
variable {d : ℕ} (F : FixedSequence d) (n : ℕ)

theorem fixed_big : 2*d ≤ F.a n := (F.spec n).1
theorem grow_big : 2*F.K n ≤ F.b n := (F.spec n).2.1
theorem lt_grow : d < F.K n := (F.spec n).2.2.1
theorem fixed_choose : (F.a n).choose d = F.N n := (F.spec n).2.2.2.1
theorem grow_choose : (F.b n).choose (F.K n) = F.N n := (F.spec n).2.2.2.2.1
theorem index_le : n+2 ≤ F.K n := (F.spec n).2.2.2.2.2.1
theorem power_le : F.K n^(n*F.K n) ≤ F.N n := (F.spec n).2.2.2.2.2.2
theorem Kpos : 0 < F.K n := by have := F.index_le n; omega
theorem K_le_N : F.K n ≤ F.N n := by
  have h := row_le_choose (F.Kpos n) (F.grow_big n)
  rw [F.grow_choose n] at h
  have := F.grow_big n
  omega

theorem ratio (hn : 0 < n) :
    0 ≤ (F.K n:ℝ)*log (F.K n)/log (F.N n) ∧
    (F.K n:ℝ)*log (F.K n)/log (F.N n) ≤ 1/(n:ℝ) := by
  have hk : (1:ℝ) ≤ F.K n := by exact_mod_cast (F.Kpos n)
  have hN : (1:ℝ) < F.N n := by
    exact_mod_cast (show 1 < F.N n by linarith [F.index_le n,F.K_le_N n])
  have hp : (F.K n:ℝ)^(n*F.K n) ≤ (F.N n:ℝ) := by exact_mod_cast F.power_le n
  have hl := log_le_log (pow_pos (zero_lt_one.trans_le hk) _) hp
  rw [log_pow,Nat.cast_mul] at hl
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (log_nonneg hk)) (log_pos hN).le
  · rw [div_le_div_iff₀ (log_pos hN) (Nat.cast_pos.mpr hn),one_mul]
    nlinarith only [hl]

theorem K_tendsto : Tendsto F.K atTop atTop := by
  exact tendsto_atTop_mono (fun n => by change n ≤ F.K n; have := F.index_le n; omega) tendsto_id

theorem log_tendsto : Tendsto (fun n => log (F.N n)) atTop atTop := by
  have h : Tendsto F.N atTop atTop :=
    tendsto_atTop_mono F.K_le_N F.K_tendsto
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

theorem ratio_tendsto :
    Tendsto (fun n => (F.K n:ℝ)*log (F.K n)/log (F.N n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_one_div_atTop_nhds_zero_nat
  · exact (eventually_gt_atTop (0:ℕ)).mono (fun n hn => (F.ratio n hn).1)
  · exact (eventually_gt_atTop (0:ℕ)).mono (fun n hn => (F.ratio n hn).2)

end FixedSequence
end Singmaster.Roots

