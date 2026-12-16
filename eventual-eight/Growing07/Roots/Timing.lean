import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Shared clock definitions. The large real argument is H = log N;
the constant scale CH is charged separately in 'scale'. The index B of
the transport family is real, unrelated to the natural D₀ of the probe. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Timing
open Real Filter

def top (H : ℝ) : ℕ := ⌈H⌉₊
def D₀ (q t : ℕ) : ℕ := t+200*q
def CH (q t : ℕ) : ℝ := (D₀ q t:ℝ)+1
def scale (q t T : ℕ) (H : ℝ) : ℝ := CH q t*T*H
def zeta (q t : ℕ) : ℝ := 1/(100*CH q t)

def volume (n : ℕ) (B : ℝ) : ℝ := n*B
def words (X : ℝ) : ℕ := ⌈exp (100*X)⌉₊
def bits (X : ℝ) (T : ℕ) : ℕ := ⌊exp (-10*X)*T⌋₊
def count (X : ℝ) : ℕ := ⌈exp (900*X)⌉₊
def low (X : ℝ) : ℝ := exp (-400*X)
def high (X : ℝ) : ℝ := exp (-399*X)

theorem CH_pos (q t : ℕ) : 0 < CH q t := by unfold CH; positivity
theorem CH_one (q t : ℕ) : 1 ≤ CH q t := by unfold CH; simp
theorem zeta_pos (q t : ℕ) : 0 < zeta q t :=
  div_pos one_pos (mul_pos (by norm_num) (CH_pos ..))

theorem zeta_le (q t : ℕ) : zeta q t ≤ 1 := by
  rw [zeta,div_le_iff₀ (mul_pos (by norm_num) (CH_pos ..))]
  linarith [CH_one q t]

theorem zeta_scale (q t T : ℕ) (H : ℝ) :
    zeta q t * scale q t T H = T*H/100 := by
  have h := (CH_pos q t).ne'
  rw [zeta,scale]
  field_simp

theorem le_top (H : ℝ) : H ≤ (top H : ℝ) := Nat.le_ceil _

theorem top_le {H : ℝ} (h : 1 ≤ H) : (top H:ℝ) ≤ 2*H := by
  unfold top
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]

theorem low_pos (X : ℝ) : 0 < low X := exp_pos _
theorem high_pos (X : ℝ) : 0 < high X := exp_pos _

theorem low_lt_high {X : ℝ} (hX : 0 < X) : low X < high X :=
  exp_lt_exp.mpr (by linarith)

theorem words_pos (X : ℝ) : 0 < words X := Nat.ceil_pos.mpr (exp_pos _)
theorem count_pos (X : ℝ) : 0 < count X := Nat.ceil_pos.mpr (exp_pos _)
theorem le_words (X : ℝ) : exp (100*X) ≤ (words X:ℝ) := Nat.le_ceil _
theorem le_count (X : ℝ) : exp (900*X) ≤ (count X:ℝ) := Nat.le_ceil _

theorem words_le {X : ℝ} (hX : 0 ≤ X) : (words X:ℝ) ≤ 2*exp (100*X) :=
  top_le (one_le_exp (by positivity))

theorem count_le {X : ℝ} (hX : 0 ≤ X) : (count X:ℝ) ≤ 2*exp (900*X) :=
  top_le (one_le_exp (by positivity))
end Singmaster.Growing.Roots.Timing
