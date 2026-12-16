import Growing07.Transport.Budget

/-!
# Geometric schedule and evenly summable widths

Use a symmetric pair of geometric tails, rather than a square root at
one end and an exponential at the other. Since (1+1/(32s))² ≤ 1+1/(8s),
this also pays the height of every move on the final part of the grid.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Real Filter Finset
variable {s : ℕ} [NeZero s] {A L Z δ : ℝ} {i n : ℕ}

def turn (s : ℕ) := 1 + 1/(32*(s:ℝ))
def atten (s : ℕ) := (turn s)⁻¹
def extent (s : ℕ) := 1 / (1 - atten s)
def level (s : ℕ) (L : ℝ) (i : ℕ) := ratio s ^ i * L
def headroom (s : ℕ) (A : ℝ) := exp (-A/(32*s))
def weight (s : ℕ) (A δ : ℝ) (n i : ℕ) :=
  headroom s A * (atten s ^ i + atten s ^ (n-i)) + δ

theorem nat_pos (s : ℕ) [NeZero s] : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
theorem nat_one (s : ℕ) [NeZero s] : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)

theorem ratio_pos (s : ℕ) [NeZero s] : 0 < ratio s := zero_lt_one.trans (ratio_gt s)
theorem ratio_le (s : ℕ) [NeZero s] : ratio s ≤ 2 := by
  have := nat_one s
  unfold ratio
  linarith only [(div_le_one (by linarith : (0:ℝ) < 8*s)).mpr
    (by linarith : (1:ℝ) ≤ 8*s)]

theorem turn_gt (s : ℕ) [NeZero s] : 1 < turn s := by
  have := nat_pos s
  exact lt_add_of_pos_right _ (by positivity)

theorem turn_pos (s : ℕ) [NeZero s] : 0 < turn s := zero_lt_one.trans (turn_gt s)
theorem turn_sq (s : ℕ) [NeZero s] : turn s ^ 2 ≤ ratio s := by
  have hs := nat_one s
  have hp := nat_pos s
  unfold ratio turn
  field_simp
  nlinarith

theorem atten_pos (s : ℕ) [NeZero s] : 0 < atten s := inv_pos.mpr (turn_pos s)
theorem atten_lt (s : ℕ) [NeZero s] : atten s < 1 := inv_lt_one_of_one_lt₀ (turn_gt s)

theorem extent_pos (s : ℕ) [NeZero s] : 0 < extent s :=
  one_div_pos.mpr (sub_pos.mpr (atten_lt s))

theorem atten_le_one (s : ℕ) [NeZero s] (n : ℕ) : atten s ^ n ≤ 1 :=
  pow_le_one₀ (atten_pos s).le (atten_lt s).le

theorem atten_sum (s : ℕ) [NeZero s] (n : ℕ) :
    ∑ i ∈ range n, atten s ^ i ≤ extent s := by
  rw [extent,le_div_iff₀ (sub_pos.mpr (atten_lt s)),mul_sub,mul_one]
  have h := geom_sum_mul (atten s) n
  rw [mul_sub,mul_one] at h
  linarith only [h,pow_nonneg (atten_pos s).le n]

theorem reverse_sum (s : ℕ) [NeZero s] (n : ℕ) :
    ∑ i ∈ range n, atten s ^ (n-i) ≤ extent s := by
  apply le_trans _ (atten_sum s n)
  rw [← sum_range_reflect (fun i => atten s ^ i)]
  exact sum_le_sum fun i hi => pow_le_pow_of_le_one (atten_pos s).le (atten_lt s).le
    (by omega : n-1-i ≤ n-i)

theorem weight_sum (s : ℕ) [NeZero s] (A δ : ℝ) (n : ℕ) :
    ∑ i ∈ range n, weight s A δ n i ≤ headroom s A * (2*extent s) + n*δ := by
  simp only [weight,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (by linarith only [atten_sum s n,reverse_sum s n])
      (exp_pos _).le) _

@[simp] theorem level_zero (s : ℕ) (L : ℝ) : level s L 0 = L := by simp [level]
theorem level_next (s : ℕ) (L : ℝ) (i : ℕ) :
    level s L (i+1) = ratio s * level s L i := by
  unfold level; rw [pow_succ']; ring

theorem level_growth (s : ℕ) (L : ℝ) (i : ℕ) :
    level s L (i+1) = growth s (level s L i) := by
  rw [level_next]; unfold growth gap ratio; ring

theorem level_le (hL : 0 ≤ L) (hi : i ≤ n) : level s L i ≤ level s L n :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (ratio_gt s).le hi) hL

theorem le_level (hL : 0 ≤ L) (i : ℕ) : L ≤ level s L i := by
  simpa only [level_zero] using level_le (s:=s) hL (Nat.zero_le i)

theorem level_pos (hL : 0 < L) (i : ℕ) : 0 < level s L i := hL.trans_le (le_level hL.le _)

theorem level_scale (hL : 0 ≤ L) (hi : i ≤ n) :
    level s L i ≤ level s L n * (atten s ^ (n-i))^2 := by
  rw [atten,inv_pow,inv_pow,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (pow_pos (turn_pos _) _) _)).mpr
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  have h₁ : (turn s ^ 2) ^ (n-i) ≤ ratio s ^ (n-i) :=
    pow_le_pow_left₀ (sq_nonneg _) (turn_sq _) _
  apply (mul_le_mul_of_nonneg_left h₁ (hL.trans (le_level hL i))).trans
  rw [level, level, mul_right_comm, ← pow_add, Nat.add_sub_of_le hi]

theorem weight_left (hδ : 0 ≤ δ) (n i : ℕ) :
    headroom s A * atten s ^ i ≤ weight s A δ n i :=
  le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (atten_pos _).le _))
      (exp_pos _).le) hδ

theorem weight_right (hδ : 0 ≤ δ) (n i : ℕ) :
    headroom s A * atten s ^ (n-i) ≤ weight s A δ n i :=
  le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (atten_pos _).le _))
      (exp_pos _).le) hδ

theorem weight_pos (hδ : 0 ≤ δ) (n i : ℕ) :
    0 < weight s A δ n i :=
  (mul_pos (exp_pos _) (pow_pos (atten_pos s) i)).trans_le (weight_left hδ n i)

theorem weight_floor (s : ℕ) [NeZero s] (A δ : ℝ) (n i : ℕ) : δ ≤ weight s A δ n i := by
  have := atten_pos s
  apply le_add_of_nonneg_left
  unfold headroom
  positivity

theorem weight_cap (hδ : δ ≤ headroom s A) (n i : ℕ) :
    weight s A δ n i ≤ 3*headroom s A := by
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (atten_le_one s i) (atten_le_one s (n-i))) (exp_pos (-A/(32*s))).le
  unfold weight headroom at *
  linarith only [h,hδ]

theorem reciprocal_weight (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hi : i ≤ n) :
    level s L i / weight s A δ n i ≤
      (level s L n / headroom s A) * atten s ^ (n-i) := by
  have hh : 0 < headroom s A := exp_pos _
  have hn := hL.trans (le_level (s:=s) hL n)
  rw [div_le_iff₀ (weight_pos hδ n i)]
  apply (level_scale hL hi).trans
  calc
    _ = level s L n / headroom s A * atten s ^ (n-i) *
        (headroom s A * atten s ^ (n-i)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_right hδ n i)
      (mul_nonneg (div_nonneg hn hh.le) (pow_nonneg (atten_pos _).le _))

theorem level_drift (hA : 32*(s:ℝ) ≤ A) (hL : A ≤ L) (i : ℕ) :
    headroom s (level s L i) ≤ headroom s A * atten s ^ i := by
  have hs := nat_pos s
  have hp : 0 < L := by linarith
  induction i with
  | zero =>
    rw [level_zero,pow_zero,mul_one]
    exact exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hL) (by positivity))
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (atten_pos _).le)
    have h₀ := le_level (s:=s) hp.le i
    have h₁ : 1 / (32*(s:ℝ)) ≤ gap s (level s L i) / (32*s) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
        (by linarith)) (by positivity)
    have hc : turn s ≤ exp (gap s (level s L i) / (32*s)) := by
      unfold turn
      linarith only [h₁,add_one_le_exp (gap s (level s L i)/(32*s))]
    rw [level_growth,headroom,headroom,growth,neg_add,add_div,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [neg_div, exp_neg, atten]
    exact inv_anti₀ (turn_pos s) hc

theorem weight_local (hA : 32*(s:ℝ) ≤ A) (hL : A ≤ L)
    (hδ : 0 ≤ δ) (n i : ℕ) :
    headroom s (level s L i) ≤ weight s A δ n i :=
  (level_drift hA hL i).trans (weight_left hδ n i)

theorem enough {q F C : ℝ} (hδ : 0 ≤ δ) (hL : 1 ≤ L) (hi : i ≤ n)
    (hq : 0 < q) (hend : level s L n ≤ C * q) (hC : 0 < C)
    (h : C * F^2 ≤ headroom s A ^ 2 * q) : F ≤ weight s A δ n i * q := by
  have hh : 0 < headroom s A := exp_pos _
  have hn := (zero_le_one.trans hL).trans (le_level (s:=s) (zero_le_one.trans hL) n)
  have hw := weight_pos (s:=s) (A:=A) hδ n i
  have ha : headroom s A ^ 2 ≤ level s L n * (weight s A δ n i)^2 := by
    calc
      _ ≤ level s L i * headroom s A ^ 2 := le_mul_of_one_le_left (sq_nonneg _)
        (hL.trans (le_level (zero_le_one.trans hL) _))
      _ ≤ level s L n * (atten s ^ (n-i))^2 * headroom s A ^ 2 :=
        mul_le_mul_of_nonneg_right (level_scale (zero_le_one.trans hL) hi) (sq_nonneg _)
      _ = level s L n * (headroom s A * atten s ^ (n-i))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg hh.le (pow_nonneg (atten_pos _).le _)) (weight_right hδ n i) _) hn
  have ht : C * F^2 ≤ C * (weight s A δ n i * q)^2 := by
    calc
      _ ≤ _ := h
      _ ≤ C*q*(weight s A δ n i)^2*q :=
        mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right hend (sq_nonneg _))) hq.le
      _ = _ := by ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_left ht hC) (mul_nonneg hw.le hq.le)

theorem exists_level (s : ℕ) [NeZero s] (hL : 0 < L) (hZ : L ≤ Z) :
    ∃ n : ℕ, Z ≤ level s L n ∧ level s L n ≤ ratio s * Z := by
  have ex : ∃ n : ℕ, Z ≤ level s L n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Z/L) (ratio_gt s)
    exact ⟨n,(div_le_iff₀ hL).mp hn.le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases he : Nat.find ex with
  | zero =>
    rw [level_zero]
    exact hZ.trans (le_mul_of_one_le_left (hL.le.trans hZ) (ratio_gt _).le)
  | succ n =>
    rw [level_next]
    exact mul_le_mul_of_nonneg_left
      (lt_of_not_ge (Nat.find_min ex (show n < Nat.find ex from by omega))).le (ratio_pos _).le

theorem level_total (hL : 0 ≤ L) (n : ℕ) :
    ∑ i ∈ range n, level s L i ≤ level s L n * extent s := by
  have hn := hL.trans (le_level (s:=s) hL n)
  apply le_trans _ (mul_le_mul_of_nonneg_left (reverse_sum s n) hn)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  refine (level_scale hL (mem_range.mp hi).le).trans (mul_le_mul_of_nonneg_left ?_ hn)
  rw [sq]
  exact mul_le_of_le_one_right (pow_nonneg (atten_pos _).le _) (atten_le_one ..)

theorem reciprocal_total (hδ : 0 ≤ δ) (hL : 0 ≤ L) (n : ℕ) :
    ∑ i ∈ range n, level s L i / weight s A δ n i ≤
      level s L n / headroom s A * extent s := by
  have hn := hL.trans (le_level (s:=s) hL n)
  apply le_trans _ (mul_le_mul_of_nonneg_left (reverse_sum s n) (div_nonneg hn (exp_pos _).le))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => reciprocal_weight hδ hL (mem_range.mp hi).le

theorem count_sq (hL : 1 ≤ L) (n : ℕ) :
    (n:ℝ)^2 ≤ (32*(s:ℝ))^2 * level s L n := by
  have hs := nat_pos s
  have h₁ : (n:ℝ) / (32*(s:ℝ)) ≤ turn s ^ n := by
    have ha := one_add_mul_le_pow
      ((show (-2:ℝ) ≤ 0 by norm_num).trans (by positivity : (0 : ℝ) ≤ 1 / (32*s))) n
    rw [← mul_one_div]
    exact le_trans (le_add_of_nonneg_left zero_le_one) ha
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n / (32*(s:ℝ))) h₁ 2
  rw [← pow_mul,Nat.mul_comm n, pow_mul, div_pow, div_le_iff₀ (by positivity)] at h₂
  apply h₂.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sq_nonneg _) (turn_sq _) _).trans
    (le_mul_of_one_le_right (pow_nonneg (ratio_pos s).le _) hL)) (sq_nonneg _)

theorem log_count (hL : 1 ≤ L) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    n * log q ≤ (32*(s:ℝ))^2 * level s L n + q := by
  have ha := log_le_sub_one_of_pos (sqrt_pos.mpr hq)
  rw [log_sqrt hq.le] at ha
  have hb := mul_le_mul_of_nonneg_left (show log q ≤ 2*√q from by linarith) (Nat.cast_nonneg n)
  nlinarith only [hb, sq_nonneg ((n:ℝ) - √q), sq_sqrt hq.le, count_sq (s:=s) hL n]

def stepsCoeff (s : ℕ) := 400 / log (ratio s)

theorem steps_pos (s : ℕ) [NeZero s] : 0 < stepsCoeff s :=
  div_pos (by norm_num) (log_pos (ratio_gt _))

theorem tail_steps {X H : ℝ} (hX : 1 ≤ X) (hH : 0 < H)
    (hn : level s (exp (-388*X)*H) n ≤ 2*H) : (n:ℝ) ≤ stepsCoeff s * X := by
  have hr := ratio_pos s
  have hb := le_of_mul_le_mul_right ((mul_assoc ..).trans_le hn) hH
  have hp : 0 < ratio s ^ n * exp (-388*X) := by positivity
  have hl := log_le_log hp hb
  rw [log_mul (by positivity) (by positivity),log_pow, log_exp] at hl
  rw [stepsCoeff,div_mul_eq_mul_div,le_div_iff₀ (log_pos (ratio_gt s))]
  linarith only [hl,hX,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Singmaster.Growing.Transport.Schedule
