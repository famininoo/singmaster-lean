-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Distance.Prop32
import Singmaster.MRSTT.Distance.IdentityBound
import Singmaster.MRSTT.Scale
import Singmaster.LeftHalf

/-!
# The distance bound (MRSTT Proposition 1.9, proved in Section 3)

If `C(n, m) = C(n', m')` with `m' < m` in the left half and `n'` large, then `m - m'` is smaller
than `exp(log^{2/3+ε} n')`, and so is `n' - n` as soon as `m' ≥ exp(log^{2/3+ε} n')`.
The proof assumes `PrimeEquidistribution` (MRSTT (3.7)). Suppose the conclusion fails. Lemma 3.1
(`exists_good_scale`) provides a scale `P`; the covariance estimates of Proposition 3.2
(`prop32_one`, `prop32_two`), the identity (c1) (`identity_bound`) and the case analysis
(`distance_casework`) give the contradiction.
-/

namespace Singmaster

open scoped Real

theorem choose_lt_choose_succ {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    n.choose r < n.choose (r + 1) := by
  have h := Nat.choose_succ_right_eq n r
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  by_contra hle
  push Not at hle
  have h1 : n.choose (r + 1) * (r + 1) ≤ n.choose r * (r + 1) := Nat.mul_le_mul_right _ hle
  have h3 : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  omega

/-- MRSTT "Fact 0": entries increase along rows up to the middle and decrease down columns. -/
theorem lt_of_choose_eq {n m n' m' : ℕ} (hm'1 : 1 ≤ m') (hm' : m' < m) (hmn : 2 * m ≤ n)
    (h : n.choose m = n'.choose m') : n < n' := by
  by_contra hle
  push Not at hle
  have h1 : n'.choose m' ≤ n.choose m' := Nat.choose_le_choose m' hle
  have h2 : n.choose m' ≤ n.choose (m - 1) :=
    choose_le_choose_of_le_half (by omega) (by omega)
  have h3 : n.choose (m - 1) < n.choose m := by
    have := choose_lt_choose_succ (n := n) (r := m - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  omega

theorem six_nonneg {m m' n n' : ℕ} (hmn : m ≤ n) (hm'n' : m' ≤ n') {N : ℝ}
    (h : Six (m : ℝ) m' n n' N) : 0 ≤ N := by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2 : (m' : ℝ) ≤ n' := by exact_mod_cast hm'n'
  have h3 : (0 : ℝ) ≤ m := by positivity
  have h4 : (0 : ℝ) ≤ m' := by positivity
  have h5 : (0 : ℝ) ≤ n := by positivity
  have h6 : (0 : ℝ) ≤ n' := by positivity
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem six_le {m m' n n' : ℕ} (hmn : m ≤ n) (hm'n' : m' ≤ n') (hnn' : n ≤ n') {N : ℝ}
    (h : Six (m : ℝ) m' n n' N) : N ≤ n' := by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2 : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
  have h3 : (0 : ℝ) ≤ m := by positivity
  have h4 : (0 : ℝ) ≤ m' := by positivity
  have h5 : (m' : ℝ) ≤ n' := by exact_mod_cast hm'n'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem six_vec {m m' n n' N : ℝ} (h : Six m m' n n' N) :
    ∃ a a' b b' : ℤ, |a| ≤ 1 ∧ |a'| ≤ 1 ∧ |b| ≤ 1 ∧ |b'| ≤ 1 ∧
      N = a * m + a' * m' + b * n + b' * n' := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · exact ⟨-1, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp; ring⟩
  · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · exact ⟨0, -1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp; ring⟩
  · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

/-- Dichotomy for all small integer combinations, transported to two of the six numbers. -/
theorem six_pair_dich {m m' n n' B Q Λ' : ℝ}
    (hD : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B → |(b' : ℝ)| ≤ B →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ Q ∨
        Λ' ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'|)
    {N M : ℝ} (hN : Six m m' n n' N) (hM : Six m m' n n' M) {k l : ℤ}
    (hk : |(k : ℝ)| ≤ B / 2) (hl : |(l : ℝ)| ≤ B / 2) :
    |(k : ℝ) * N + l * M| ≤ Q ∨ Λ' ≤ |(k : ℝ) * N + l * M| := by
  obtain ⟨a₁, a₁', b₁, b₁', ha₁, ha₁', hb₁, hb₁', hNe⟩ := six_vec hN
  obtain ⟨a₂, a₂', b₂, b₂', ha₂, ha₂', hb₂, hb₂', hMe⟩ := six_vec hM
  have key : ∀ x y : ℤ, |x| ≤ 1 → |y| ≤ 1 → |((k * x + l * y : ℤ) : ℝ)| ≤ B := by
    intro x y hx hy
    have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
    have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
    push_cast
    calc |(k : ℝ) * x + l * y| ≤ |(k : ℝ) * x| + |(l : ℝ) * y| := abs_add_le _ _
      _ = |(k : ℝ)| * |(x : ℝ)| + |(l : ℝ)| * |(y : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ B / 2 * 1 + B / 2 * 1 := by
          gcongr
          · exact (abs_nonneg _).trans hk
          · exact (abs_nonneg _).trans hl
      _ = B := by ring
  have := hD (k * a₁ + l * a₂) (k * a₁' + l * a₂') (k * b₁ + l * b₂) (k * b₁' + l * b₂')
    (key _ _ ha₁ ha₂) (key _ _ ha₁' ha₂') (key _ _ hb₁ hb₂) (key _ _ hb₁' hb₂')
  have e : (k : ℝ) * N + l * M = ((k * a₁ + l * a₂ : ℤ) : ℝ) * m +
      ((k * a₁' + l * a₂' : ℤ) : ℝ) * m' + ((k * b₁ + l * b₂ : ℤ) : ℝ) * n +
      ((k * b₁' + l * b₂' : ℤ) : ℝ) * n' := by
    rw [hNe, hMe]; push_cast; ring
  rw [e]
  exact this

theorem rpow_three_halves {L : ℝ} (hL : 0 < L) : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL.le (by norm_num)]
  norm_num

theorem hBe8 {P : ℝ} (hP0 : 0 < P) {L : ℝ} (hL : 100 ≤ L) :
    8 * L ^ (1 / 100 : ℝ) * (P / L ^ (1000 : ℝ)) < P * L ^ (1000 : ℝ) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hb : 100 ≤ L ^ (1000 : ℝ) := by
    calc (100 : ℝ) ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha : L ^ (1 / 100 : ℝ) ≤ L ^ (1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha0 : 0 < L ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hb0 : 0 < L ^ (1000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [mul_div_assoc', div_lt_iff₀ hb0]
  have : 8 * L ^ (1 / 100 : ℝ) < L ^ (1000 : ℝ) * L ^ (1000 : ℝ) := by nlinarith
  nlinarith

theorem six_single_dich {m m' n n' B Q Λ' : ℝ} (hB : 2 ≤ B)
    (hD : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B → |(b' : ℝ)| ≤ B →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ Q ∨
        Λ' ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'|)
    {N : ℝ} (hN : Six m m' n n' N) (hN0 : 0 ≤ N) : N ≤ Q ∨ Λ' ≤ N := by
  have := six_pair_dich hD hN hN (k := 0) (l := 1) (by simp; linarith) (by simp; linarith)
  simpa [abs_of_nonneg hN0] using this

/-- **MRSTT Proposition 1.9** (the distance bound), assuming the prime equidistribution
estimate `PrimeEquidistribution` (MRSTT (3.7)). -/
theorem distance_bound (hE : PrimeEquidistribution) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ n m n' m' : ℕ,
      1 ≤ m' → m' < m → 2 * m ≤ n → 2 * m' ≤ n' → n.choose m = n'.choose m' →
      N₀ ≤ n' →
      (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε)) ∧
        (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' →
          (n' : ℝ) - n < Real.exp (Real.log n' ^ (2 / 3 + ε))) := by
  intro ε hε0 hε1
  have hη0 : 0 < ε / 20 := by positivity
  have hη1 : ε / 20 ≤ 1 / 4 := by linarith
  obtain ⟨N₀s, hscale⟩ := exists_good_scale ε hε0 hε1
  obtain ⟨NN0, hNN0, P₁a, hP1a⟩ := prop32_one hE hη0 hη1
  obtain ⟨P₁b, hP1b⟩ := prop32_two hE hη0 hη1
  set P₁ : ℝ := max P₁a (max P₁b (Real.exp 100000)) with hP₁def
  set Λ₁ : ℝ := max 1 (Real.log P₁) with hΛ₁
  refine ⟨max N₀s (Real.exp (Λ₁ ^ (3 / 2 : ℝ)) + 1), ?_⟩
  intro n m n' m' hm'1 hm'm h2m h2m' hc hN
  have hN₀s : N₀s ≤ n' := (le_max_left _ _).trans hN
  have hNbig : Real.exp (Λ₁ ^ (3 / 2 : ℝ)) + 1 ≤ n' := (le_max_right _ _).trans hN
  have hmn : m < n := by omega
  have hnn' : n < n' := lt_of_choose_eq hm'1 hm'm h2m hc
  have hm'n' : m' ≤ n' := by omega
  have hmR : (m' : ℝ) < m := by exact_mod_cast hm'm
  have hmnR : 2 * (m : ℝ) ≤ n := by exact_mod_cast h2m
  have hm'n'R : 2 * (m' : ℝ) ≤ n' := by exact_mod_cast h2m'
  have hnn'R : (n : ℝ) < n' := by exact_mod_cast hnn'
  by_contra hcon
  have hyp : Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (m : ℝ) - m' ∨
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' ∧
        Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (n' : ℝ) - n) := by
    by_cases hA : (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε))
    · right
      by_contra hB
      apply hcon
      refine ⟨hA, fun h1 => ?_⟩
      by_contra h2
      exact hB ⟨h1, not_lt.1 h2⟩
    · left; exact not_lt.1 hA
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := hscale m m' n n' hm'm hmn hnn' hN₀s hyp
  have hP0 : 0 < P := by linarith
  have hPge : P₁ ≤ P := by
    by_contra hlt
    push Not at hlt
    have hlog : Real.log P < Real.log P₁ := Real.log_lt_log hP0 hlt
    have hLpos : 0 < Real.log P := Real.log_pos hP1
    have hLle : Real.log P ≤ Λ₁ := hlog.le.trans (le_max_right _ _)
    have h1 : Real.log P ^ (3 / 2 - ε / 10 : ℝ) ≤ Λ₁ ^ (3 / 2 : ℝ) :=
      calc Real.log P ^ (3 / 2 - ε / 10 : ℝ) ≤ Λ₁ ^ (3 / 2 - ε / 10 : ℝ) :=
            Real.rpow_le_rpow hLpos.le hLle (by linarith)
        _ ≤ Λ₁ ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
    have h2 : (n' : ℝ) ≤ Real.exp (Λ₁ ^ (3 / 2 : ℝ)) := hP2.trans (Real.exp_le_exp.2 h1)
    linarith
  have hPa : P₁a ≤ P := (le_max_left _ _).trans hPge
  have hPb : P₁b ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPge
  have hPe : Real.exp 100000 ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hPge
  have hL5 : 100000 ≤ Real.log P := le_log_of_ge hP0 hPe
  obtain ⟨-, hL100, hBN, hW, hmain⟩ := hP1a P hPa
  obtain ⟨-, -, -, hmain2⟩ := hP1b P hPb
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have hLp1000 : (1 : ℝ) < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hLp100 : (1 : ℝ) < Real.log P ^ (100 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hB8 : 8 ≤ Real.log P ^ (1 / 100 : ℝ) := by
    have : (4 : ℝ) ≤ NN0 := by exact_mod_cast hNN0
    linarith
  have hD1 : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'| := by
    intro a a' b b' h1 h2 h3 h4
    simpa only [pow_one] using hP3 a a' b b' 1 le_rfl h1 h2 h3 h4
  have hnn'le : n ≤ n' := hnn'.le
  have hexpN : ∀ N : ℝ, Six (m : ℝ) m' n n' N →
      N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * (ε / 20))) := by
    intro N hN
    have h1 := six_le (by omega) hm'n' hnn'le hN
    have h2 : (3 : ℝ) / 2 - 2 * (ε / 20) = 3 / 2 - ε / 10 := by ring
    rw [h2]
    exact h1.trans hP2
  have hnonneg : ∀ N : ℝ, Six (m : ℝ) m' n n' N → 0 ≤ N :=
    fun N hN => six_nonneg (by omega) hm'n' hN
  have hH : ∀ N M : ℝ, Six (m : ℝ) m' n n' N → Six (m : ℝ) m' n n' M →
      ∀ k l : ℤ, |k| ≤ (NN0 : ℤ) → |l| ≤ (NN0 : ℤ) →
        |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
          P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M| := by
    intro N M hN hM k l hk hl
    refine six_pair_dich hD1 hN hM ?_ ?_
    · have : |(k : ℝ)| ≤ NN0 := by exact_mod_cast hk
      linarith
    · have : |(l : ℝ)| ≤ NN0 := by exact_mod_cast hl
      linarith
  have hbound : ∀ (j : ℕ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → ∀ N M : ℝ,
      Six (m : ℝ) m' n n' N → Six (m : ℝ) m' n n' M →
      |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
    intro j hj hjL N M hN hM
    refine hmain2 j N M hj hjL (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (six_single_dich (by linarith) hD1 hN (hnonneg N hN)) ?_
    have hDj : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'| :=
      fun a a' b b' h1 h2 h3 h4 => hP3 a a' b b' j (by omega) h1 h2 h3 h4
    exact six_single_dich (by linarith) hDj hM (hnonneg M hM)
  have hn' : (n' : ℝ) ≤ Real.exp (Real.log P * Real.sqrt (Real.log P)) := by
    refine hP2.trans (Real.exp_le_exp.2 ?_)
    rw [← rpow_three_halves (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he : 0 < P / Real.log P ^ (1000 : ℝ) := by positivity
  have heG : P / Real.log P ^ (1000 : ℝ) < P * Real.log P ^ (100 : ℝ) := by
    calc P / Real.log P ^ (1000 : ℝ) ≤ P := div_le_self hP0.le hLp1000.le
      _ < P * Real.log P ^ (100 : ℝ) := by nlinarith
  refine distance_casework (m : ℝ) m' n n' (P / Real.log P ^ (1000 : ℝ))
    (P * Real.log P ^ (100 : ℝ)) (P * Real.log P ^ (1000 : ℝ)) (Real.log P ^ (1 / 100 : ℝ))
    (1 / 10000) (fun N M => cj P 1 N M) (by positivity) hmR (by linarith) (by linarith)
    hnn'R he heG hB8 (hBe8 hP0 hL100) (by norm_num) le_rfl hD1 hP4 ?_ ?_ ?_ ?_
  · intro N M hN hM h
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).1 h
  · intro N M hN hM h1 h2 a b ha hb haB hbB hab hm
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).2.1 h1 h2 a b ha hb haB hbB hab hm
  · intro N M hN hM h1 h2 hno
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).2.2 h1 h2 hno
  · intro N hN
    exact identity_bound hP0 hL5 (by omega) hm'n' hc hnn'le hn' hbound hN

end Singmaster
