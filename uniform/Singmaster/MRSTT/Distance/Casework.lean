-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Case analysis of MRSTT Section 3

The pure inequality bookkeeping of the three-case contradiction of MRSTT Section 3, abstracted
from the analytic covariance input (Proposition 3.2) and the arithmetic input (Lemma 3.1).
-/

namespace Singmaster

/-- The six numbers `m, n - m, n, m', n' - m', n'` of MRSTT Section 3. -/
def Six (m m' n n' N : ℝ) : Prop :=
  N = m ∨ N = n - m ∨ N = n ∨ N = m' ∨ N = n' - m' ∨ N = n'

set_option maxHeartbeats 4000000 in
-- The whole three-case argument is one large theorem; it needs more than the default heartbeats.
theorem distance_casework (m m' n n' e G Λ B δ : ℝ) (c : ℝ → ℝ → ℝ)
    (hm' : 0 ≤ m') (hmm' : m' < m) (hmn : 2 * m ≤ n) (hm'n' : 2 * m' ≤ n') (hnn' : n < n')
    (he : 0 < e) (heG : e < G) (hB : 8 ≤ B) (hΛ : 8 * B * e < Λ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10000)
    -- Lemma 3.1 (ii) for j = 1: dichotomy for small integer combinations
    (hD : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B → |(b' : ℝ)| ≤ B →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ e ∨
        Λ ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'|)
    -- Lemma 3.1 (iii): separation
    (hS : G ≤ m - m' ∨ (G ≤ m' ∧ G ≤ n' - n))
    -- Proposition 3.2 (ii): a number `≈ 0` has tiny covariance
    (hcii : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → (N ≤ e ∨ M ≤ e) → |c N M| ≤ δ)
    -- Proposition 3.2 (iii): coprime proportionality `aN ≈ bM` gives `1/(12ab)`
    (hciii : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        |(a : ℝ) * N - b * M| ≤ e → |c N M - 1 / (12 * a * b)| ≤ δ)
    -- Proposition 3.2 (iv): no such proportionality gives tiny covariance
    (hciv : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        e < |(a : ℝ) * N - b * M|) → |c N M| ≤ δ)
    -- identity (c1): covariance of both sides of (1.13) with {N/p}
    (hcid : ∀ N : ℝ, Six m m' n n' N →
      |(c N m + c N (n - m) - c N n) - (c N m' + c N (n' - m') - c N n')| ≤ δ) :
    False := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hBe : (B + 1) * e < Λ := by
    have : 0 ≤ e * (7 * B - 1) := mul_nonneg he.le (by linarith)
    nlinarith
  -- closure of the dichotomy
  have hcl : ∀ (a a' b b' : ℤ) (y : ℝ), |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B →
      |(b' : ℝ)| ≤ B → y = a * m + a' * m' + b * n + b' * n' → |y| ≤ (B + 1) * e → |y| ≤ e := by
    intro a a' b b' y ha ha' hb hb' hy hye
    have h := hD a a' b b' ha ha' hb hb'
    rw [← hy] at h
    rcases h with h | h
    · exact h
    · exfalso; linarith
  have s1 : Six m m' n n' m := Or.inl rfl
  have s2 : Six m m' n n' (n - m) := Or.inr (Or.inl rfl)
  have s3 : Six m m' n n' n := Or.inr (Or.inr (Or.inl rfl))
  have s4 : Six m m' n n' m' := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have s5 : Six m m' n n' (n' - m') := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have s6 : Six m m' n n' n' := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  -- lower bound
  have hL : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → -δ ≤ c N M := by
    intro N M hN hM
    by_cases h1 : N ≤ e ∨ M ≤ e
    · have := (abs_le.mp (hcii N M hN hM h1)).1
      linarith
    · push Not at h1
      by_cases h2 : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
          |(a : ℝ) * N - b * M| ≤ e
      · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h2
        have h3 := (abs_le.mp (hciii N M hN hM h1.1 h1.2 a b ha hb haB hbB hab h)).1
        have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
        have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
        have hpos : (0 : ℝ) < 1 / (12 * a * b) :=
          div_pos one_pos (mul_pos (mul_pos (by norm_num) ha') hb')
        linarith
      · push Not at h2
        have := (abs_le.mp (hciv N M hN hM h1.1 h1.2
          (fun a b ha hb haB hbB hab => h2 a b ha hb haB hbB hab))).1
        linarith
  -- generic upper bound
  have hU : ∀ N M r : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M → 0 ≤ r →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        |(a : ℝ) * N - b * M| ≤ e → 1 / (12 * (a : ℝ) * b) ≤ r) → c N M ≤ r + δ := by
    intro N M r hN hM hNe hMe hr hmatch
    by_cases h2 : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
        |(a : ℝ) * N - b * M| ≤ e
    · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h2
      have h3 := (abs_le.mp (hciii N M hN hM hNe hMe a b ha hb haB hbB hab h)).2
      have h4 := hmatch a b ha hb haB hbB hab h
      linarith
    · push Not at h2
      have := (abs_le.mp (hciv N M hN hM hNe hMe
        (fun a b ha hb haB hbB hab => h2 a b ha hb haB hbB hab))).2
      linarith
  have hinv : ∀ (a b : ℕ) (k : ℝ), 0 < k → k ≤ (a : ℝ) * b →
      1 / (12 * (a : ℝ) * b) ≤ 1 / (12 * k) := by
    intro a b k hk hkab
    apply one_div_le_one_div_of_le (by linarith)
    rw [mul_assoc]
    linarith
  have hU1 : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M → e < |N - M| →
      c N M ≤ 1 / 24 + δ := by
    intro N M hN hM hNe hMe hNM
    apply hU N M _ hN hM hNe hMe (by norm_num)
    intro a b ha hb haB hbB hab h
    by_cases h2 : 2 ≤ a * b
    · have h2' : (2 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast h2
      have := hinv a b 2 (by norm_num) h2'
      have h24 : (12 : ℝ) * 2 = 24 := by norm_num
      rw [h24] at this
      exact this
    · exfalso
      have h1 : a * b = 1 := by
        have : 0 < a * b := Nat.mul_pos ha hb
        omega
      obtain ⟨rfl, rfl⟩ := mul_eq_one.mp h1
      norm_num at h
      linarith
  have hU2 : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M → e < |N - M| →
      e < |2 * N - M| → e < |N - 2 * M| → c N M ≤ 1 / 36 + δ := by
    intro N M hN hM hNe hMe hNM h2NM hN2M
    apply hU N M _ hN hM hNe hMe (by norm_num)
    intro a b ha hb haB hbB hab h
    by_cases h2 : 3 ≤ a * b
    · have h2' : (3 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast h2
      have := hinv a b 3 (by norm_num) h2'
      have h24 : (12 : ℝ) * 3 = 36 := by norm_num
      rw [h24] at this
      exact this
    · exfalso
      push Not at h2
      have ha2 : a ≤ 2 := by
        by_contra hh
        push Not at hh
        have : 3 ≤ a * b := by nlinarith
        omega
      have hb2 : b ≤ 2 := by
        by_contra hh
        push Not at hh
        have : 3 ≤ a * b := by nlinarith
        omega
      interval_cases a <;> interval_cases b <;> norm_num at h h2 <;> linarith
  have hE : ∀ N : ℝ, Six m m' n n' N → e < N → |c N N - 1 / 12| ≤ δ := by
    intro N hN hNe
    have := hciii N N hN hN hNe hNe 1 1 le_rfl le_rfl (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
      (by simp only [Nat.cast_one, one_mul, sub_self, abs_zero]; exact he.le)
    norm_num at this
    exact this
  have hswap : ∀ N M M' : ℝ, Six m m' n n' N → Six m m' n n' M → Six m m' n n' M' →
      e < N → e < M → e < M' →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        (|(a : ℝ) * N - b * M| ≤ e ↔ |(a : ℝ) * N - b * M'| ≤ e)) →
      |c N M - c N M'| ≤ 2 * δ := by
    intro N M M' hN hM hM' hNe hMe hM'e hiff
    by_cases h2 : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
        |(a : ℝ) * N - b * M| ≤ e
    · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h2
      have h' := (hiff a b ha hb haB hbB hab).mp h
      obtain ⟨e1, e1'⟩ := abs_le.mp (hciii N M hN hM hNe hMe a b ha hb haB hbB hab h)
      obtain ⟨e2, e2'⟩ := abs_le.mp (hciii N M' hN hM' hNe hM'e a b ha hb haB hbB hab h')
      rw [abs_le]
      constructor <;> linarith
    · push Not at h2
      have h2' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
          e < |(a : ℝ) * N - b * M'| := by
        intro a b ha hb haB hbB hab
        by_contra hcon
        push Not at hcon
        have := (hiff a b ha hb haB hbB hab).mpr hcon
        have := h2 a b ha hb haB hbB hab
        linarith
      obtain ⟨e1, e1'⟩ := abs_le.mp (hciv N M hN hM hNe hMe
        (fun a b ha hb haB hbB hab => h2 a b ha hb haB hbB hab))
      obtain ⟨e2, e2'⟩ := abs_le.mp (hciv N M' hN hM' hNe hM'e h2')
      rw [abs_le]
      constructor <;> linarith
  -- the three cases
  rcases le_or_gt m' e with hc1 | hc1
  · -- Case 1: `m' ≈ 0`
    have hme : e < m := by
      rcases hS with h | h
      · linarith
      · linarith [h.1]
    have hn1 : e < n - m := by linarith
    have hn2 : e < n := by linarith
    have hn3 : e < n' - m' := by linarith
    have hn4 : e < n' := by linarith
    obtain ⟨hc0a, hc0b⟩ := abs_le.mp (hcid m s1)
    obtain ⟨hcm'a, hcm'b⟩ := abs_le.mp (hcii m m' s1 s4 (Or.inr hc1))
    obtain ⟨hcmma, hcmmb⟩ := abs_le.mp (hE m s1 hme)
    have hcmn1 := hL m (n - m) s1 s2
    obtain ⟨hsw1, hsw2⟩ := abs_le.mp (hswap m (n' - m') n' s1 s5 s6 hme hn3 hn4 (by
      intro a b ha hb haB hbB hab
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hbm : (b : ℝ) * m' ≤ B * e := mul_le_mul hbB hc1 hm' hB0.le
      have hbm0 : 0 ≤ (b : ℝ) * m' := mul_nonneg hb0 hm'
      constructor
      · intro h
        refine hcl a 0 0 (-(b : ℤ)) _ (by simpa using haB) (by simp; linarith)
          (by simp; linarith) (by simpa using hbB) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith
      · intro h
        refine hcl a (b : ℤ) 0 (-(b : ℤ)) _ (by simpa using haB) (by simpa using hbB)
          (by simp; linarith) (by simpa using hbB) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith))
    have hu := hU1 m n s1 s3 hme hn2 (by
      rw [abs_of_neg (by linarith)]
      linarith)
    linarith
  rcases le_or_gt (m - m') e with hc2 | hc2
  · -- Case 3: `m ≈ m'`, `m' ≉ 0`
    have hnn'e : e < n' - n := by
      rcases hS with h | h
      · linarith
      · linarith [h.2]
    have hme : e < m := by linarith
    have hn1 : e < n - m := by linarith
    have hn2 : e < n := by linarith
    have hn3 : e < n' - m' := by linarith
    have hn4 : e < n' := by linarith
    obtain ⟨hc0a, hc0b⟩ := abs_le.mp (hcid n s3)
    obtain ⟨hsw1, hsw2⟩ := abs_le.mp (hswap n m m' s3 s1 s4 hn2 hme hc1 (by
      intro a b ha hb haB hbB hab
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hbm : (b : ℝ) * (m - m') ≤ B * e := mul_le_mul hbB hc2 (by linarith) hB0.le
      have hbm0 : 0 ≤ (b : ℝ) * (m - m') := mul_nonneg hb0 (by linarith)
      constructor
      · intro h
        refine hcl 0 (-(b : ℤ)) a 0 _ (by simp; linarith) (by simpa using hbB)
          (by simpa using haB) (by simp; linarith) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith
      · intro h
        refine hcl (-(b : ℤ)) 0 a 0 _ (by simpa using hbB) (by simp; linarith)
          (by simpa using haB) (by simp; linarith) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith))
    obtain ⟨hnna, hnnb⟩ := abs_le.mp (hE n s3 hn2)
    have hL5 := hL n (n' - m') s3 s5
    have hsum : 1 / 12 - 5 * δ ≤ c n (n - m) + c n n' := by linarith
    by_cases e1 : |n - 2 * (n - m)| ≤ e
    · by_cases e2 : |2 * n - n'| ≤ e
      · obtain ⟨e1a, e1b⟩ := abs_le.mp e1
        obtain ⟨e2a, e2b⟩ := abs_le.mp e2
        have v1 := hciii n (n - m) s3 s2 hn2 hn1 1 2 le_rfl (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have v2 := hciii n n' s3 s6 hn2 hn4 2 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have hy : |3 * n - 2 * (n' - m')| ≤ e := by
          refine hcl 0 2 3 (-2) _ (by simp; linarith) (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (by push_cast; ring) ?_
          rw [abs_le]
          constructor <;> nlinarith
        have v3 := hciii n (n' - m') s3 s5 hn2 hn3 3 2 (by norm_num) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; obtain ⟨y1, y2⟩ := abs_le.mp hy; constructor <;> linarith)
        norm_num at v1 v2 v3
        obtain ⟨v1a, v1b⟩ := abs_le.mp v1
        obtain ⟨v2a, v2b⟩ := abs_le.mp v2
        obtain ⟨v3a, v3b⟩ := abs_le.mp v3
        linarith
      · push Not at e2
        have u1 := hU1 n (n - m) s3 s2 hn2 hn1 (by
          rw [abs_of_pos (by linarith)]; linarith)
        have u2 := hU2 n n' s3 s6 hn2 hn4 (by
          rw [abs_of_neg (by linarith)]; linarith) e2 (by
          rw [abs_of_neg (by linarith)]; linarith)
        linarith
    · push Not at e1
      have u1 := hU2 n (n - m) s3 s2 hn2 hn1 (by
          rw [abs_of_pos (by linarith)]; linarith) (by
          rw [abs_of_pos (by linarith)]; linarith) e1
      have u2 := hU1 n n' s3 s6 hn2 hn4 (by
          rw [abs_of_neg (by linarith)]; linarith)
      linarith
  · -- Case 2: `m ≉ m'`, `m' ≉ 0`
    have hme : e < m := by linarith
    have hn1 : e < n - m := by linarith
    have hn2 : e < n := by linarith
    have hn3 : e < n' - m' := by linarith
    have hn4 : e < n' := by linarith
    obtain ⟨hc0a, hc0b⟩ := abs_le.mp (hcid m' s4)
    obtain ⟨hmma, hmmb⟩ := abs_le.mp (hE m' s4 hc1)
    have hcn := hL m' n s4 s3
    have hL5 := hL m' (n' - m') s4 s5
    have hdiff : -2 * δ ≤ c m' (n' - m') - c m' n' := by
      by_cases h : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
          |(a : ℝ) * m' - b * n'| ≤ e
      · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h
        obtain ⟨h1, h2⟩ := abs_le.mp h
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hba : b < a := by
          by_contra hh
          push Not at hh
          have h3 : (a : ℝ) ≤ b := Nat.cast_le.mpr hh
          have h4 : (a : ℝ) * m' ≤ b * m' := mul_le_mul_of_nonneg_right h3 hm'
          have h5 : (1 : ℝ) * m' ≤ b * m' :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hm'
          have h6 : (b : ℝ) * (2 * m') ≤ b * n' := mul_le_mul_of_nonneg_left hm'n' hb0
          linarith
        have hd : ((a - b : ℕ) : ℝ) = a - b := Nat.cast_sub hba.le
        have hdle : ((a - b : ℕ) : ℝ) ≤ a := by rw [hd]; linarith
        have hdpos : (0 : ℝ) < ((a - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcop : Nat.Coprime (a - b) b := (Nat.coprime_sub_self_left hba.le).mpr hab
        have v1 := hciii m' (n' - m') s4 s5 hc1 hn3 (a - b) b (by omega) hb
          (by linarith) hbB hcop (by
            rw [hd, abs_le]
            constructor <;> nlinarith)
        have v2 := hciii m' n' s4 s6 hc1 hn4 a b ha hb haB hbB hab h
        obtain ⟨v1a, v1b⟩ := abs_le.mp v1
        obtain ⟨v2a, v2b⟩ := abs_le.mp v2
        have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
        have hb1 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
        have hle : 1 / (12 * (a : ℝ) * b) ≤ 1 / (12 * ((a - b : ℕ) : ℝ) * b) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : ((a - b : ℕ) : ℝ) * b ≤ a * b := mul_le_mul_of_nonneg_right hdle hb0
          nlinarith
        linarith
      · push Not at h
        have := abs_le.mp (hciv m' n' s4 s6 hc1 hn4
          (fun a b ha hb haB hbB hab => h a b ha hb haB hbB hab))
        linarith [this.1, this.2]
    have hCsum : 1 / 12 - 4 * δ ≤ c m' m + c m' (n - m) - c m' n := by linarith
    by_cases e1 : |m - 2 * m'| ≤ e
    · by_cases e2 : |n - m - 2 * m'| ≤ e
      · obtain ⟨e1a, e1b⟩ := abs_le.mp e1
        obtain ⟨e2a, e2b⟩ := abs_le.mp e2
        have hy : |4 * m' - n| ≤ e := by
          have : |n - 4 * m'| ≤ e := by
            refine hcl 0 (-4) 1 0 _ (by simp; linarith) (by simp; linarith) (by simp; linarith)
              (by simp; linarith) (by push_cast; ring) ?_
            rw [abs_le]
            constructor <;> nlinarith
          rw [abs_sub_comm]
          exact this
        have v1 := hciii m' m s4 s1 hc1 hme 2 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have v2 := hciii m' (n - m) s4 s2 hc1 hn1 2 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have v3 := hciii m' n s4 s3 hc1 hn2 4 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; obtain ⟨y1, y2⟩ := abs_le.mp hy; constructor <;> linarith)
        norm_num at v1 v2 v3
        obtain ⟨v1a, v1b⟩ := abs_le.mp v1
        obtain ⟨v2a, v2b⟩ := abs_le.mp v2
        obtain ⟨v3a, v3b⟩ := abs_le.mp v3
        linarith
      · push Not at e2
        have u1 := hU1 m' m s4 s1 hc1 hme (by
          rw [abs_of_neg (by linarith)]; linarith)
        have u2 := hU2 m' (n - m) s4 s2 hc1 hn1 (by
          rw [abs_of_neg (by linarith)]; linarith) (by
          rw [abs_sub_comm]; exact e2) (by
          rw [abs_of_neg (by linarith)]; linarith)
        linarith
    · push Not at e1
      have u1 := hU2 m' m s4 s1 hc1 hme (by
          rw [abs_of_neg (by linarith)]; linarith) (by
          rw [abs_sub_comm]; exact e1) (by
          rw [abs_of_neg (by linarith)]; linarith)
      have u2 := hU1 m' (n - m) s4 s2 hc1 hn1 (by
          rw [abs_of_neg (by linarith)]; linarith)
      linarith

end Singmaster
