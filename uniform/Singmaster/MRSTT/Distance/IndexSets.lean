-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Distance.Fourier

/-!
# Index-set lemmas for Proposition 3.2 (iii), (iv) of MRSTT

If `|k N + l M| ≤ e` with `k, l` nonzero frequencies of size at most `N0`, then `(k, l)` is
`g (a', -b')` with `a', b'` coprime and `|a' N - b' M| ≤ e`. If a coprime pair `(a, b)` is matched
(`|a N - b M| ≤ e`), all such `(k, l)` are the multiples `κ (a, -b)`.
-/

namespace Singmaster

private lemma mem_freqs' {N0 : ℕ} {k : ℤ} : k ∈ freqs N0 ↔ k ≠ 0 ∧ |k| ≤ N0 := by
  rw [freqs, Finset.mem_erase, Finset.mem_Icc, abs_le]

/-- Removing the gcd from a pair of positive naturals. -/
private lemma idx_core_nat {N M e : ℝ} {N0 : ℕ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpN : p ≤ N0) (hqN : q ≤ N0) (hs : |(p : ℝ) * N - q * M| ≤ e) :
    ∃ a' b' d : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ 1 ≤ d ∧ a' ≤ N0 ∧ b' ≤ N0 ∧ Nat.Coprime a' b' ∧
      p = a' * d ∧ q = b' * d ∧ |(a' : ℝ) * N - b' * M| ≤ e := by
  obtain ⟨a', b', hc, hpa, hqb⟩ := Nat.exists_coprime p q
  have hd : 0 < p.gcd q := Nat.gcd_pos_of_pos_left _ hp
  set d := p.gcd q
  have ha' : 1 ≤ a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h] at hpa; omega
    · exact h
  have hb' : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h] at hqb; omega
    · exact h
  refine ⟨a', b', d, ha', hb', hd, ?_, ?_, hc, hpa, hqb, ?_⟩
  · calc a' ≤ a' * d := Nat.le_mul_of_pos_right _ hd
      _ = p := hpa.symm
      _ ≤ N0 := hpN
  · calc b' ≤ b' * d := Nat.le_mul_of_pos_right _ hd
      _ = q := hqb.symm
      _ ≤ N0 := hqN
  · have h1 : (p : ℝ) * N - q * M = ((a' : ℝ) * N - b' * M) * d := by
      rw [hpa, hqb]; push_cast; ring
    rw [h1, abs_mul] at hs
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hd
    calc |(a' : ℝ) * N - b' * M| ≤ |(a' : ℝ) * N - b' * M| * |(d : ℝ)| :=
          le_mul_of_one_le_right (abs_nonneg _) hd1
      _ ≤ e := hs

/-- A nonzero pair with `|k N + l M| ≤ e` is a multiple of a coprime matched pair. -/
private lemma idx_core_int {N M e Λ : ℝ} {N0 : ℕ} (he : 0 < e) (heΛ : e < Λ)
    (hN : Λ ≤ N) (hM : Λ ≤ M) {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hkN : |k| ≤ N0) (hlN : |l| ≤ N0) (hs : |(k : ℝ) * N + l * M| ≤ e) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ a' ≤ N0 ∧ b' ≤ N0 ∧ Nat.Coprime a' b' ∧
      |(a' : ℝ) * N - b' * M| ≤ e ∧ ∃ g : ℤ, k = g * a' ∧ l = -(g * b') := by
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  rcases lt_or_gt_of_ne hk with hk0 | hk0 <;> rcases lt_or_gt_of_ne hl with hl0 | hl0
  · -- both negative
    exfalso
    have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have h2 : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
    have h3 : (k : ℝ) * N + l * M ≤ -N := by nlinarith
    have := neg_abs_le ((k : ℝ) * N + l * M)
    have := abs_le.1 hs
    linarith [this.1]
  · -- k < 0 < l
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk0.le)
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hl0.le
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hpN : p ≤ N0 := by
      rw [abs_of_neg hk0] at hkN; omega
    have hqN : q ≤ N0 := by
      rw [abs_of_pos hl0] at hlN; omega
    have hkp : (k : ℝ) = -p := by
      have : k = -(p : ℤ) := by omega
      rw [this]; push_cast; ring
    have hlq : (l : ℝ) = q := by exact_mod_cast hq
    have hs' : |(p : ℝ) * N - q * M| ≤ e := by
      rw [hkp, hlq] at hs
      rw [← abs_neg]
      convert hs using 2
      ring
    obtain ⟨a', b', d, ha', hb', hd, ha'N, hb'N, hc, hpa, hqb, hab⟩ :=
      idx_core_nat (N := N) (M := M) hp1 hq1 hpN hqN hs'
    refine ⟨a', b', ha', hb', ha'N, hb'N, hc, hab, -(d : ℤ), ?_, ?_⟩
    · have : k = -(p : ℤ) := by omega
      rw [this, hpa]; push_cast; ring
    · rw [show l = (q : ℤ) by omega, hqb]; push_cast; ring
  · -- k > 0 > l
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hk0.le
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hl0.le)
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hpN : p ≤ N0 := by
      rw [abs_of_pos hk0] at hkN; omega
    have hqN : q ≤ N0 := by
      rw [abs_of_neg hl0] at hlN; omega
    have hkp : (k : ℝ) = p := by exact_mod_cast hp
    have hlq : (l : ℝ) = -q := by
      have : l = -(q : ℤ) := by omega
      rw [this]; push_cast; ring
    have hs' : |(p : ℝ) * N - q * M| ≤ e := by
      rw [hkp, hlq] at hs
      convert hs using 2
      ring
    obtain ⟨a', b', d, ha', hb', hd, ha'N, hb'N, hc, hpa, hqb, hab⟩ :=
      idx_core_nat (N := N) (M := M) hp1 hq1 hpN hqN hs'
    refine ⟨a', b', ha', hb', ha'N, hb'N, hc, hab, (d : ℤ), ?_, ?_⟩
    · rw [show k = (p : ℤ) by omega, hpa]; push_cast; ring
    · have : l = -(q : ℤ) := by omega
      rw [this, hqb]; push_cast; ring
  · -- both positive
    exfalso
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h2 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    have h3 : N ≤ (k : ℝ) * N + l * M := by nlinarith
    have := (abs_le.1 hs).2
    linarith

/-- (iv): no coprime proportionality ⇒ no pair `(k,l)` of nonzero frequencies with `kN + lM ≈ 0`. -/
theorem qset_eq_empty {N M e Λ B : ℝ} {N0 : ℕ} (he : 0 < e) (heΛ : e < Λ)
    (hB : (N0 : ℝ) ≤ B) (_hΛ : 2 * B * e < Λ) (hN : Λ ≤ N) (hM : Λ ≤ M)
    (hno : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
      e < |(a : ℝ) * N - b * M|) :
    (freqs N0 ×ˢ freqs N0).filter (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ e) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro ⟨k, l⟩ hkl hle
  rw [Finset.mem_product, mem_freqs', mem_freqs'] at hkl
  obtain ⟨a', b', ha', hb', ha'N, hb'N, hc, hab, g, -, -⟩ :=
    idx_core_int (N := N) (M := M) he heΛ hN hM hkl.1.1 hkl.2.1 hkl.1.2 hkl.2.2 hle
  have h1 : (a' : ℝ) ≤ B := le_trans (by exact_mod_cast ha'N) hB
  have h2 : (b' : ℝ) ≤ B := le_trans (by exact_mod_cast hb'N) hB
  exact absurd hab (not_le.2 (hno a' b' ha' hb' h1 h2 hc))

/-- Uniqueness of the coprime representation. -/
private lemma idx_coprime_unique {a b a' b' : ℕ} (ha : 1 ≤ a) (hab : Nat.Coprime a b)
    (hab' : Nat.Coprime a' b') (h : a * b' = a' * b) : a = a' ∧ b = b' := by
  have h1 : a ∣ a' := by
    have : a ∣ a' * b := ⟨b', by rw [← h]⟩
    exact hab.dvd_of_dvd_mul_right this
  have h2 : a' ∣ a := by
    have : a' ∣ a * b' := ⟨b, by rw [h]⟩
    exact hab'.dvd_of_dvd_mul_right this
  have hae : a = a' := Nat.dvd_antisymm h1 h2
  subst hae
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left ha h).symm⟩

/-- (iii): the pairs with `kN + lM ≈ 0` are exactly the multiples `κ (a, -b)` of the matched
pair. -/
theorem qset_sum_eq {N M e Λ B : ℝ} {N0 : ℕ} (he : 0 < e) (heΛ : e < Λ)
    (hB : (N0 : ℝ) ≤ B) (hΛ : 2 * B * e < Λ) (hN : Λ ≤ N) (hM : Λ ≤ M)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_haB : (a : ℝ) ≤ B) (hbB : (b : ℝ) ≤ B)
    (hab : Nat.Coprime a b) (hm : |(a : ℝ) * N - b * M| ≤ e)
    (H : ∀ k l : ℤ, |k| ≤ N0 → |l| ≤ N0 →
      |(k : ℝ) * N + l * M| ≤ e ∨ Λ ≤ |(k : ℝ) * N + l * M|)
    (g : ℤ × ℤ → ℂ) :
    ∑ kl ∈ (freqs N0 ×ˢ freqs N0).filter (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ e),
        g kl =
      ∑ κ ∈ (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0),
        g (κ * a, -(κ * b)) := by
  have hN0 : 0 < N := by linarith
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  rw [← Finset.sum_image (f := g) (g := fun κ : ℤ => (κ * a, -(κ * b)))]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨k, l⟩
    rw [Finset.mem_filter, Finset.mem_product, mem_freqs', mem_freqs', Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hk, hkN⟩, hl, hlN⟩, hle⟩
      obtain ⟨a', b', ha', hb', ha'N, hb'N, hc, hab', g0, hkg, hlg⟩ :=
        idx_core_int (N := N) (M := M) he heΛ hN hM hk hl hkN hlN hle
      dsimp only at hkg hlg
      -- uniqueness of the representation
      have hb'B : (b' : ℝ) ≤ B := le_trans (by exact_mod_cast hb'N) hB
      have hz : ((a : ℤ) * b' - a' * b : ℤ) = 0 := by
        by_contra hz
        have hz1 : (1 : ℝ) ≤ |(((a : ℤ) * b' - a' * b : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |((a : ℤ) * b' - a' * b : ℤ)| := Int.one_le_abs hz
          exact_mod_cast this
        have hid : (((a : ℤ) * b' - a' * b : ℤ) : ℝ) * N =
            b' * ((a : ℝ) * N - b * M) - b * ((a' : ℝ) * N - b' * M) := by
          push_cast; ring
        have hbound : |(((a : ℤ) * b' - a' * b : ℤ) : ℝ) * N| ≤ 2 * B * e := by
          rw [hid]
          have t1 : |(b' : ℝ) * ((a : ℝ) * N - b * M)| ≤ B * e := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hb'B hm (abs_nonneg _) hB0
          have t2 : |(b : ℝ) * ((a' : ℝ) * N - b' * M)| ≤ B * e := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hbB hab' (abs_nonneg _) hB0
          calc _ ≤ |(b' : ℝ) * ((a : ℝ) * N - b * M)| +
                |(b : ℝ) * ((a' : ℝ) * N - b' * M)| := abs_sub _ _
            _ ≤ 2 * B * e := by linarith
        rw [abs_mul, abs_of_pos hN0] at hbound
        nlinarith
      have hz' : a * b' = a' * b := by
        have : ((a : ℤ) * b' : ℤ) = a' * b := by omega
        exact_mod_cast this
      obtain ⟨rfl, rfl⟩ := idx_coprime_unique ha hab hc hz'
      refine ⟨g0, ?_, by rw [← hkg, ← hlg]⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hg0 : g0 ≠ 0 := by
        rintro rfl
        simp only [zero_mul] at hkg
        exact hk hkg
      have h1 : |k| = |g0| * a := by
        rw [hkg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)]
      have h2 : |l| = |g0| * b := by
        rw [hlg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
      refine ⟨⟨?_, ?_⟩, hg0, by rw [← h1]; exact hkN, by rw [← h2]; exact hlN⟩
      · have : |g0| ≤ |g0| * a := le_mul_of_one_le_right (abs_nonneg _) haZ
        have := neg_abs_le g0
        nlinarith [abs_nonneg g0]
      · have : |g0| ≤ |g0| * a := le_mul_of_one_le_right (abs_nonneg _) haZ
        have := le_abs_self g0
        nlinarith [abs_nonneg g0]
    · rintro ⟨κ, hκ, hκkl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hκ
      obtain ⟨⟨hκ1, hκ2⟩, hκ0, hκa, hκb⟩ := hκ
      have hk : k = κ * a := (Prod.ext_iff.1 hκkl).1.symm
      have hl : l = -(κ * b) := (Prod.ext_iff.1 hκkl).2.symm
      have h1 : |k| = |κ| * a := by
        rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)]
      have h2 : |l| = |κ| * b := by
        rw [hl, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
      have hk0 : k ≠ 0 := by
        rw [hk]; exact mul_ne_zero hκ0 (by omega)
      have hl0 : l ≠ 0 := by
        rw [hl]; exact neg_ne_zero.2 (mul_ne_zero hκ0 (by omega))
      have hkN : |k| ≤ N0 := by rw [h1]; exact hκa
      have hlN : |l| ≤ N0 := by rw [h2]; exact hκb
      refine ⟨⟨⟨hk0, hkN⟩, hl0, hlN⟩, ?_⟩
      have hκN : |κ| ≤ N0 := by
        have : |κ| ≤ |κ| * a := le_mul_of_one_le_right (abs_nonneg _) haZ
        omega
      have hκR : |(κ : ℝ)| ≤ N0 := by exact_mod_cast hκN
      have hval : (k : ℝ) * N + l * M = κ * ((a : ℝ) * N - b * M) := by
        rw [hk, hl]; push_cast; ring
      have hlt : |(k : ℝ) * N + l * M| < Λ := by
        rw [hval, abs_mul]
        calc |(κ : ℝ)| * |(a : ℝ) * N - b * M| ≤ N0 * e :=
              mul_le_mul hκR hm (abs_nonneg _) (Nat.cast_nonneg _)
          _ ≤ B * e := mul_le_mul_of_nonneg_right hB he.le
          _ < Λ := by nlinarith
      rcases H k l hkN hlN with h | h
      · exact h
      · exact absurd hlt (not_lt.2 h)
  · intro x _ y _ hxy
    have := (Prod.ext_iff.1 hxy).1
    simp only at this
    exact mul_right_cancel₀ (by omega : (a : ℤ) ≠ 0) this

end Singmaster
