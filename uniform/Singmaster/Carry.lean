import Singmaster.Core
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false
open scoped BigOperators

namespace Singmaster

/-- If a prime power divides a positive-column binomial coefficient,
the least residue of the row modulo this power is less than the column. -/
theorem mod_prime_pow_lt_column {a k p e : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hp : Nat.Prime p) (hd : p ^ e ∣ a.choose k) : a % p ^ e < k := by
  by_cases he : e = 0
  · rw [he, pow_zero, Nat.mod_one]
    exact hk
  let : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p a + 1
  let s := (Finset.Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (a - k) % p ^ i)
  have hecard : e ≤ s.card := by
    have hv := (padicValNat_dvd_iff_le (Nat.choose_ne_zero hka)).mp hd
    rwa [padicValNat_choose hka (show Nat.log p a < b by omega)] at hv
  have hi : ∃ i ∈ s, e ≤ i := by
    by_contra! hn
    have hsub : s ⊆ Finset.Ico 1 e := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1, hn i hi⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    omega
  obtain ⟨i, his, hei⟩ := hi
  have hcarry := (Finset.mem_filter.mp his).2
  have hq : 0 < p ^ i := pow_pos hp.pos _
  have ha : a % p ^ i < k := by
    have hsum : k + (a - k) = a := by omega
    have hlt := Nat.mod_lt (a - k) hq
    have hadd := Nat.add_mod_add_of_le_add_mod hcarry
    rw [hsum] at hadd
    have hkm := Nat.mod_le k (p ^ i)
    omega
  have hdvd : p ^ e ∣ p ^ i := pow_dvd_pow p hei
  calc
    a % p ^ e = (a % p ^ i) % p ^ e := (Nat.mod_mod_of_dvd a hdvd).symm
    _ ≤ a % p ^ i := Nat.mod_le _ _
    _ < k := ha

/-- The selected binomial residue gives an actual divisible factor in the
falling factorial. -/
theorem exists_prime_pow_dvd_row_sub {a k p e t : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hp : Nat.Prime p) (ht : a.choose k = t) (hd : p ^ e ∣ t) :
    ∃ j < k, p ^ e ∣ a - j := by
  subst t
  refine ⟨a % p ^ e, mod_prime_pow_lt_column hk hka hp hd, ?_⟩
  exact Nat.dvd_sub_mod _

/-- Exact prime powers of a binomial coefficient choose one residue per row. -/
theorem exact_prime_power_residue {a k t p : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (ht : a.choose k = t) (hp : p ∈ t.primeFactors) :
    a % p ^ t.factorization p < k ∧ p ^ t.factorization p ∣ a - a % p ^ t.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ht0 : t ≠ 0 := ht ▸ Nat.choose_ne_zero hka
  have hd := (hpr.pow_dvd_iff_le_factorization ht0).2 le_rfl
  exact ⟨mod_prime_pow_lt_column hk hka hpr (ht ▸ hd), Nat.dvd_sub_mod _⟩

/-- A subset of exact prime powers whose selected residues coincide divides
the corresponding single factor. This is the integral marginal bound. -/
theorem grouped_exact_prime_powers_dvd {a k t j : ℕ} {s : Finset ℕ}
    (hk : 0 < k) (hka : k ≤ a) (ht : a.choose k = t)
    (hs : s ⊆ t.primeFactors) (hj : ∀ p ∈ s, a % p ^ t.factorization p = j) :
    (∏ p ∈ s, p ^ t.factorization p) ∣ a - j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h₁ := (exact_prime_power_residue hk hka ht (hs (Finset.mem_insert_self p s))).2
    rw [hj p (Finset.mem_insert_self p s)] at h₁
    have h₂ := ih (fun _ h => hs (Finset.mem_insert_of_mem h))
      (fun q h => hj q (Finset.mem_insert_of_mem h))
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h₁ h₂
    have hcop : ∀ q ∈ s, (p ^ t.factorization p).Coprime (q ^ t.factorization q) := by
      intro q hq
      exact Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_self p s)))
        (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hq)))
        (fun he => hp (he ▸ hq))
    clear h₁ h₂ hs hj hp ih
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.prod_insert hq]
      exact (hcop q (Finset.mem_insert_self q s)).mul_right
        (ih (fun r hr => hcop r (Finset.mem_insert_of_mem hr)))

end Singmaster
