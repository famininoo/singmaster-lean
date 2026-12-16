import Singmaster.Carry
import Mathlib.Data.Nat.Factorial.BigOperators

open scoped BigOperators

set_option autoImplicit false
namespace Singmaster

/-- A set of selected residues contributes at most one row factor per residue;
all remaining exact prime powers are bounded by the factorial cutoff. -/
theorem exact_mass_bound {b l t B : ℕ} {S : Finset ℕ} (hl : 0 < l) (hlb : l ≤ b)
    (ht : b.choose l = t)
    (h : ∀ p ∈ t.primeFactors, b % p ^ t.factorization p ∈ S ∨ p ^ t.factorization p ≤ B) :
    t ≤ b ^ S.card * B.factorial := by
  classical
  let Q (p : ℕ) := p ^ t.factorization p
  let R (p : ℕ) := b % Q p
  let U := t.primeFactors.filter (fun p => R p ∈ S)
  let V := t.primeFactors.filter (fun p => R p ∉ S)
  have ht0 : t ≠ 0 := ht ▸ Nat.choose_ne_zero hlb
  have hu : ∀ p ∈ U, R p ∈ S := fun _ hp => (Finset.mem_filter.mp hp).2
  have hv : ∀ p ∈ V, p ∈ t.primeFactors ∧ Q p ≤ B := by
    intro p hp
    obtain ⟨hp', hR⟩ := Finset.mem_filter.mp hp
    exact ⟨hp', (h p hp').resolve_left hR⟩
  have hU : (∏ p ∈ U, Q p) ≤ b ^ S.card := by
    rw [← Finset.prod_fiberwise_of_maps_to hu Q, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro j hj
    let W := U.filter (fun p => R p = j)
    change (∏ p ∈ W, Q p) ≤ b
    by_cases hW : W.Nonempty
    · obtain ⟨p,hp⟩ := hW
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hjl : j < l := by
        rw [← (Finset.mem_filter.mp hp).2]
        exact (exact_prime_power_residue hl hlb ht hp').1
      have hd : (∏ p ∈ W, Q p) ∣ b - j :=
        grouped_exact_prime_powers_dvd hl hlb ht
          (fun _ hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
          (fun _ hx => (Finset.mem_filter.mp hx).2)
      exact (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW, Finset.prod_empty]
      omega
  have hV : (∏ p ∈ V, Q p) ≤ B.factorial := by
    let f (p : ℕ) := Q p - 1
    have hpos : ∀ p ∈ V, 0 < Q p := fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hv p hp).1).pos _
    have hQ : ∀ p ∈ V, f p + 1 = Q p := fun p hp => by
      have := hpos p hp
      dsimp [f]
      omega
    have hsub : V.image f ⊆ Finset.range B := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
      apply Finset.mem_range.mpr
      have := hQ p hp
      have := (hv p hp).2
      omega
    have hinj : Set.InjOn f ↑V := by
      intro p hp q hq he
      have hp' := Nat.prime_of_mem_primeFactors (hv p hp).1
      have hq' := Nat.prime_of_mem_primeFactors (hv q hq).1
      have hpe : 0 < t.factorization p := by
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hv p hp).1)
      have heq : Q p = Q q := by rw [← hQ p hp, ← hQ q hq, he]
      have hd : p ∣ Q p := by simpa [Q] using (pow_dvd_pow p (show 1 ≤ t.factorization p by omega))
      rw [heq] at hd
      exact (Nat.prime_dvd_prime_iff_eq hp' hq').mp (hp'.dvd_of_dvd_pow hd)
    rw [Nat.factorial_eq_prod_range_add_one]
    calc
      (∏ p ∈ V, Q p) = ∏ p ∈ V, (f p + 1) := Finset.prod_congr rfl hQ |>.symm
      _ = ∏ j ∈ V.image f, (j + 1) := (Finset.prod_image hinj).symm
      _ ≤ ∏ j ∈ Finset.range B, (j + 1) :=
        Nat.le_of_dvd (by positivity) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hsplit : (∏ p ∈ U, Q p) * (∏ p ∈ V, Q p) = t := by
    dsimp [U,V]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization ht0).symm
  exact hsplit ▸ Nat.mul_le_mul hU hV

end Singmaster
