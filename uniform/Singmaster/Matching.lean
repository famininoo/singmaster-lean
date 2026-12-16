import Singmaster.Overlap
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Singmaster

/-- A step on the lower-weight side cannot be matched by two distinct
indices at distance at most one on the higher-weight side. -/
private theorem index_eq_of_half_eq {c d i i' j j' : ℕ}
    (hd : 0 < d) (hcd : d < c)
    (he : (c : ℤ) * ((i' : ℤ) - i) = (d : ℤ) * ((j' : ℤ) - j))
    (hj : j / 2 = j' / 2) : j = j' := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hcdZ : (d : ℤ) < c := by exact_mod_cast hcd
  have hcZ : (0 : ℤ) ≤ c := by linarith
  have hlow : (-1 : ℤ) ≤ (j' : ℤ) - j := by omega
  have hhigh : (j' : ℤ) - j ≤ 1 := by omega
  have h1 := mul_le_mul_of_nonneg_left hlow hdZ.le
  have h2 := mul_le_mul_of_nonneg_left hhigh hdZ.le
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · have hsz : (1 : ℤ) ≤ (i' : ℤ) - i := by omega
      have hh := mul_le_mul_of_nonneg_left hsz hcZ
      linarith
    · exact heq
    · have hsz : (i' : ℤ) - i ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hsz hcZ
      linarith
  subst i'
  have hzero : (d : ℤ) * ((j' : ℤ) - j) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hd0 | hdiff
  · omega
  · omega

/-- The longer list has at most half its indices plus one in a fixed
positive rational proportional matching. -/
theorem matched_card_le {a b k l t c d : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (S : Finset ℕ)
    (hs : ∀ j ∈ S, j < l ∧ ∃ i < k, c * (a-i) = d * (b-j)) :
    S.card ≤ l / 2 + 1 := by
  classical
  have ha : 2 * k ≤ a := hu.2.1
  have hb : 2 * l ≤ b := hv.2.1
  let f (j : ℕ) : ℕ := if h : j ∈ S then Classical.choose (hs j h).2 else 0
  have hf {j : ℕ} (hj : j ∈ S) : f j < k ∧ c * (a-f j) = d * (b-j) := by
    simpa only [f, dite_eq_left hj] using Classical.choose_spec (hs j hj).2
  have hz {j : ℕ} (hj : j ∈ S) :
      (c : ℤ) * ((a : ℤ) - f j) = (d : ℤ) * ((b : ℤ) - j) := by
    have hfa : f j ≤ a := by have := (hf hj).1; omega
    have hjb : j ≤ b := by have := (hs j hj).1; omega
    rw [← Int.ofNat_sub hfa, ← Int.ofNat_sub hjb]
    exact_mod_cast (hf hj).2
  have hdiff {j j' : ℕ} (hj : j ∈ S) (hj' : j' ∈ S) :
      (c : ℤ) * ((f j' : ℤ) - f j) = (d : ℤ) * ((j' : ℤ) - j) := by
    linarith only [hz hj, hz hj']
  rcases lt_trichotomy c d with hlt | heq | hgt
  · have hcard : S.card ≤ (Finset.range (l/2+1)).card := by
      apply Finset.card_le_card_of_injOn (fun j => f j / 2)
      · intro j hj
        change j ∈ S at hj
        have := (hf hj).1
        change f j / 2 ∈ Finset.range (l/2+1)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj j' hj' hh
        change j ∈ S at hj
        change j' ∈ S at hj'
        change f j / 2 = f j' / 2 at hh
        have he : (d : ℤ) * ((j' : ℤ) - j) = (c : ℤ) * ((f j' : ℤ) - f j) :=
          (hdiff hj hj').symm
        have hfi : f j = f j' := index_eq_of_half_eq hc hlt he hh
        have hh0 : c * (a-f j) = d * (b-j) := (hf hj).2
        have hh1 : c * (a-f j') = d * (b-j') := (hf hj').2
        rw [← hfi, hh0] at hh1
        have := Nat.mul_left_cancel hd hh1
        have := (hs j hj).1
        have := (hs j' hj').1
        omega
    simpa using hcard
  · subst d
    have hsep := separated_rows hu hv hkl hbig
    have hempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := (hf hj).1
      have he := Nat.mul_left_cancel hc (hf hj).2
      omega
    simp [hempty]
  · have hcard : S.card ≤ (Finset.range (l/2+1)).card := by
      apply Finset.card_le_card_of_injOn (fun j => j / 2)
      · intro j hj
        change j ∈ S at hj
        have := (hs j hj).1
        change j / 2 ∈ Finset.range (l/2+1)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj j' hj' hh
        exact index_eq_of_half_eq hd hgt (hdiff hj hj') hh
    simpa using hcard

end Singmaster
