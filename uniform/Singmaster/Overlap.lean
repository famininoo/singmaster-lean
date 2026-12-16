import Singmaster.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Singmaster

/-- A finite Bernoulli-type estimate for the change of a binomial coefficient across rows. -/
private theorem shift_bound (b k r : ℕ) (hk : k ≤ b) :
    ((b : ℤ) - (r : ℤ) * k) * (b + r).choose k ≤ (b : ℤ) * b.choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    let n := b + r + 1
    have hn : k ≤ n := by dsimp [n]; omega
    have he0 : (b+r).choose k * n = n.choose k * (n-k) :=
      Nat.choose_mul_succ_eq (b+r) k
    have he : ((b+r).choose k : ℤ) * (n : ℤ) =
        (n.choose k : ℤ) * ((n : ℤ) - k) := by
      rw [← Int.ofNat_sub hn]
      exact_mod_cast he0
    have hc : ((b : ℤ) - (r+1 : ℕ) * k) * (n : ℤ) ≤
        ((b : ℤ) - r * k) * ((n : ℤ) - k) := by
      have hx : 0 ≤ (k : ℤ) * ((r : ℤ) + 1 + (r : ℤ) * k) := by
        exact mul_nonneg (by positivity) (by positivity)
      simp only [n, Nat.cast_add, Nat.cast_one] at *
      nlinarith only [hx]
    have hcn : 0 ≤ (n.choose k : ℤ) := by positivity
    have hnp : 0 < (n : ℤ) := by dsimp [n]; positivity
    change ((b : ℤ) - (r+1 : ℕ) * k) * (n.choose k : ℤ) ≤ _
    apply le_of_mul_le_mul_right ?_ hnp
    calc
      _ = (((b : ℤ) - (r+1 : ℕ) * k) * n) * n.choose k := by ring
      _ ≤ (((b : ℤ) - r * k) * ((n : ℤ) - k)) * n.choose k :=
        mul_le_mul_of_nonneg_right hc hcn
      _ = (((b : ℤ) - r * k) * (b+r).choose k) * n := by
        rw [mul_assoc, mul_comm ((n : ℤ) - k), ← he, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hnp.le

/-- Distinct columns of a large repeated coefficient have separated rows. -/
theorem separated_rows {a b k l t : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b) : b + l < a := by
  obtain ⟨hk, _, hat⟩ := hu
  obtain ⟨_, hb, hbt⟩ := hv
  change 1 ≤ k at hk
  change a.choose k = t at hat
  change 2 * l ≤ b at hb
  change b.choose l = t at hbt
  have hkb : k ≤ b := by omega
  have hprod : l * k ≤ l * l := Nat.mul_le_mul_left _ hkl.le
  have hlpos : 2 ≤ l := by omega
  have h'b : 2 * l * k ≤ b := by nlinarith only [hbig, hprod]
  have hlin : 4 * l ≤ b := by
    have h0 : l ≤ l*l := by nlinarith only [Nat.mul_le_mul_left l (show 1 ≤ l by omega)]
    nlinarith only [h0,hbig]
  have hfar : 2 * (k+1) < b-k := by omega
  have hshift : (b+l).choose k ≤ 2 * b.choose k := by
    have haux := shift_bound b k l hkb
    have hpos : 0 < (b : ℤ) := by exact_mod_cast (show 0 < b by omega)
    have h'bz : (2 : ℤ) * l * k ≤ b := by exact_mod_cast h'b
    have hmain : (b : ℤ) * (b+l).choose k ≤ (b : ℤ) * (2 * b.choose k) := by
      have hcoeff : (b : ℤ) ≤ 2 * ((b : ℤ) - l * k) := by linarith
      calc
        _ ≤ (2 * ((b : ℤ) - l * k)) * (b+l).choose k :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 2 * (((b : ℤ) - l * k) * (b+l).choose k) := by ring
        _ ≤ 2 * ((b : ℤ) * b.choose k) := mul_le_mul_of_nonneg_left haux (by decide)
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_left hmain hpos
  have hstep : 2 * b.choose k < b.choose (k+1) := by
    have hp : 0 < b.choose k := Nat.choose_pos hkb
    apply Nat.lt_of_mul_lt_mul_right (a := k+1)
    calc
      _ = b.choose k * (2 * (k+1)) := by ring
      _ < b.choose k * (b-k) := Nat.mul_lt_mul_of_pos_left hfar hp
      _ = _ := (Nat.choose_succ_right_eq b k).symm
  have hmono : b.choose (k+1) ≤ b.choose l := by
    have hgen : ∀ j : ℕ, k+1 ≤ j → j ≤ b/2 → b.choose (k+1) ≤ b.choose j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j _ ih =>
        intro hj
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hgen l (by omega) (by omega)
  by_contra! h
  have hle := Nat.choose_le_choose k h
  omega

/-- The intervals of the two lists of falling-factorial terms are disjoint. -/
theorem factor_intervals_disjoint {a b k l t : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b) :
    Disjoint (Set.Icc (a + 1 - k) a) (Set.Icc (b + 1 - l) b) := by
  have hsep := separated_rows hu hv hkl hbig
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hxa, _⟩ := hx
  obtain ⟨_, hyb⟩ := hy
  omega

end Singmaster
