import Singmaster.Reduction
import Mathlib.Tactic.Ring

/-!
# A finite loss estimate

No logarithms or asymptotic notation are needed. If the exact prime powers
of the coefficient can be accounted for by at most half the column plus
one factors in its descending factorial and the factorial of a fixed
multiple of that column, then the power-scale conflict is impossible.
-/

set_option autoImplicit false

namespace Singmaster

theorem row_power_lower {b l t m : ℕ} (hl : 0 < l)
    (hbt : b.choose l = t) (hp : l ^ (m*l) ≤ t) : l^m ≤ b := by
  apply (Nat.pow_le_pow_iff_left hl.ne').mp
  rw [← Nat.pow_mul]
  exact hp.trans (hbt.symm.trans_le (Nat.choose_le_pow _ _))

theorem row_power_upper {b l t : ℕ} (hb : 2*l ≤ b)
    (hbt : b.choose l = t) : b^l ≤ (2*l)^l*t := by
  calc
    _ ≤ (2*(b+1-l))^l := Nat.pow_le_pow_left (by omega) _
    _ = 2^l * (b+1-l)^l := Nat.mul_pow _ _ _
    _ ≤ 2^l * b.descFactorial l :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2^l * (l.factorial * t) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, hbt]
    _ ≤ 2^l * (l^l * t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

theorem conflict_row_large {m t a b k l : ℕ}
    (h : Conflict m t (a,k) (b,l)) (hm : 4 ≤ m) : 4*l^2 ≤ b := by
  obtain ⟨_,⟨_,_,ht⟩,hk,hkl,hp⟩ := h
  change m+2 ≤ k at hk
  change k < l at hkl
  change b.choose l = t at ht
  change l^(m*l) ≤ t at hp
  have hl : 2 ≤ l := by omega
  have h4 : 4 ≤ l^2 := Nat.pow_le_pow_left hl 2
  calc
    _ ≤ l^2*l^2 := Nat.mul_le_mul_right _ h4
    _ = l^4 := (Nat.pow_add l 2 2).symm
    _ ≤ l^m := Nat.pow_le_pow_right (by omega) hm
    _ ≤ b := row_power_lower (by omega) ht hp

theorem power_loss_impossible {b l t m e : ℕ}
    (hb : 2*l ≤ b) (hbt : b.choose l = t) (hp : l ^ (m*l) ≤ t)
    (hl : 6 ≤ l) (he : e ≤ l) (hm : 3*(2+2*e) < m)
    (hloss : t ≤ b^(l/2+1)*(e*l).factorial) : False := by
  let s := l/2+1
  let r := l-s
  have hr : 0 < r := by dsimp [r,s]; omega
  have h3 : l ≤ 3*r := by dsimp [r,s]; omega
  have hr' : s + r = l := by dsimp [r,s]; omega
  have hp' : b^r ≤ (2*l)^l * (e*l).factorial := by
    apply Nat.le_of_mul_le_mul_left (c := b^s) _ (Nat.pow_pos (by omega : 0 < b))
    calc
      _ = b^l := by rw [←Nat.pow_add,hr']
      _ ≤ (2*l)^l * t := row_power_upper hb hbt
      _ ≤ (2*l)^l * (b^s * (e*l).factorial) := Nat.mul_le_mul_left _ hloss
      _ = _ := by ring
  have h2l : 2*l ≤ l^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hel : e*l ≤ l^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ he
  have hle : l^(m*r) ≤ l^((2+2*e)*l) := by
    calc
      _ = (l^m)^r := Nat.pow_mul _ _ _
      _ ≤ b^r := Nat.pow_le_pow_left (row_power_lower (by omega) hbt hp) _
      _ ≤ (2*l)^l * (e*l).factorial := hp'
      _ ≤ (l^2)^l * (l^2)^(e*l) := Nat.mul_le_mul
        (Nat.pow_le_pow_left h2l _)
        ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hel _))
      _ = _ := by
        rw [←Nat.pow_add,←Nat.pow_mul]
        congr 1
        ring
  have hlt : (2+2*e)*l < m*r := by
    calc
      _ ≤ (2+2*e)*(3*r) := Nat.mul_le_mul_left _ h3
      _ = 3*(2+2*e)*r := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hm hr
  exact (Nat.pow_lt_pow_right (show 1 < l by omega) hlt).not_ge hle

end Singmaster
