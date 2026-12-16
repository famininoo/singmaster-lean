import Singmaster.Core
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Singmaster

/-- Integer values of a linear form on the zero-based rectangle. -/
def normalValues (m n : ℕ) (b d : ℤ) : Finset ℤ :=
  ((Finset.range m) ×ˢ (Finset.range n)).image
    (fun z => b * (z.1 : ℤ) + d * (z.2 : ℤ))

theorem le_normalValues_card_left {m n : ℕ} {b d : ℤ}
    (hn : 0 < n) (hb : b ≠ 0) : m ≤ (normalValues m n b d).card := by
  have h : (Finset.range m).card ≤ (normalValues m n b d).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => b * (x : ℤ))
    · intro x hx
      change x ∈ Finset.range m at hx
      change b * (x : ℤ) ∈ normalValues m n b d
      exact Finset.mem_image.mpr ⟨(x,0), Finset.mem_product.mpr
        ⟨hx, Finset.mem_range.mpr hn⟩, by simp⟩
    · intro x _ y _ hxy
      change b * (x : ℤ) = b * (y : ℤ) at hxy
      have := mul_left_cancel₀ hb hxy
      omega
  simpa using h

theorem le_normalValues_card_right {m n : ℕ} {b d : ℤ}
    (hm : 0 < m) (hd : d ≠ 0) : n ≤ (normalValues m n b d).card := by
  have h : (Finset.range n).card ≤ (normalValues m n b d).card := by
    apply Finset.card_le_card_of_injOn (fun y : ℕ => d * (y : ℤ))
    · intro y hy
      change y ∈ Finset.range n at hy
      change d * (y : ℤ) ∈ normalValues m n b d
      exact Finset.mem_image.mpr ⟨(0,y), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hm, hy⟩, by simp⟩
    · intro x _ y _ hxy
      change d * (x : ℤ) = d * (y : ℤ) at hxy
      have := mul_left_cancel₀ hd hxy
      omega
  simpa using h

/-- Two points with the same image differ by a step in the primitive kernel. -/
private theorem normal_collision_dvd {b d : ℤ} {x y x' y' : ℕ}
    (hcop : Nat.Coprime b.natAbs d.natAbs)
    (h : b * (x : ℤ) + d * (y : ℤ) = b * (x' : ℤ) + d * (y' : ℤ)) :
    d ∣ (x : ℤ) - x' := by
  have ha : d ∣ b * ((x : ℤ) - x') := ⟨(y' : ℤ) - y, by linarith [h]⟩
  exact Int.dvd_of_dvd_mul_right_of_gcd_one ha hcop.symm

private theorem normal_rect_lower {m n m' n' : ℕ} {b d : ℤ}
    (hm : m' ≤ m) (hn : n' ≤ n) (hb : b ≠ 0) (hd : d ≠ 0)
    (hcop : Nat.Coprime b.natAbs d.natAbs)
    (hsmall : m' ≤ d.natAbs ∨ n' ≤ b.natAbs) :
    m' * n' ≤ (normalValues m n b d).card := by
  have h : ((Finset.range m') ×ˢ (Finset.range n')).card ≤
      (normalValues m n b d).card := by
    apply Finset.card_le_card_of_injOn (fun z => b * (z.1 : ℤ) + d * (z.2 : ℤ))
    · intro z hz
      change z ∈ Finset.range m' ×ˢ Finset.range n' at hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
      change _ ∈ normalValues m n b d
      refine Finset.mem_image.mpr ⟨z, Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩
      · exact Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le hm)
      · exact Finset.mem_range.mpr ((Finset.mem_range.mp hy).trans_le hn)
    · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' hh
      change (x,y) ∈ Finset.range m' ×ˢ Finset.range n' at hxy
      change (x',y') ∈ Finset.range m' ×ˢ Finset.range n' at hxy'
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hxy'
      change b * (x : ℤ) + d * (y : ℤ) = b * (x' : ℤ) + d * (y' : ℤ) at hh
      rcases hsmall with hm' | hn'
      · have hxd := normal_collision_dvd hcop hh
        have hx := Finset.mem_range.mp hx
        have hx' := Finset.mem_range.mp hx'
        have he : (x : ℤ) - x' = 0 := by
          apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hxd
          omega
        have hxe : x = x' := by omega
        subst x'
        have hye : d * (y : ℤ) = d * (y' : ℤ) := by linarith only [hh]
        have := mul_left_cancel₀ hd hye
        exact Prod.ext rfl (by omega)
      · have hh' : d * (y : ℤ) + b * (x : ℤ) = d * (y' : ℤ) + b * (x' : ℤ) := by
          linarith only [hh]
        have hyd := normal_collision_dvd hcop.symm hh'
        have hy := Finset.mem_range.mp hy
        have hy' := Finset.mem_range.mp hy'
        have he : (y : ℤ) - y' = 0 := by
          apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hyd
          omega
        have hye : y = y' := by omega
        subst y'
        have hxe : b * (x : ℤ) = b * (x' : ℤ) := by linarith only [hh]
        have := mul_left_cancel₀ hb hxe
        exact Prod.ext (by omega) rfl
  simpa using h

/-- Few levels of a primitive non-axis direction bound its coefficients. -/
theorem normal_coeff_bounds {m n C e : ℕ} {b d : ℤ}
    (hm : 2*C ≤ m) (hmn : m ≤ n) (hC : 0 < C) (he : 0 < e)
    (hb : b ≠ 0) (hd : d ≠ 0) (hcop : Nat.Coprime b.natAbs d.natAbs)
    (hcount : e * (normalValues m n b d).card ≤ C*m) :
    n ≤ C*m ∧ e ≤ C ∧ b.natAbs ≤ C ∧ d.natAbs ≤ C := by
  have hmpos : 0 < m := by omega
  have hcard : (normalValues m n b d).card ≤ C*m := by
    have h1 := Nat.mul_le_mul_right (normalValues m n b d).card (show 1 ≤ e by omega)
    rw [Nat.one_mul] at h1
    exact h1.trans hcount
  have hncard := le_normalValues_card_right (n := n) (b := b) hmpos hd
  have he_le : e ≤ C := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hmpos
    exact (Nat.mul_le_mul_left e (hmn.trans hncard)).trans hcount
  have hb_min : min n b.natAbs ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ hmpos
    rw [Nat.mul_comm m C]
    exact (normal_rect_lower (le_refl m) (min_le_left ..) hb hd hcop
      (Or.inr (min_le_right ..))).trans hcard
  have hd_min : min m d.natAbs ≤ C := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hmpos
    exact ((Nat.mul_le_mul_left _ hmn).trans
      (normal_rect_lower (min_le_left ..) (le_refl n) hb hd hcop
        (Or.inl (min_le_right ..)))).trans hcard
  exact ⟨hncard.trans hcard, he_le, by omega, by omega⟩

/-- No collision modulo a sufficiently large modulus can identify distinct
integer values under the displayed coordinate and coefficient bounds. -/
theorem normal_mod_eq_iff {n p x y x' y' : ℕ} {b d : ℤ}
    (hp : 10*n^2 < p) (hb : b.natAbs ≤ n) (hd : d.natAbs ≤ n)
    (hx : x ≤ n) (hy : y ≤ n) (hx' : x' ≤ n) (hy' : y' ≤ n) :
    (b * (x : ℤ) + d * (y : ℤ)) % (p : ℤ) =
      (b * (x' : ℤ) + d * (y' : ℤ)) % (p : ℤ) ↔
    b * (x : ℤ) + d * (y : ℤ) = b * (x' : ℤ) + d * (y' : ℤ) := by
  refine ⟨fun h => ?_, fun h => congrArg (fun z : ℤ => z % ↑p) h⟩
  apply Int.eq_of_sub_eq_zero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
  · exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  · have hh :
        b * (x : ℤ) + d * (y : ℤ) - (b * (x' : ℤ) + d * (y' : ℤ)) =
        b * ((x : ℤ)-x') + d * ((y : ℤ)-y') := by simp only [mul_sub]; omega
    rw [hh]
    have hxabs : ((x : ℤ)-x').natAbs ≤ n := by omega
    have hyabs : ((y : ℤ)-y').natAbs ≤ n := by omega
    have h1 := Int.natAbs_add_le (b * ((x : ℤ)-x')) (d * ((y : ℤ)-y'))
    rw [Int.natAbs_mul, Int.natAbs_mul] at h1
    have h2 := Nat.mul_le_mul hb hxabs
    have h3 := Nat.mul_le_mul hd hyabs
    simpa using (show (b * ((x : ℤ)-x') + d * ((y : ℤ)-y')).natAbs < p by
      nlinarith only [h1,h2,h3,hp])

end Singmaster
