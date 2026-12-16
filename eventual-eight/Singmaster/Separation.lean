import Singmaster.Matching
import Singmaster.Mass
import Singmaster.Power

/-!
# Separation in every fixed rational direction

This is the finite arithmetic version of the first lemma in §A.2.
The cutoff depends only on the coefficients and on the requested margin.
-/

set_option autoImplicit false
namespace Singmaster

theorem large_residue_match {a b k l c d C q i j : ℕ}
    (hkl : k < l) (ha : c*a ≤ d*b + C*l) (hb : d*b ≤ c*a + C*l)
    (hi : i < k) (hj : j < l) (hq : (C+c+d)*l < q)
    (hqi : q ∣ a-i) (hqj : q ∣ b-j) : c*(a-i) = d*(b-j) := by
  have h₁ := Nat.mul_le_mul_left c (show i ≤ l by omega)
  have h₂ := Nat.mul_le_mul_left d hj.le
  have h₃ : q ∣ c*(a-i) := dvd_mul_of_dvd_right hqi _
  have h₄ : q ∣ d*(b-j) := dvd_mul_of_dvd_right hqj _
  rw [Nat.add_mul, Nat.add_mul] at hq
  rcases lt_trichotomy (c*(a-i)) (d*(b-j)) with h | h | h
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₄ h₃)
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    omega
  · exact h
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₃ h₄)
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    omega

theorem near_direction_bound {a b k l t c d C : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4*l^2 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (ha : c*a ≤ d*b + C*l) (hb : d*b ≤ c*a + C*l) :
    t ≤ b^(l/2+1) * ((C+c+d)*l).factorial := by
  classical
  let S := (Finset.range l).filter (fun j => ∃ i < k, c*(a-i) = d*(b-j))
  have hS : S.card ≤ l/2+1 := by
    apply matched_card_le hu hv hkl hbig hc hd
    intro j hj
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  obtain ⟨hk,hak,hat⟩ := hu
  obtain ⟨hl,hbl,hbt⟩ := hv
  change 1 ≤ k at hk
  change 2*k ≤ a at hak
  change a.choose k = t at hat
  change 1 ≤ l at hl
  change 2*l ≤ b at hbl
  change b.choose l = t at hbt
  refine le_trans (exact_mass_bound (S := S) hl (by omega) hbt ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hS))
  intro p hp
  rcases le_or_gt (p^t.factorization p) ((C+c+d)*l) with h | h
  · exact Or.inr h
  obtain ⟨hi,hqi⟩ := exact_prime_power_residue hk (by omega) hat hp
  obtain ⟨hj,hqj⟩ := exact_prime_power_residue hl (by omega) hbt hp
  exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
    _,hi,large_residue_match hkl ha hb hi hj h hqi hqj⟩)

theorem rational_separation {m t a b k l c d C : ℕ}
    (h : Conflict m t (a,k) (b,l)) (hc : 0 < c) (hd : 0 < d)
    (hm : 3*(2+2*(C+c+d)) < m) :
    d*b + C*l < c*a ∨ c*a + C*l < d*b := by
  have hbig := conflict_row_large h (by omega)
  obtain ⟨hu,hv,hk,hkl,hp⟩ := h
  change m+2 ≤ k at hk
  change k < l at hkl
  change l^(m*l) ≤ t at hp
  have hbl : 2*l ≤ b := hv.2.1
  by_contra! hn
  have hbound := near_direction_bound hu hv hkl hbig hc hd hn.1 hn.2
  exact power_loss_impossible hbl hv.2.2 hp (by omega) (by omega) hm hbound

/-- Integer, signed version of the direction estimate, including the axes. -/
theorem direction_separation {m t a b k l C : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hm : 3*(2+2*(C+c.natAbs+d.natAbs)) < m) :
    C*l < (c*(a:ℤ)+d*(b:ℤ)).natAbs := by
  by_contra! hsmall
  have h₁ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (d*(b:ℤ))
  have h₂ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (c*(a:ℤ))
  rw [add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_mul d,Int.natAbs_natCast] at h₁
  rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_mul c,Int.natAbs_natCast] at h₂
  have hbig := conflict_row_large h (by omega)
  have hkl : k < l := h.2.2.2.1
  have hk : m+2 ≤ k := h.2.2.1
  have hsep := separated_rows h.1 h.2.1 hkl hbig
  have hC : C*l < b := by
    have hlt := Nat.mul_lt_mul_of_pos_right (show C < l by omega) (show 0 < l by omega)
    rw [Nat.pow_two] at hbig
    omega
  by_cases hc' : c = 0
  · have hd := Int.natAbs_pos.mpr (hc.resolve_left (not_not.mpr hc'))
    have hle := Nat.mul_le_mul_right b hd
    rw [Nat.one_mul] at hle
    simp only [hc',Int.natAbs_zero,zero_mul] at h₂ hsmall
    omega
  by_cases hd' : d = 0
  · have hle := Nat.mul_le_mul_right a (Int.natAbs_pos.mpr hc')
    rw [Nat.one_mul] at hle
    simp only [hd',Int.natAbs_zero,zero_mul] at h₁ hsmall
    omega
  have hsep' := rational_separation h (Int.natAbs_pos.mpr hc') (Int.natAbs_pos.mpr hd') hm
  omega

/-- The same bound on all grid translates. The margin for each coordinate
is explicit, so that it applies simultaneously to each bounded family. -/
theorem shifted_direction_nonzero {m t a b k l D u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((c.natAbs+d.natAbs)*(2*D)+c.natAbs+d.natAbs)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  intro he
  have hsep := direction_separation h hc hm
  have heq : c*(a:ℤ)+d*(b:ℤ) = c*((i:ℤ)-u)+d*((j:ℤ)-v) := by
    rw [mul_add, mul_add] at he
    rw [mul_sub, mul_sub]
    omega
  apply hsep.not_ge
  rw [heq]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc c.natAbs, Nat.mul_assoc d.natAbs, Nat.mul_assoc 2]
  have h₁ := Int.natAbs_sub_le (i:ℤ) u
  have h₂ := Int.natAbs_sub_le (j:ℤ) v
  simp only [Int.natAbs_natCast] at h₁ h₂
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

/-- A single threshold works for all bounded normals and all base points. -/
theorem bounded_direction_nonzero {m t a b k l D A u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hc' : c.natAbs ≤ A) (hd' : d.natAbs ≤ A)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((A+A)*(2*D)+A+A)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  have hprod := Nat.mul_le_mul_right (2*D) (Nat.add_le_add hc' hd')
  exact shifted_direction_nonzero h hc hu hv hi hj (by omega)

end Singmaster
