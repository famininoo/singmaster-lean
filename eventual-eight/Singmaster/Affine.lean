import Singmaster.Period
import Singmaster.Normals
import Singmaster.GridIdeal
import Singmaster.Bidegree
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false
open MvPolynomial
open scoped Classical
namespace Singmaster

variable {K : Type*} [Field K]

/-- A line is indexed by its two coefficients and its level. -/
noncomputable def line₂ (b d t : K) : MvPolynomial (Fin 2) K :=
  C b * X 0 + C d * X 1 - C t

theorem line₂_degree_left (b d t : K) :
    (line₂ b d t).degreeOf 0 = if b = 0 then 0 else 1 := by
  have h₀ : (C d * X (1 : Fin 2) - C t).degreeOf 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_sub_le ..).trans
    rw [degreeOf_mul_X_of_ne _ (by decide),degreeOf_C,degreeOf_C]
    exact le_rfl
  rw [line₂, add_sub_assoc]
  by_cases h : b = 0
  · simpa [h] using h₀
  have h₁ : (C b * X (0 : Fin 2)).degreeOf 0 = 1 := by
    rw [degreeOf_mul_eq (C_ne_zero.mpr h) (X_ne_zero _), degreeOf_C, degreeOf_X_self]
  rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h₀,h₁];decide), h₁, ite_eq_right h]

theorem line₂_degree_right (b d t : K) :
    (line₂ b d t).degreeOf 1 = if d = 0 then 0 else 1 := by
  have h₀ : (C b * X (0 : Fin 2) - C t).degreeOf 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_sub_le ..).trans
    rw [degreeOf_mul_X_of_ne _ (by decide),degreeOf_C,degreeOf_C]
    exact le_rfl
  rw [line₂,add_comm,add_sub_assoc]
  by_cases h : d = 0
  · simpa [h] using h₀
  have h₁ : (C d * X (1 : Fin 2)).degreeOf 1 = 1 := by
    rw [degreeOf_mul_eq (C_ne_zero.mpr h) (X_ne_zero _), degreeOf_C, degreeOf_X_self]
  rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h₀,h₁];decide), h₁, ite_eq_right h]

theorem shift₂_line₂ (u v b d t : K) :
    shift₂ u v (line₂ b d t) = line₂ b d (t - (b*u+d*v)) := by
  simp only [line₂, map_add, map_sub, map_mul, shift₂_C, shift₂_X_zero, shift₂_X_one]
  ring

theorem line₂_associated_iff {b d t s : K} (h : b ≠ 0 ∨ d ≠ 0) :
    Associated (line₂ b d t) (line₂ b d s) ↔ t = s := by
  constructor
  · intro hA
    obtain ⟨x,y,hxy⟩ : ∃ x y : K, b*x+d*y=t := by
      rcases h with h | h
      · exact ⟨t/b,0,by simp [mul_div_cancel₀ _ h]⟩
      · exact ⟨0,t/d,by simp [mul_div_cancel₀ _ h]⟩
    let f := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y)
    have hz : f (line₂ b d t) = 0 := by simp [f,line₂,hxy]
    have hh := map_dvd f hA.dvd
    rw [hz,zero_dvd_iff] at hh
    simpa [f,line₂,hxy, sub_eq_zero] using hh
  · intro he; rw [he]

theorem line₂_scaled_associated (b d x y g : K) (hg : g ≠ 0) :
    Associated (line₂ (b*g) (d*g) (b*g*x+d*g*y)) (line₂ b d (b*x+d*y)) := by
  have he : line₂ (b*g) (d*g) (b*g*x+d*g*y) = line₂ b d (b*x+d*y) * C g := by
    simp only [line₂,map_add,map_mul]
    ring
  rw [he]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr hg).map C)

theorem small_int_cast_ne_zero (p : ℕ) [CharP K p] {i : ℤ}
    (hi : i.natAbs < p) (hn : i ≠ 0) : (i:K) ≠ 0 := by
  intro he
  have hd := (CharP.intCast_eq_zero_iff K p i).mp he
  exact hn (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hi))

theorem primitive_line (p : ℕ) [CharP K p] {i j : ℤ} {n : ℕ}
    (hn : n < p) (hi : i.natAbs ≤ n) (hj : j.natAbs ≤ n) (h : i ≠ 0 ∨ j ≠ 0)
    (x y : K) :
    ∃ b d : ℤ, Nat.Coprime b.natAbs d.natAbs ∧ (b ≠ 0 ∨ d ≠ 0) ∧
      b.natAbs ≤ n ∧ d.natAbs ≤ n ∧
      Associated (line₂ (i:K) (j:K) ((i:K)*x+(j:K)*y)) (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y)) := by
  have hh : 0 < i.gcd j ∧ i.gcd j ≤ n := by
    rcases h with h | h
    · exact ⟨Int.gcd_pos_of_ne_zero_left j h,(Int.gcd_le_natAbs_left j h).trans hi⟩
    · exact ⟨Int.gcd_pos_of_ne_zero_right i h,(Int.gcd_le_natAbs_right i h).trans hj⟩
  obtain ⟨b,d,hbd,hb,hd⟩ := Int.exists_gcd_one hh.1
  have hgb : i.natAbs = b.natAbs * i.gcd j := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hb
  have hgd : j.natAbs = d.natAbs * i.gcd j := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hd
  have hcop : Nat.Coprime b.natAbs d.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, ←Int.gcd_eq_natAbs,hbd]
  have hne : b ≠ 0 ∨ d ≠ 0 := Int.ne_zero_of_gcd (by omega)
  refine ⟨b,d,hcop,hne,(Nat.le_mul_of_pos_right _ hh.1).trans (hgb.symm.trans_le hi),
    (Nat.le_mul_of_pos_right _ hh.1).trans (hgd.symm.trans_le hj),?_⟩
  have hg : (i.gcd j : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun hd => (hh.2.trans_lt hn).not_ge (Nat.le_of_dvd hh.1 hd)
  have hbi : (i:K) = (b:K) * (i.gcd j : K) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z:K)) hb
  have hdj : (j:K) = (d:K) * (i.gcd j : K) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z:K)) hd
  rw [hbi,hdj]
  exact line₂_scaled_associated _ _ _ _ _ hg

end Singmaster
