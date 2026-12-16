import Singmaster.Translation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Singmaster
open MvPolynomial
variable {K : Type*} [Field K]

/-- The total contribution of distinct irreducible powers to one coordinate degree. -/
theorem sum_degreeOf_le_of_pow_dvd {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin 2) K) (B : MvPolynomial (Fin 2) K)
    (hB : B ≠ 0) (e : ℕ) (k : Fin 2)
    (hirr : ∀ j, Irreducible (f j))
    (hpair : Pairwise (fun i j => ¬ Associated (f i) (f j)))
    (hdvd : ∀ j, (f j)^e ∣ B) :
    e * (∑ j, (f j).degreeOf k) ≤ B.degreeOf k := by
  classical
  have hprod : (∏ j, (f j)^e) ∣ B := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      exact ((hirr i).isRelPrime_iff_not_dvd.mpr (fun h =>
        hpair hij ((hirr i).associated_of_dvd (hirr j) h))).pow
    · intro j _
      exact hdvd j
  obtain ⟨Q,hQ⟩ := hprod
  have hni (i : ι) : f i ≠ 0 := (hirr i).ne_zero
  have hprod_ne : (∏ j, (f j)^e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero e (hni j))
  have hQ_ne : Q ≠ 0 := by
    intro heq
    exact hB (by simp [hQ, heq])
  rw [hQ, degreeOf_mul_eq hprod_ne hQ_ne, degreeOf_prod_eq _ _
    (fun j _ => pow_ne_zero e (hni j))]
  simp only [degreeOf_pow_eq k _ e (hni _), ← Finset.mul_sum]
  omega

private theorem irreducible_degree_positive {R : MvPolynomial (Fin 2) K}
    (hR : Irreducible R) : 0 < R.degreeOf 0 + R.degreeOf 1 := by
  classical
  by_contra! h
  have h0 : R.degreeOf 0 ≤ 0 := by omega
  have h1 : R.degreeOf 1 ≤ 0 := by omega
  have he : R = C (R.coeff 0) := by
    apply MvPolynomial.ext
    intro s
    rw [coeff_C]
    split
    · rename_i hs
      simp [hs]
    · rename_i hs
      by_contra hn
      have hm : s ∈ R.support := mem_support_iff.mpr hn
      apply hs
      ext i
      fin_cases i
      · exact (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h0 s hm)).symm
      · exact (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h1 s hm)).symm
  have hc : R.coeff 0 ≠ 0 := by
    intro hz
    exact hR.ne_zero (he.trans (by simp [hz]))
  exact hR.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := Fin 2)))

/-- If an irreducible divides all the translates of a lower-bidegree
polynomial, two translates of that irreducible differ by a genuine period. -/
theorem shift_collision_period_nondegenerate (p m n : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (hm : m ≤ p) (hn : n ≤ p) (R B : MvPolynomial (Fin 2) K)
    (hirr : Irreducible R) (hB : B ≠ 0)
    (hdeg : B.degreeOf 0 + B.degreeOf 1 < m*n)
    (hR : ∀ z : Fin m × Fin n, R ∣ shift₂ (z.1.val : K) (z.2.val : K) B) :
    ∃ i j : ℤ, i.natAbs < m ∧ j.natAbs < n ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      ((i : K) ≠ 0 ∨ (j : K) ≠ 0) ∧ shift₂ (i : K) (j : K) R = R := by
  classical
  let f (z : Fin m × Fin n) := shift₂ (-(z.1.val : K)) (-(z.2.val : K)) R
  have hfdvd (z : Fin m × Fin n) : f z ∣ B := by
    have hd := map_dvd (shift₂ (-(z.1.val : K)) (-(z.2.val : K))) (hR z)
    simpa [f, shift₂_add] using hd
  have hfirr (z : Fin m × Fin n) : Irreducible (f z) := hirr.map (shift₂ _ _)
  have hnot : ¬ Pairwise (fun i j => ¬ Associated (f i) (f j)) := by
    intro hpair
    have h0 := sum_degreeOf_le_of_pow_dvd f B hB 1 0 hfirr hpair
      (fun z => by simpa using hfdvd z)
    have h1 := sum_degreeOf_le_of_pow_dvd f B hB 1 1 hfirr hpair
      (fun z => by simpa using hfdvd z)
    have hh : m*n ≤ (∑ z, (f z).degreeOf 0) + (∑ z, (f z).degreeOf 1) := by
      rw [← Finset.sum_add_distrib]
      have hs : ∑ _z : Fin m × Fin n, (1 : ℕ) ≤
          ∑ z : Fin m × Fin n, ((f z).degreeOf 0 + (f z).degreeOf 1) := by
        exact Finset.sum_le_sum (fun z _ => irreducible_degree_positive (hfirr z))
      simpa using hs
    omega
  simp only [Pairwise, not_forall, not_not] at hnot
  obtain ⟨z,w,hnw,hassoc⟩ := hnot
  let i : ℤ := (z.1.val : ℤ) - w.1.val
  let j : ℤ := (z.2.val : ℤ) - w.2.val
  have hi : i.natAbs < m := by
    have hz := z.1.isLt
    have hw := w.1.isLt
    dsimp [i]
    omega
  have hj : j.natAbs < n := by
    have hz := z.2.isLt
    have hw := w.2.isLt
    dsimp [j]
    omega
  have hnK : (i : K) ≠ 0 ∨ (j : K) ≠ 0 := by
    by_contra! hh
    have hi' : (z.1.val : K) = (w.1.val : K) := by
      simpa [i, sub_eq_zero] using hh.1
    have hj' : (z.2.val : K) = (w.2.val : K) := by
      simpa [j, sub_eq_zero] using hh.2
    have hmodi := (CharP.cast_eq_iff_mod_eq K p).mp hi'
    have hmodj := (CharP.cast_eq_iff_mod_eq K p).mp hj'
    have hizw : z.1 = w.1 := Fin.ext (by
      simpa only [Nat.mod_eq_of_lt (z.1.isLt.trans_le hm),
        Nat.mod_eq_of_lt (w.1.isLt.trans_le hm)] using hmodi)
    have hjzw : z.2 = w.2 := Fin.ext (by
      simpa only [Nat.mod_eq_of_lt (z.2.isLt.trans_le hn),
        Nat.mod_eq_of_lt (w.2.isLt.trans_le hn)] using hmodj)
    exact hnw (Prod.ext hizw hjzw)
  have hnZ : i ≠ 0 ∨ j ≠ 0 := by
    rcases hnK with hi | hj
    · exact Or.inl fun h => hi (by simp [h])
    · exact Or.inr fun h => hj (by simp [h])
  have hA : Associated R (shift₂ (i : K) (j : K) R) := by
    have h := hassoc.map (shift₂ (z.1.val : K) (z.2.val : K))
    simpa [f, i, j, shift₂_add, sub_eq_add_neg] using h
  exact ⟨i,j,hi,hj,hnZ,hnK,shift₂_eq_of_associated p _ _ R hirr.ne_zero hA.symm⟩

theorem shift_collision_period (p m n : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (hm : m ≤ p) (hn : n ≤ p) (R B : MvPolynomial (Fin 2) K)
    (hirr : Irreducible R) (hB : B ≠ 0)
    (hdeg : B.degreeOf 0 + B.degreeOf 1 < m*n)
    (hR : ∀ z : Fin m × Fin n, R ∣ shift₂ (z.1.val : K) (z.2.val : K) B) :
    ∃ i j : ℤ, i.natAbs < m ∧ j.natAbs < n ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      shift₂ (i : K) (j : K) R = R := by
  obtain ⟨i,j,hi,hj,hij,_,hp⟩ :=
    shift_collision_period_nondegenerate p m n hm hn R B hirr hB hdeg hR
  exact ⟨i,j,hi,hj,hij,hp⟩

end Singmaster
