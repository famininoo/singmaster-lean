import Singmaster.SlotSource
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

noncomputable section
namespace Singmaster

open Polynomial
open scoped Classical

def omitPoly (K : Type*) [Field K] (m : ℕ) (j : Fin m) : Polynomial K :=
  ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (l.val:K))

theorem omitPoly_natDegree (K : Type*) [Field K] (m : ℕ) (j : Fin m) :
    (omitPoly K m j).natDegree = m-1 := by
  rw [omitPoly, Polynomial.natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]

/-- A bounded-degree polynomial partition of unity at distinct grid points. -/
theorem exists_omitPoly_partition {K : Type*} [Field K] {p m : ℕ}
    [Fact p.Prime] [CharP K p] (hm : 0 < m) (hmp : m ≤ p) (E : ℕ) :
    ∃ U : Fin m → Polynomial K, (∀ j, (U j).natDegree ≤ E) ∧
      ∑ j, (omitPoly K m j)^E * U j = 1 := by
  classical
  by_cases hE : E = 0
  · subst E
    let j : Fin m := ⟨0,hm⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [h]
    · simp
  have hEp : 0 < E := Nat.pos_of_ne_zero hE
  let F (j : Fin m) : Polynomial K := X - C (j.val:K)
  have hF (j : Fin m) : Monic (F j) := monic_X_sub_C _
  have hc : Function.Injective (fun j : Fin m => (j.val:K)) := by
    intro j l h
    apply Fin.ext
    exact CharP.natCast_injOn_Iio K p (j.isLt.trans_le hmp) (l.isLt.trans_le hmp) h
  have hco := pairwise_coprime_X_sub_C hc
  have hBez (j : Fin m) : IsCoprime ((omitPoly K m j)^E) ((F j)^E) := by
    apply IsCoprime.pow
    apply IsCoprime.prod_left
    intro l hl
    exact hco (Finset.mem_erase.mp hl).1
  choose V W hVW using hBez
  let U (j : Fin m) := V j %ₘ ((F j)^E)
  have hdegF (j : Fin m) : ((F j)^E).natDegree = E := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  have hdegU (j : Fin m) : (U j).natDegree < E := by
    by_cases hz : U j = 0
    · simp [hz,hEp]
    · rw [← hdegF j]
      exact Polynomial.natDegree_lt_natDegree hz
        (Polynomial.degree_modByMonic_lt _ ((hF j).pow E))
  let Q (j : Fin m) := (omitPoly K m j)^E * U j
  have hQ1 (j : Fin m) : (F j)^E ∣ Q j - 1 := by
    have hv := modByMonic_add_div (V j) ((F j)^E)
    change U j + (F j)^E * (V j /ₘ (F j)^E) = V j at hv
    have hw := hVW j
    change V j * (omitPoly K m j)^E + W j * (F j)^E = 1 at hw
    refine ⟨-((omitPoly K m j)^E * (V j /ₘ (F j)^E) + W j),?_⟩
    rw [← hw]
    change (omitPoly K m j)^E * U j - _ = _
    linear_combination (omitPoly K m j)^E * hv
  have hQ0 (j l : Fin m) (hjl : j ≠ l) : (F j)^E ∣ Q l := by
    have he : j ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hjl,Finset.mem_univ j⟩
    have hbase : F j ∣ omitPoly K m l := Finset.dvd_prod_of_mem F he
    exact (pow_dvd_pow_of_dvd hbase E).trans (dvd_mul_right _ _)
  let H := (∑ j, Q j) - 1
  have hHd (j : Fin m) : (F j)^E ∣ H := by
    have hsum := Finset.sum_erase_add Finset.univ Q (Finset.mem_univ j)
    dsimp [H]
    rw [← hsum, add_sub_assoc]
    apply dvd_add _ (hQ1 j)
    exact Finset.dvd_sum (fun l hl => hQ0 j l (Finset.mem_erase.mp hl).1.symm)
  have hprod : (∏ j, (F j)^E) ∣ H := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro j _ l _ h
      exact (IsCoprime.pow (hco h)).isRelPrime
    · intro j _
      exact hHd j
  have hdProd : (∏ j, (F j)^E).natDegree = m*E := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => pow_ne_zero _ (hF j).ne_zero)]
    simp [hdegF]
  have hD : ∀ j, (Q j).natDegree ≤ m*E-1 := by
    intro j
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_pow, omitPoly_natDegree]
    have hm' : E*(m-1)+E = m*E := by
      calc
        _ = E*(m-1)+E*1 := by rw [mul_one]
        _ = E*m := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
        _ = _ := Nat.mul_comm _ _
    have hu := hdegU j
    omega
  have hHlt : H.natDegree < m*E := by
    have hme := Nat.mul_pos hm hEp
    have hdSum := Polynomial.natDegree_sum_le_of_forall_le Finset.univ Q (fun j _ => hD j)
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans
      (max_le hdSum (by simp))) (by omega)
  have hHz : H = 0 := by
    by_contra hz
    have hd := Polynomial.natDegree_le_of_dvd hprod hz
    rw [hdProd] at hd
    exact hHlt.not_ge hd
  exact ⟨U,fun j => (hdegU j).le,sub_eq_zero.mp hHz⟩

/-- Evaluation of an omitted univariate product at a Witt base variable. -/
theorem aeval_omitPoly_base (K : Type*) [Field K] {σ : Type*} {s : ℕ} [NeZero s]
    (i : σ) (m : ℕ) (j : Fin m) :
    Polynomial.aeval (MvPolynomial.X (i,(0:Fin s)) : MvPolynomial (σ × Fin s) K)
      (omitPoly K m j) =
    ∏ l ∈ Finset.univ.erase j,
      (MvPolynomial.X (i,(0:Fin s)) - MvPolynomial.C (l.val:K)) := by
  simp only [omitPoly,map_prod,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq]

end Singmaster
