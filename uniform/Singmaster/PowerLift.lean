import Singmaster.Bidegree
import Singmaster.GridIdeal
import Singmaster.AxisDivision

open scoped BigOperators
namespace Singmaster
open MvPolynomial

private theorem ideal_pair_pow_succ {A : Type*} [CommRing A] (I J : Ideal A) (M : ℕ) :
    (I ⊔ J)^(M+1) = J^(M+1) ⊔ I*(I ⊔ J)^M := by
  induction M with
  | zero => simp [sup_comm]
  | succ M ih =>
    conv_lhs => rw [pow_succ', Ideal.sup_mul]
    have hB : J * (I ⊔ J)^(M+1) ≤ J^(M+2) ⊔ I*(I ⊔ J)^(M+1) := by
      conv_lhs => rw [ih, Ideal.mul_sup]
      apply sup_le
      · rw [← pow_succ']; exact le_sup_left
      · rw [← mul_assoc, mul_comm J I, mul_assoc]
        exact (Ideal.mul_mono_right (Ideal.mul_mono_left (show J ≤ I ⊔ J from le_sup_right))).trans
          (by rw [← pow_succ']; exact le_sup_right)
    apply le_antisymm (sup_le le_sup_right hB)
    apply sup_le
    · rw [pow_succ']
      exact (Ideal.mul_mono_right (pow_le_pow_left' (show J ≤ I ⊔ J from le_sup_right) _)).trans le_sup_right
    · exact le_sup_left

private theorem low_remainder_unique {K : Type*} [Field K]
    {F P A B R S : MvPolynomial (Fin 2) K} (hF : F ≠ 0)
    (hP : P = F*A+R) (hQ : P = F*B+S)
    (hR : R = 0 ∨ R.degreeOf 0 < F.degreeOf 0)
    (hS : S = 0 ∨ S.degreeOf 0 < F.degreeOf 0) : R = S := by
  by_contra hne
  have hdiff : F*(B-A) = R-S := by
    rw [mul_sub]
    rw [← add_sub_cancel_right (F*B) S, ← hQ, hP]
    abel
  have hnz : R-S ≠ 0 := sub_ne_zero.mpr hne
  have hBA : B-A ≠ 0 := by
    intro he
    apply hnz
    simpa [he] using hdiff.symm
  have hd := degreeOf_mul_eq (n := (0 : Fin 2)) hF hBA
  rw [hdiff] at hd
  rcases hR with rfl | hR <;> rcases hS with rfl | hS
  · exact hne rfl
  · simp only [zero_sub, degreeOf_neg] at hd
    omega
  · simp only [sub_zero] at hd
    omega
  · have hh := degreeOf_sub_le (0 : Fin 2) R S
    omega

/-- A bounded bidegree representation in a power of a two-generator ideal,
assuming remainder division along the first axis preserves the second degree. -/
theorem exists_box_power_representation_of_division {K : Type*} [Field K]
    {F G : MvPolynomial (Fin 2) K} (hF : F ≠ 0) (hG : G ≠ 0)
    (hG0 : G.degreeOf 0 = 0)
    (hdiv : ∀ P : MvPolynomial (Fin 2) K, ∃ Q R, P = F * Q + R ∧
      (R = 0 ∨ R.degreeOf 0 < F.degreeOf 0) ∧ R.degreeOf 1 ≤ P.degreeOf 1)
    {u v M : ℕ} {P : MvPolynomial (Fin 2) K}
    (hbox : P ∈ box K u v) (hP : P ∈ (Ideal.span ({F,G} : Set _))^M) :
    ∃ Z : ℕ → MvPolynomial (Fin 2) K, (∀ j ≤ M, Z j ∈ box K u v) ∧
      P = ∑ j ∈ Finset.range (M+1), F^j * G^(M-j) * Z j := by
  classical
  have hspan : Ideal.span ({F,G} : Set _) = Ideal.span {F} ⊔ Ideal.span {G} := by
    rw [← Ideal.span_union]
    simp
    exact Ideal.span_pair_comm
  rw [hspan] at hP
  induction M generalizing P with
  | zero =>
    exact ⟨fun _ => P, fun _ _ => hbox, by simp⟩
  | succ M ih =>
    rw [ideal_pair_pow_succ, Ideal.span_singleton_pow] at hP
    obtain ⟨B,hB,C,hC,hBC⟩ := Submodule.mem_sup.mp hP
    obtain ⟨A,rfl⟩ := Ideal.mem_span_singleton.mp hB
    obtain ⟨T,hT,rfl⟩ := Ideal.mem_span_singleton_mul.mp hC
    obtain ⟨Q,R,hAR,hR,_⟩ := hdiv A
    let T' := T+G^(M+1)*Q
    have hTw : T' ∈ (Ideal.span ({F} : Set _) ⊔ Ideal.span {G})^M := by
      refine Ideal.add_mem _ hT ?_
      apply Ideal.mul_mem_right Q
      exact (Ideal.pow_le_pow_right (Nat.le_succ M)) (Ideal.pow_mem_pow
        (show G ∈ Ideal.span ({F} : Set _) ⊔ Ideal.span {G} from
          (show Ideal.span ({G} : Set _) ≤ Ideal.span {F} ⊔ Ideal.span {G} from le_sup_right)
            (Ideal.subset_span (by simp))) (M+1))
    let L := G^(M+1)*R
    have hsum : P = F*T'+L := by
      rw [← hBC,hAR]
      dsimp [T',L]
      ring
    have hLlow : L = 0 ∨ L.degreeOf 0 < F.degreeOf 0 := by
      rcases hR with rfl | hR
      · simp [L]
      · by_cases hr : R = 0
        · simp [L,hr]
        · right
          dsimp [L]
          rwa [degreeOf_mul_eq (pow_ne_zero _ hG) hr, degreeOf_pow_eq _ _ _ hG, hG0, mul_zero, zero_add]
    obtain ⟨U,V,hUV,hV,hV1⟩ := hdiv P
    have hLV : L = V := low_remainder_unique hF hsum hUV hLlow hV
    have hLbox : L ∈ box K u v := by
      have hPb := mem_box_iff.mp hbox
      apply mem_box_iff.mpr
      refine ⟨?_, (hLV ▸ hV1).trans hPb.2⟩
      by_cases hT0 : T' = 0
      · rw [hsum, hT0, mul_zero, zero_add] at hPb
        exact hPb.1
      rcases hLlow with hL0 | hL0
      · simp [hL0]
      · have hh : L.degreeOf 0 < (F*T').degreeOf 0 := by
          rw [degreeOf_mul_eq hF hT0]
          omega
        have hp' := hPb.1
        rw [hsum, degreeOf_add_eq_of_degreeOf_lt hh] at hp'
        exact hh.le.trans hp'
    have hRbox : R ∈ box K u v := by
      by_cases hR0 : R = 0
      · simp [hR0]
      exact box_of_dvd (mul_ne_zero (pow_ne_zero _ hG) hR0)
        (by exact ⟨_, mul_comm _ _⟩) hLbox
    have hprod : F*T' ∈ box K u v := by
      have hh := (box K u v).sub_mem hbox hLbox
      rwa [hsum, add_sub_cancel_right] at hh
    have hTbox : T' ∈ box K u v := by
      by_cases hT0 : T' = 0
      · simp [hT0]
      exact box_of_dvd (mul_ne_zero hF hT0) (by exact ⟨_, mul_comm _ _⟩) hprod
    obtain ⟨Z,hZ,hTe⟩ := ih hTbox hTw
    let Z' (j : ℕ) := match j with | 0 => R | j+1 => Z j
    refine ⟨Z', ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hRbox
      | succ j => exact hZ j (by omega)
    · rw [Finset.sum_range_succ', hsum, hTe, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        change F * (F ^ j * G ^ (M-j) * Z j) =
          F ^ (j+1) * G ^ (M+1-(j+1)) * Z j
        rw [show M+1-(j+1) = M-j by omega, pow_succ]
        ring
      · simp [Z',L]

/-- Final bounded residual decomposition for the rectangular-grid ideal. -/
theorem exists_grid_box_power_representation {K : Type*} [Field K]
    {m n u v M : ℕ} {P : MvPolynomial (Fin 2) K}
    (hbox : P ∈ box K u v)
    (hP : P ∈ (Ideal.span ({gridFactor K 0 m, gridFactor K 1 n} : Set _))^M) :
    ∃ Z : ℕ → MvPolynomial (Fin 2) K, (∀ j ≤ M, Z j ∈ box K u v) ∧
      P = ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j *
        (gridFactor K 1 n)^(M-j) * Z j := by
  refine exists_box_power_representation_of_division
    (gridFactor_ne_zero K 0 m) (gridFactor_ne_zero K 1 n)
    (gridFactor_degree_other K 1 0 n (by decide)) ?_ hbox hP
  intro Q
  exact axis_division 0 1 (by decide) (gridFactor K 0 m) Q
    (gridFactor_ne_zero K 0 m) (gridFactor_degree_other K 0 1 m (by decide))

end Singmaster
