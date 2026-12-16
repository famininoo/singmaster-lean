import Singmaster.AxisDivision
import Singmaster.PowerLift

set_option autoImplicit false

namespace Singmaster
open MvPolynomial

/-- Lift a finite generating-family certificate while preserving explicit
rectangular bounds on all coefficients. -/
theorem exists_grid_box_ideal_lift {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (m n A L M : ℕ) (B : ι → MvPolynomial (Fin 2) K)
    (V : MvPolynomial (Fin 2) K)
    (hB : ∀ i, B i ∈ box K (A*m) (A*n)) (hv : V ∈ box K (L*m) (L*n))
    (hV : V ∈ Ideal.span (Set.range B) ⊔
      (Ideal.span ({gridFactor K 0 m, gridFactor K 1 n} : Set _))^M) :
    ∃ (U : ι → MvPolynomial (Fin 2) K) (Z : ℕ → MvPolynomial (Fin 2) K),
      (∀ i, U i ∈ box K (M*m) (M*n)) ∧
      (∀ j ≤ M, Z j ∈ box K ((L+A+M)*m) ((L+A+M)*n)) ∧
      V = (∑ i, U i * B i) +
        ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(M-j) * Z j := by
  classical
  let F := gridFactor K 0 m
  let G := gridFactor K 1 n
  let I := Ideal.span ({F,G} : Set (MvPolynomial (Fin 2) K))
  change V ∈ Ideal.span (Set.range B) ⊔ I^M at hV
  obtain ⟨V₀,hV₀,W,hW,hVW⟩ := Submodule.mem_sup.mp hV
  obtain ⟨T,hT'⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) K)).mp hV₀
  have hT : (∑ i, T i * B i) = V₀ := hT'
  have hf : F ≠ 0 := gridFactor_ne_zero K 0 m
  have hg : G ≠ 0 := gridFactor_ne_zero K 1 n
  have hfdeg : (F^M).degreeOf 0 = M*m := by
    rw [degreeOf_pow_eq _ _ _ hf, gridFactor_degree_self]
  have hgdeg : (G^M).degreeOf 1 = M*n := by
    rw [degreeOf_pow_eq _ _ _ hg, gridFactor_degree_self]
  have hf0 : (F^M).degreeOf 1 = 0 := by
    rw [degreeOf_pow_eq _ _ _ hf, gridFactor_degree_other K 0 1 m (by decide), mul_zero]
  have hg0 : (G^M).degreeOf 0 = 0 := by
    rw [degreeOf_pow_eq _ _ _ hg, gridFactor_degree_other K 1 0 n (by decide), mul_zero]
  have hdiv₁ (i : ι) : ∃ Q R, T i = F^M * Q + R ∧
      (R = 0 ∨ R.degreeOf 0 < M*m) ∧ R.degreeOf 1 ≤ (T i).degreeOf 1 := by
    simpa only [hfdeg] using axis_division 0 1 (by decide) (F^M) (T i)
      (pow_ne_zero _ hf) hf0
  choose Q₁ R₁ h₁ hR₁ _ using hdiv₁
  have hdiv₂ (i : ι) : ∃ Q U, R₁ i = G^M * Q + U ∧
      (U = 0 ∨ U.degreeOf 1 < M*n) ∧ U.degreeOf 0 ≤ (R₁ i).degreeOf 0 := by
    simpa only [hgdeg] using axis_division 1 0 (by decide) (G^M) (R₁ i)
      (pow_ne_zero _ hg) hg0
  choose Q₂ U h₂ hU₂ hU₀ using hdiv₂
  have hU (i : ι) : U i ∈ box K (M*m) (M*n) := by
    apply mem_box_iff.mpr
    constructor
    · refine (hU₀ i).trans ?_
      rcases hR₁ i with h | h
      · simp [h]
      · exact h.le
    · rcases hU₂ i with h | h
      · simp [h]
      · exact h.le
  have hFmem : F^M ∈ I^M := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) M
  have hGmem : G^M ∈ I^M := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) M
  have hdiff (i : ι) : T i - U i ∈ I^M := by
    rw [h₁ i,h₂ i]
    have he : F^M * Q₁ i + (G^M * Q₂ i + U i) - U i = Q₁ i * F^M + Q₂ i * G^M := by ring
    rw [he]
    exact (I^M).add_mem ((I^M).mul_mem_left _ hFmem) ((I^M).mul_mem_left _ hGmem)
  let H := V - ∑ i, U i * B i
  have hHI : H ∈ I^M := by
    change V - ∑ i, U i * B i ∈ I^M
    rw [← hVW, ← hT]
    have he : (∑ i, T i * B i) + W - ∑ i, U i * B i =
        (∑ i, (T i - U i) * B i) + W := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      abel
    rw [he]
    exact (I^M).add_mem ((I^M).sum_mem (fun i _ =>
      by simpa only [mul_comm] using (I^M).mul_mem_left (B i) (hdiff i))) hW
  have hsum : (∑ i, U i * B i) ∈ box K ((L+A+M)*m) ((L+A+M)*n) := by
    apply Submodule.sum_mem
    intro i _
    refine box_mono ?_ ?_ (box_mul (hU i) (hB i)) <;> nlinarith
  have hHV : H ∈ box K ((L+A+M)*m) ((L+A+M)*n) :=
    (box K _ _).sub_mem (box_mono (by nlinarith) (by nlinarith) hv) hsum
  obtain ⟨Z,hZ,he⟩ := exists_grid_box_power_representation hHV hHI
  refine ⟨U,Z,hU,hZ,?_⟩
  rw [← he]
  dsimp [H]
  abel

end Singmaster
