import Singmaster.WittRemainder
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators

set_option autoImplicit false
noncomputable section
namespace Singmaster
open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped BigOperators Polynomial Classical

/-- Univariate Hermite selector, bounded by the number of imposed Taylor
coefficients. -/
theorem exists_polynomial_selector {K : Type*} [Field K] (S : Finset K)
    (a : K) (J : ℕ) :
    ∃ Q : Polynomial K, Q.natDegree ≤ S.card*(J+1) ∧
      ∀ b ∈ S, (Polynomial.X-Polynomial.C b)^(J+1) ∣
        Q - Polynomial.C (if b=a then 1 else 0) := by
  classical
  let F (b : K) : Polynomial K := (Polynomial.X-Polynomial.C b)^(J+1)
  let I (b : S) : Ideal (Polynomial K) := Ideal.span {F b}
  have hi : Pairwise (Function.onFun IsCoprime I) := by
    intro b c hbc
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun h => hbc (Subtype.ext h))).isUnit).pow
  let z (b : S) : Polynomial K ⧸ I b :=
    Ideal.Quotient.mk (I b) (Polynomial.C (if b.val=a then 1 else 0))
  obtain ⟨qbar,hqbar⟩ := Ideal.quotientInfToPiQuotient_surj hi z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective qbar
  have hq (b : S) : F b ∣ q - Polynomial.C (if b.val=a then 1 else 0) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun hqbar b))
  let D := ∏ b ∈ S, F b
  have hD : D.Monic := Polynomial.monic_prod_of_monic _ _ (fun b _ => (Polynomial.monic_X_sub_C b).pow _)
  have hdeg : D.natDegree = S.card*(J+1) := by
    rw [Polynomial.natDegree_prod_of_monic S F (fun b _ => (Polynomial.monic_X_sub_C b).pow _)]
    simp [F,Polynomial.natDegree_pow]
  refine ⟨q %ₘ D, ?_, ?_⟩
  · rw [← hdeg]
    apply Polynomial.natDegree_le_of_degree_le
    rw [← Polynomial.degree_eq_natDegree hD.ne_zero]
    exact Polynomial.degree_modByMonic_le q hD
  · intro b hb
    have hd := (Finset.dvd_prod_of_mem F hb).trans (Polynomial.dvd_modByMonic_sub q D)
    have hs := dvd_add hd (hq ⟨b,hb⟩)
    rwa [sub_add_sub_cancel] at hs

/-- Ordinary simultaneous translation of all coordinates. -/
def ordTranslate {σ K : Type*} [CommRing K] (x : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => X i+C (x i))

/-- Agreement of ordinary Taylor coefficients up to total order (J). -/
def OrdJet {σ K : Type*} [CommRing K] (x : σ → K) (J : ℕ)
    (F G : MvPolynomial σ K) : Prop :=
  ∀ h : σ →₀ ℕ, h.degree ≤ J → (ordTranslate x F).coeff h = (ordTranslate x G).coeff h

private theorem high_pow_variable {σ K : Type*} [CommRing K] (i : σ) (J : ℕ)
    (P : MvPolynomial σ K) : High (fun _ => (1:ℝ)) (J:ℝ) (X i^(J+1)*P) := by
  have hX : High (fun _ : σ => (1:ℝ)) (J:ℝ) (X i^(J+1) : MvPolynomial σ K) := by
    rw [X_pow_eq_monomial]
    apply High.monomial
    rw [Finsupp.weight_single]
    simp [nsmul_eq_mul]
  exact hX.mul_right fun _ => zero_le_one

theorem ordJet_iff_high {σ K : Type*} [CommRing K] {x : σ → K} {J : ℕ}
    {F G : MvPolynomial σ K} :
    OrdJet x J F G ↔ High (fun _ : σ => (1:ℝ)) (J:ℝ) (ordTranslate x (F-G)) := by
  have hw (h : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (1:ℝ)) h = (h.degree:ℝ) := by
    simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  constructor
  · intro hj h hh
    rw [hw]
    by_contra! hn
    have he := hj h (by exact_mod_cast hn)
    apply (mem_support_iff.mp hh)
    rw [map_sub,coeff_sub]
    exact sub_eq_zero.mpr he
  · intro hj h hh
    have he := hj.coeff_eq_zero (m := h) (by rw [hw]; exact_mod_cast hh)
    rw [map_sub,coeff_sub,sub_eq_zero] at he
    exact he

theorem OrdJet.mul {σ K : Type*} [CommRing K] {x : σ → K} {J : ℕ}
    {F₁ F₂ G₁ G₂ : MvPolynomial σ K} (hF : OrdJet x J F₁ G₁)
    (hG : OrdJet x J F₂ G₂) : OrdJet x J (F₁*F₂) (G₁*G₂) := by
  rw [ordJet_iff_high] at hF hG ⊢
  rw [show F₁*F₂-G₁*G₂ = (F₁-G₁)*F₂+G₁*(F₂-G₂) by ring, map_add,map_mul,map_mul]
  exact (hF.mul_right fun _ => zero_le_one).add (hG.mul_left fun _ => zero_le_one)

/-- One selector in a chosen axis. It has the requested ordinary jet at
every grid point independently of the other coordinates. -/
theorem exists_ord_selector {σ K : Type*} [Field K] (i : σ) (S : Finset K)
    (a : K) (J : ℕ) :
    ∃ Q : MvPolynomial σ K,
      (∀ (w : σ → ℝ), (∀ j, 0 ≤ w j) → Deg w (S.card*(J+1:ℕ)*w i) Q) ∧
      ∀ b ∈ S, ∀ x : σ → K, x i = b → OrdJet x J Q (C (if b=a then 1 else 0)) := by
  classical
  obtain ⟨P,hP,hsel⟩ := exists_polynomial_selector S a J
  let A : Polynomial K →ₐ[K] MvPolynomial σ K := Polynomial.aeval (X i : MvPolynomial σ K)
  refine ⟨A P, ?_, ?_⟩
  · intro w hw
    simpa only [Nat.cast_mul] using deg_polynomial_aeval_X w i (hw i) P hP
  · intro b hb x hx
    obtain ⟨R,hR⟩ := hsel b hb
    have he : A P-C (if b=a then 1 else 0) = (X i-C b)^(J+1) * A R := by
      have hr := congrArg A hR
      simpa only [A,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,algebraMap_eq]
        using hr
    rw [ordJet_iff_high,he,map_mul,map_pow]
    have ht : ordTranslate x (X i-C b) = X i := by
      simp [ordTranslate, hx, algebraMap_eq]
    rw [ht]
    exact high_pow_variable i J _

end Singmaster
