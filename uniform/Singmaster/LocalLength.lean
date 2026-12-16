import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators
namespace Singmaster

variable {A ι : Type*} [CommRing A] [Fintype ι]

omit [Fintype ι] in
private theorem prod_sup_le_sup_prod (J : Ideal A) (W : ι → Ideal A) (s : Finset ι) :
    (∏ i ∈ s, (J ⊔ W i)) ≤ J ⊔ (∏ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    apply sup_le
    · exact sup_le (Ideal.mul_le_left.trans le_sup_left) (Ideal.mul_le_left.trans le_sup_left)
    · exact sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right

/-- Combining all fixed-order local memberships by CRT. -/
theorem crt_truncated_membership (V : ι → Ideal A) (hV : Pairwise fun i j => V i ⊔ V j = ⊤)
    (J : Ideal A) (M : ℕ) {f : A} (hf : ∀ i, f ∈ J ⊔ V i ^ M) :
    f ∈ J ⊔ (⨅ i, V i) ^ M := by
  classical
  have hpow : Pairwise fun i j => V i ^ M ⊔ V j ^ M = ⊤ :=
    fun _ _ hij => Ideal.pow_sup_pow_eq_top (hV hij)
  have hp1 : (∏ i, V i) = ⨅ i, V i := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := V) (fun i _ j _ hij => Ideal.isCoprime_iff_sup_eq.mpr (hV hij)))
  have hp2 : (∏ i, J ⊔ V i ^ M) = ⨅ i, J ⊔ V i ^ M := by
    apply Eq.trans (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) ?_)
    · simp
    · intro i _ j _ hij
      apply Ideal.isCoprime_iff_sup_eq.mpr
      apply top_unique
      rw [← hpow hij]
      exact sup_le_sup le_sup_right le_sup_right
  have hm : f ∈ ∏ i, J ⊔ V i ^ M := hp2 ▸ (Ideal.mem_iInf.mpr hf)
  have hh := prod_sup_le_sup_prod J (fun i => V i ^ M) Finset.univ hm
  rwa [Finset.prod_pow, hp1] at hh

section Length
variable {K : Type*} [Field K] [Algebra K A]

private theorem quotient_finrank_le {I J : Ideal A} (h : I ≤ J)
    [Module.Finite K (A ⧸ I)] :
    Module.finrank K (A ⧸ J) ≤ Module.finrank K (A ⧸ I) :=
  LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.factorₐ K h).toLinearMap)
    (Ideal.Quotient.factor_surjective h)

private theorem quotient_ideal_eq {I J : Ideal A} (h : I ≤ J)
    [Module.Finite K (A ⧸ I)] (hd : Module.finrank K (A ⧸ I) = Module.finrank K (A ⧸ J)) :
    I = J := by
  let F := (Ideal.Quotient.factorₐ K h).toLinearMap
  have hs : Function.Surjective F := Ideal.Quotient.factor_surjective h
  let : Module.Finite K (A ⧸ J) := Module.Finite.of_surjective F hs
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  apply h.antisymm
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  change Ideal.Quotient.mk J x = F 0
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

set_option maxHeartbeats 800000 in
/-- A single truncated quotient of small dimension detects a step at which
the descending chain stabilizes modulo the original ideal. -/
theorem exists_truncation_bound (K : Type*) [Field K] [Algebra K A]
    [Nonempty ι] (I : Ideal A) [Module.Finite K (A ⧸ I)]
    (V : ι → Ideal A) (hV : Pairwise fun i j => V i ⊔ V j = ⊤) (c : ℕ)
    (hd : Module.finrank K (A ⧸ I) ≤ c * Fintype.card ι) :
    ∃ i, ∀ M : ℕ, V i ^ c ≤ I ⊔ V i ^ M := by
  classical
  let W (i : ι) := I ⊔ V i ^ (c+1)
  have hW : Pairwise (Function.onFun IsCoprime W) := by
    intro i j hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    rw [← Ideal.pow_sup_pow_eq_top (m := c+1) (n := c+1) (hV hij)]
    exact sup_le_sup le_sup_right le_sup_right
  let F := LinearMap.pi (fun i : ι =>
    (Ideal.Quotient.factorₐ K (show I ≤ W i from le_sup_left)).toLinearMap)
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hW x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I z, hy⟩
  let (i : ι) : Module.Finite K (A ⧸ W i) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K (show I ≤ W i from le_sup_left)).toLinearMap
      (Ideal.Quotient.factor_surjective le_sup_left)
  have hsum : (∑ i, Module.finrank K (A ⧸ W i)) ≤ c * Fintype.card ι := by
    rw [← Module.finrank_pi_fintype]
    exact (LinearMap.finrank_le_finrank_of_surjective hs).trans hd
  have hi : ∃ i, Module.finrank K (A ⧸ W i) ≤ c := by
    by_contra! hn
    have hb : (∑ _i : ι, (c+1)) ≤ ∑ i, Module.finrank K (A ⧸ W i) :=
      Finset.sum_le_sum (fun i _ => hn i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    have hc := Fintype.card_pos (α := ι)
    nlinarith
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  let Q (n : ℕ) := I ⊔ V i ^ n
  let (n : ℕ) : Module.Finite K (A ⧸ Q n) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K (show I ≤ Q n from le_sup_left)).toLinearMap
      (Ideal.Quotient.factor_surjective le_sup_left)
  let d (n : ℕ) := Module.finrank K (A ⧸ Q n)
  have hstep : ∀ n, Q (n+1) ≤ Q n :=
    fun n => sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ n)) I
  have he : ∃ n ≤ c, Q (n+1) = Q n := by
    by_contra! hn
    have hdim : ∀ n ≤ c+1, n ≤ d n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hnc
        have hm := quotient_finrank_le (K := K) (hstep n)
        have hne : d (n+1) ≠ d n := by
          intro he
          exact hn n (by omega) (quotient_ideal_eq (K := K) (hstep n) he)
        have hil := ih (by omega)
        change d n ≤ d (n+1) at hm
        omega
    exact (Nat.not_succ_le_self c) ((hdim (c+1) le_rfl).trans hi)
  obtain ⟨n, hnc, he⟩ := he
  have hstart : V i ^ n ≤ I ⊔ V i ^ (n+1) :=
    (show V i ^ n ≤ Q n from le_sup_right).trans (le_of_eq he.symm)
  have hall : ∀ d : ℕ, V i ^ n ≤ I ⊔ V i ^ (n+d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have ht := Ideal.mul_mono_left (K := V i) ih
      rw [Ideal.sup_mul, ← pow_succ, ← pow_succ] at ht
      exact hstart.trans (sup_le
        le_sup_left (ht.trans (sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right)))
  intro M
  by_cases hm : n ≤ M
  · have ht := hall (M-n)
    rw [Nat.add_sub_of_le hm] at ht
    exact (Ideal.pow_le_pow_right hnc).trans ht
  · exact (Ideal.pow_le_pow_right (show M ≤ c by omega)).trans le_sup_right

end Length
end Singmaster
