import Growing07.GraphOrder
import Mathlib.RingTheory.Ideal.Quotient.Basic

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price

open MvPolynomial

/-! Shared Taylor variables. Every slot is an ordinary polynomial in the
same variables, not a tensor of independent Taylor-index spaces. -/
variable {σ R : Type*} [CommRing R] {J q n : ℕ}

def shiftWeight (δ : σ → R) (h i : σ →₀ ℕ) : R :=
  i.choose h * (i - h).prod (fun j k => δ j ^ k)

/-- The exact left-translation formula; non-dominating orders automatically
carry zero coefficient in every characteristic. -/
theorem shift_exact (a z : σ → R) (h : σ →₀ ℕ) (F : MvPolynomial σ R) :
    (translate a F).coeff h =
      ∑ i ∈ (translate z F).support, (translate z F).coeff i * shiftWeight (a-z) h i := by
  classical
  conv_lhs => rw [← sub_add_cancel a z, ← translate_translate, as_sum (translate z F),
    map_sum, coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_translate_monomial, shiftWeight]
  ring

/-- The same finite order list and the same linear functional work for
*all* entries, without a dependence on the polynomial. This is the
form needed for the M-only recovery map. -/
theorem shift_mod (I : Ideal R) {a z : σ → R} (hz : ∀ i, a i - z i ∈ I^q)
    (h : σ →₀ ℕ) (hn : n ≤ q * (J+1-h.degree))
    (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (F : MvPolynomial σ R) :
    (translate a F).coeff h -
      ∑ i ∈ S, (translate z F).coeff i * shiftWeight (a-z) h i ∈ I^n := by
  classical
  let P := translate z F
  let Q := ∑ i ∈ S, monomial i (P.coeff i)
  have hQ (i : σ →₀ ℕ) : (P - Q).coeff i ∈ (I^q) ^ (J+1-i.degree) := by
    by_cases h : i.degree ≤ J
    · simp [Q, coeff_monomial, hS _ h]
    · simp [show J+1-i.degree = 0 by omega]
  have hjet := Graph.coeff_translate_mem_pow (I^q) (a-z) hz (J+1) (P - Q) hQ h
  have hcoef : (translate (a-z) Q).coeff h =
      ∑ i ∈ S, P.coeff i * shiftWeight (a-z) h i := by
    unfold Q
    rw [map_sum, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_translate_monomial, shiftWeight]
    ring
  rw [map_sub, coeff_sub_apply, hcoef, ← pow_mul, show translate (a-z) P = translate a F by
    rw [show P = translate z F from rfl, translate_translate, sub_add_cancel]] at hjet
  exact Ideal.pow_le_pow_right hn hjet


variable {A B X : Type*}

/-- One distinguished auxiliary label per true label; every order from
the auxiliary list is available at M. This definition is independent of
the tensor entries. -/
def rowCoeff [DecidableEq A] (S : Finset (σ →₀ ℕ)) (z : A → σ → R)
    (a : B → σ → R) (r : B → A) (c : B → R) (b : B) (h : σ →₀ ℕ)
    (i : A × ↥S) : R :=
  if i.1 = r b then c b * shiftWeight (a b - z (r b)) h i.2 else 0

/-- The shared-variable transport. May be applied pointwise to a
product of all ordinary factors (or to its probe difference). -/
theorem weighted_mod [Fintype A] [DecidableEq A]
    (I : Ideal R) (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (z : A → σ → R) (a : B → σ → R) (r : B → A) (c : B → R)
    (b : B) (h : σ →₀ ℕ) (hn : n ≤ q * (J+1-h.degree))
    (hz : ∀ j, a b j - z (r b) j ∈ I^q)
    (U : A → R) (V : R) (hV : V - U (r b) * c b ∈ I^n)
    (F : MvPolynomial σ R) :
    V * (translate (a b) F).coeff h - ∑ i : A × ↥S,
      (U i.1 * (translate (z i.1) F).coeff i.2.val) * rowCoeff S z a r c b h i ∈ I^n := by
  have ht := shift_mod I hz h hn S hS F
  have h1 := Ideal.mul_mem_right ((translate (a b) F).coeff h) _ hV
  have h2 := Ideal.mul_mem_left (I^n) (U (r b) * c b) ht
  have e : (∑ i : A × ↥S, (U i.1 * (translate (z i.1) F).coeff i.2.val) *
      rowCoeff S z a r c b h i) = U (r b) * c b *
      ∑ i ∈ S, (translate (z (r b)) F).coeff i * shiftWeight (a b-z (r b)) h i := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (r b)]
    · rw [← Finset.sum_coe_sort S, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rowCoeff, ↓reduceIte]
      ring
    · intro j _ hj
      simp [rowCoeff,hj]
    · simp
  rw [e]
  convert (I^n).add_mem h1 h2 using 1
  ring


/-- Remove one local unit per channel. The correction c is a single
integral representative **independent of both wire indices and the masks**.
The masks may be represented by an arbitrary common factor η. -/
theorem matching_scalar {D E ι : Type*} [Fintype ι] (I : Ideal R)
    {U V : ι → Matrix E D R} {m : ι → R ⧸ I}
    (hm : ∀ j, IsUnit (m j))
    (hUV : ∀ j, (U j).map (Ideal.Quotient.mk I) =
      m j • ((V j).map (Ideal.Quotient.mk I))) :
    ∃ c : R, ∀ (x : ι → D) (y : ι → E) (η : R),
      (η * ∏ j, V j (y j) (x j)) - (η * ∏ j, U j (y j) (x j)) * c ∈ I := by
  choose μ hμ using fun j => (hm j).exists_right_inv
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (I := I) (∏ j, μ j)
  refine ⟨c, fun x y η => Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul, map_prod, map_mul, map_mul, map_prod, hc, mul_assoc,
    ← Finset.prod_mul_distrib]
  apply congrArg
  apply Finset.prod_congr rfl
  intro j _
  have hj := congrArg (fun A => A (y j) (x j)) (hUV j)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hj
  rw [hj, mul_right_comm, hμ, one_mul]

end Singmaster.Growing.Price
