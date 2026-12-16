import Growing07.CutPort

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Cost.StackBound OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Cuts
open Real (log exp)
open scoped Classical

/-! Passing the fixed integral matrices and the uniform endpoint maps
to a finite product of channels. Congruence uses one scalar for the
entire bundled matrix, not one scalar for each row. -/

variable {I E T T' α R S : Type} [Fintype I] [Fintype E] [CommRing R] [CommRing S]
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ} {r t : ℝ}

omit [Fintype I] in
theorem place_balanced [Finite I] [Fintype α] [Nonempty E] {f : E → α} (h : EvenFibers f) :
    Balanced (place (I:=I) f) := by
  obtain ⟨e,he⟩ := h.exists_prod
  let β := Fin (Fintype.card E / Fintype.card α)
  let : Nonempty β := ⟨(e (Classical.arbitrary E)).2⟩
  refine ⟨I → β,inferInstance,inferInstance,
    (Equiv.arrowCongr (Equiv.refl I) e).trans
      (Equiv.arrowProdEquivProdArrow I (fun _ => α) (fun _ => β)),?_⟩
  exact fun x => funext (fun i => he (x i))

theorem log_tuple (h : log (Fintype.card E) ≤ r) :
    log (Nat.card (Fin n → E)) ≤ (n:ℝ)*r := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)

omit [NumberField K] in
private theorem invertible [d : DecidableEq E] {M : Matrix E E K} (h : IsUnit M) :
    HasLeftInv M := by
  obtain rfl : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  exact h.exists_left_inv

omit [NumberField K] in
theorem bundle_inv [DecidableEq I] {W : T → I → Matrix E E (𝓞 K)} {u : T}
    (h : ∀ i, Design (W u i) r) :
    HasLeftInv ((bundle W u).map (algebraMap (𝓞 K) K)) := by
  change HasLeftInv ((piKronecker (W u)).map (algebraMap (𝓞 K) K))
  rw [← piKronecker_map]
  refine invertible (isUnit_piKronecker (A:=fun i => (W u i).map (algebraMap (𝓞 K) K)) ?_)
  intro i
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr
    ((h i).map (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).det_ne

omit [NumberField K] in
theorem bundle_arch {W : T → Fin n → Matrix E E (𝓞 K)} {u : T}
    (h : ∀ i, Design (W u i) r) (ht : (n:ℝ)*r ≤ t)
    (v : InfinitePlace K) (x y : Fin n → E) :
    v (↑(bundle W u x y) : K) ≤ exp t := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  rw [← v.norm_embedding_eq]
  change ‖f (∏ i, W u i (x i) (y i))‖ ≤ _
  rw [map_prod,norm_prod]
  refine (le_trans (b:=∏ _i : Fin n, exp r) ?_ ?_)
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      (h i).cost.entry f (x i) (y i))
  rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr ht

omit [Fintype E] in
theorem bundle_model {W : T → I → Matrix E E R} {W' : T' → I → Matrix E E R}
    {u : T} {v : T'} {f : R →+* S} (h : ∀ i, Models f (W' v i) (W u i)) :
    Models f (bundle W' v) (bundle W u) := by
  choose z hz h' using h
  refine ⟨∏ i, z i, IsUnit.prod_univ_iff.mpr hz,?_⟩
  change (piKronecker (W' v)).map f = (∏ i, z i) • (piKronecker (W u)).map f
  rw [← piKronecker_map,← piKronecker_map,← piKronecker_smul]
  exact congrArg piKronecker (funext h')

omit [Fintype E] in
theorem Models.lift {J : Ideal R} {A C : Matrix E E R}
    (h : Models (Ideal.Quotient.mk J) A C) :
    ∃ μ : R, ∀ x y, C x y - A x y * μ ∈ J := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨μ,hμ⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨μ,fun x y => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,map_mul,hμ]
  have hh := Matrix.ext_iff.mpr he x y
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul] at hh
  rw [hh,mul_right_comm,hv,one_mul,sub_self]

theorem place_pow_zero (v : FinPlace K) {ℓ : ℕ} (hv : v.resPrime.val = ℓ) (b : ℕ) :
    (ℓ : 𝓞 K ⧸ (v.asIdeal ^ v.e)^b)^b = 0 := by
  have hm := Roots.prime_power_mem v hv b
  rw [pow_mul] at hm
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_natCast,Nat.cast_pow] at h
  exact h

end Singmaster.Growing.Transport
