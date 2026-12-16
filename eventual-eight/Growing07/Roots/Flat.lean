import Growing07.Roots.Newton
import Growing07.GraphGroup
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The bivariate integral flat chart for one axis, tables.tex.  Coordinates
are ordered (root, inverse derivative); the theorem is coefficientwise in
the actual translated polynomial over any commutative base change. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset

namespace Newton
variable {R T : Type*} [CommRing R] [CommRing T]

def form (s : ℕ) (A Q : Polynomial R) : MvPolynomial (Fin 2) R :=
  result s (A.map C) (Q.map C) (X 0) (X 1)

theorem form_map (φ : R →+* T) (s : ℕ) (A Q : Polynomial R) :
    MvPolynomial.map φ (form s A Q) = form s (A.map φ) (Q.map φ) := by
  have hc : ((MvPolynomial.map φ : MvPolynomial (Fin 2) R →+* _).comp C) =
      (C (σ:=Fin 2)).comp φ := by
    apply RingHom.ext
    intro z
    exact map_C φ z
  rw [form,map_result,map_X,map_X,Polynomial.map_map,Polynomial.map_map,hc,
    form,Polynomial.map_map,Polynomial.map_map]

theorem translated (s : ℕ) (A Q : Polynomial R) (t w : R) :
    translate ![t,w] (form s A Q) =
      result s (A.map C) (Q.map C) (C t + X 0) (C w + X 1) := by
  let φ := (translate ![t,w]).toRingHom
  have hc : φ.comp (C (σ:=Fin 2)) = C := by
    apply RingHom.ext
    intro z
    exact translate_C ![t,w] z
  change φ (form s A Q) = _
  rw [form,map_result,Polynomial.map_map,Polynomial.map_map,hc]
  simp only [φ, AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    translate_X,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem coeff_form {s : ℕ} (hs : 0 < s) (A Q : Polynomial R) (t w : R)
    (ht : A.eval t = 0) (hw : (Polynomial.derivative A).eval t * w = 1)
    (m : Fin 2 →₀ ℕ) (hm : m.degree < s) :
    (translate ![t,w] (form s A Q)).coeff m =
      (C (σ:=Fin 2) (Q.eval t * w)).coeff m := by
  let I := idealOfVars (Fin 2) R
  have h₁ : (A.map C).eval (C (σ:=Fin 2) t) = 0 := by
    rw [Polynomial.eval_map_apply,ht,map_zero]
  have h₂ : (Polynomial.derivative (A.map C)).eval (C (σ:=Fin 2) t) * C w = 1 := by
    rw [Polynomial.derivative_map,Polynomial.eval_map_apply,← map_mul,hw,map_one]
  have hx : C t + X 0 - C t ∈ I := by
    rw [add_sub_cancel_left]
    exact Ideal.subset_span (Set.mem_range_self (0:Fin 2))
  have hy : C w + X 1 - C w ∈ I := by
    rw [add_sub_cancel_left]
    exact Ideal.subset_span (Set.mem_range_self (1:Fin 2))
  have he := result_order h₁ h₂ hx hy hs (Q.map C)
  rw [Polynomial.eval_map_apply,← map_mul, ← translated] at he
  have h := (mem_pow_idealOfVars_iff' _ _).mp he m hm
  rw [coeff_sub, sub_eq_zero] at h
  exact h

theorem trunc_form {s : ℕ} (hs : 0 < s) (A Q : Polynomial R) (t w : R)
    (ht : A.eval t = 0) (hw : (Polynomial.derivative A).eval t * w = 1) :
    Graph.trunc s (translate ![t,w] (form s A Q)) = C (Q.eval t * w) := by
  apply MvPolynomial.ext
  intro m
  refine (Graph.coeff_trunc s (translate ![t,w] (form s A Q)) m).trans ?_
  split
  · exact coeff_form hs _ _ _ _ ht hw _ ‹_›
  · rename_i hm
    have hn : (0:Fin 2 →₀ ℕ) ≠ m := by
      rintro rfl
      simp [hs] at hm
    rw [coeff_C,ite_eq_right hn]

end Newton

namespace Chart
variable {R : Type*} [CommRing R]

def flat (D : Chart) (s : ℕ) : MvPolynomial (Fin 2) ℤ := Newton.form s D.A D.Q

theorem flat_map (D : Chart) (s : ℕ) (φ : ℤ →+* R) :
    MvPolynomial.map φ (D.flat s) = Newton.form s (D.A.map φ) (D.Q.map φ) :=
  Newton.form_map φ s D.A D.Q

theorem flat_congr {D E : Chart} (s : ℕ) (φ : ℤ →+* R)
    (hA : D.A.map φ = E.A.map φ) (hQ : D.Q.map φ = E.Q.map φ) :
    MvPolynomial.map φ (D.flat s) = MvPolynomial.map φ (E.flat s) := by
  rw [D.flat_map,E.flat_map,hA,hQ]

theorem flat_trunc (D : Chart) {s : ℕ} (hs : 0 < s) (φ : ℤ →+* R) (t w : R)
    (ht : (D.A.map φ).eval t = 0) (hw : (D.D₁.map φ).eval t * w = 1) :
    Graph.trunc s (translate ![t,w] (MvPolynomial.map φ (D.flat s))) =
      C ((D.Q.map φ).eval t * w) := by
  rw [D.flat_map]
  apply Newton.trunc_form hs _ _ _ _ ht
  rw [Polynomial.derivative_map]
  exact hw

theorem flat_value (D : Chart) {s : ℕ} (hs : 0 < s) (φ : ℤ →+* R) (t w y : R)
    (ht : (D.F.map φ).eval t = 0) (hw : (D.D₁.map φ).eval t * w = 1)
    (hy : (D.J.map φ).eval t = (D.V.map φ).eval t * y) :
    Graph.trunc s (translate ![t,w] (MvPolynomial.map φ (D.flat s))) = C y := by
  rw [D.flat_trunc hs φ t w (D.root_eval φ ht) hw,D.value_eval φ ht hy,
    mul_right_comm,hw,one_mul]

end Chart


namespace Star
variable {a U G M : ℕ} (S : Star a U) (h : G.Coprime M)
variable {R : Type*} [CommRing R]

theorem flat_congr [NeZero M] (hS : S.Good M) {H H' : Polynomial ℤ}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) (s : ℕ) :
    MvPolynomial.map (red M) ((S.aux h H H').flat s) =
      MvPolynomial.map (red M) ((S.base H).flat s) :=
  Chart.flat_congr s _ (S.aux_A h H H') (S.aux_Q h hS hval)

theorem flat_base {s u : ℕ} (hs : 0 < s) (hu : u < U) (φ : ℤ →+* R)
    (H : Polynomial ℤ) {w : R} (hw : φ ((S.base H).D₁.eval (node a u)) * w = 1) :
    Graph.trunc s (translate ![φ (node a u),w] (MvPolynomial.map φ ((S.base H).flat s))) =
      C (φ (H.eval (node a u))) := by
  apply Chart.flat_value _ hs
  · rw [Polynomial.eval_map_apply]
    exact (congrArg φ (S.eval_F hu)).trans (map_zero φ)
  · rw [Polynomial.eval_map_apply]
    exact hw
  · simp only [base,Polynomial.eval_map_apply, Polynomial.eval_mul,map_mul]

theorem flat_aux {s : ℕ} (hs : 0 < s) (φ : ℤ →+* R) (H H' : Polynomial ℤ)
    {t w : R} (ht : ((S.sim h).map φ).eval t = 0)
    (hw : ((S.aux h H H').D₁.map φ).eval t * w = 1) :
    Graph.trunc s (translate ![t,w] (MvPolynomial.map φ ((S.aux h H H').flat s))) =
      C ((H'.map φ).eval t) :=
  Chart.flat_value _ hs _ _ _ _ ht hw (S.num_eval h φ H H' ht)

end Star

end Singmaster.Growing.Roots
