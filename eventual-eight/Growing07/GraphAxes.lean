import Growing07.GraphCartier

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Classical
variable {σ τ K : Type*} [CommRing K] {p s E : ℕ} [Fact p.Prime] [NeZero s]

theorem small_graph_move {w : τ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (D : MvPolynomial σ (W p s (MvPolynomial τ K)))
    (u z : σ → W p s (MvPolynomial τ K)) (hz : ∀ i, WLow w 1 (z i))
    : Small w ((graph s D u)⁻¹ * graph s D (u+z)) := by
  constructor
  · intro i
    rw [mul_u,inv_u,graph_u,graph_u,neg_add_cancel_left]
    exact hz i
  · intro a
    by_cases ha : a.degree < s
    · have h₁ := wLow_coeff_translate_sub hw z hz (translate u D) a
      have h₂ := wLow_coeff_translate_sub hw z hz (trunc s (translate u D)) a
      have he := h₁.sub h₂
      rw [coeff_sub_apply,coeff_sub_apply,coeff_trunc,ite_eq_left ha,
        sub_sub_sub_cancel_right] at he
      rw [mul_poly, inv_poly,graph_poly,graph_poly,graph_u,graph_u,map_neg,
        translate_translate,show u+z+ -u = z by abel,neg_add_eq_sub, coeff_sub_apply,
        coeff_trunc,ite_eq_left ha,add_comm u z,←translate_translate]
      exact he
    · have hn : a ∉ (((graph s D u)⁻¹ * graph s D (u+z)).poly).support := by
        intro H
        exact ha ((le_totalDegree H).trans_lt (G.degree_lt _))
      have hx : coeff a (((graph s D u)⁻¹ * graph s D (u+z)).poly) = 0 := notMem_support_iff.mp hn
      rw [hx]
      exact WLow.zero

variable [DecidableEq σ]

theorem graded_graph_axis (i : σ) (D : MvPolynomial σ (W p s K))
    (hD : D.degreeOf i ≤ E) (hE : 0 < E) (v : σ → W p s K) :
    Graded (axisWt (σ:=σ) (s:=s) E)
      (graph s (MvPolynomial.map (W.map C) D)
        (Function.update (W.map C ∘ v) i (W.teich (X none)))) := by
  let z : σ → W p s (Axis σ s K) :=
    Function.update (W.map C ∘ v) i (W.teich (X none))
  let r : σ → ℝ := fun j => if j = i then (E:ℝ)⁻¹ else 0
  have hz (j : σ) : WDeg (axisWt E) (r j) (z j) := by
    simp only [z,r,Function.update_apply,Function.comp_apply]
    split
    · exact WDeg.teich (Deg.X le_rfl)
    · exact WDeg.map_C
  constructor
  · intro j
    apply (hz j).mono
    unfold r
    split
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hE)
    · exact zero_le_one
  · intro a
    rw [graph_poly,coeff_trunc]
    split
    next ha =>
      rw [coeff_translate,hasse_map,eval_eq]
      apply WDeg.sum
      intro b hb
      have hd : b i ≤ E :=
        (monomial_le_degreeOf i (support_map_subset _ _ hb)).trans
          ((degreeOf_hasse_le a D i).trans ((Nat.sub_le _ _).trans hD))
      have hp : WDeg (axisWt E) (∑ j ∈ b.support, (b j : ℝ)*r j)
          (∏ j ∈ b.support, z j ^ b j) := WDeg.prod fun j _ => (hz j).pow _
      have hb' : ∑ j ∈ b.support, (b j : ℝ)*r j ≤ 1 := by
        simp only [r,mul_ite,mul_zero,Finset.sum_ite_eq',←div_eq_mul_inv]
        split
        · exact (div_le_one (by positivity : 0 < (E:ℝ))).mpr (by exact_mod_cast hd)
        · exact zero_le_one
      rw [coeff_map]
      apply ((WDeg.map_C).mul hp).mono
      rw [zero_add]
      exact hb'.trans (by exact_mod_cast (show 1 ≤ s-a.degree by omega))
    · exact WDeg.zero

omit [DecidableEq σ] [NeZero s] in
private theorem fixedW {τ' : Type*} (f : MvPolynomial τ K →+* MvPolynomial τ' K)
    (hf : ∀ x, f (C x) = C x) (t : W p s K) : W.map f (W.map C t) = W.map C t := by
  ext j
  simp only [W.slot_map,hf]

theorem param_graph_map {τ' : Type*} (f : MvPolynomial τ K →+* MvPolynomial τ' K)
    (hf : ∀ x, f (C x) = C x) (i : σ) (D : MvPolynomial σ (W p s K))
    (v : σ → W p s K) (a : MvPolynomial τ K) :
    map (W.map f) (graph s (MvPolynomial.map (W.map C) D)
      (Function.update (W.map C ∘ v) i (W.teich a))) =
    graph s (MvPolynomial.map (W.map C) D)
      (Function.update (W.map C ∘ v) i (W.teich (f a))) := by
  rw [map_graph,Function.comp_update,W.map_teich]
  have he : MvPolynomial.map (W.map f) (MvPolynomial.map (W.map C) D) =
      MvPolynomial.map (W.map C) D := by
    ext a
    simp only [coeff_map,fixedW f hf]
  have hu : W.map f ∘ (W.map C ∘ v) = W.map C ∘ v := funext fun _ => fixedW _ hf _
  rw [he,hu]

variable [CharP K p] [Fintype σ]
def graphPath (i : σ) (D : MvPolynomial σ (W p s K))
    (hD : D.degreeOf i ≤ E) (hE : 0 < E) (v : σ → W p s K) :
    Path E (fun x : K => graph s D (Function.update v i (W.teich x))) where
  poly := graph s (MvPolynomial.map (W.map C) D)
    (Function.update (W.map C ∘ v) i (W.teich (X none)))
  grade := graded_graph_axis i D hD hE v
  eval x := by
    rw [param_graph_map _ (fun z => aeval_C _ _),map_graph,Function.comp_update,W.map_teich]
    have he : evalAt (σ:=σ) (s:=s) x (X none) = C x :=
      aeval_X (fun i => Option.elim i (C x) X) none
    rw [he]
  shift x := by
    let F : MvPolynomial σ (W p s (Axis σ s K)) := MvPolynomial.map (W.map C) D
    let u : σ → W p s (Axis σ s K) := Function.update (W.map C ∘ v) i (W.teich (C x))
    let z : σ → W p s (Axis σ s K) := Pi.single i (W.teich (X none))
    have hz : ∀ j, WLow (jetWt p) 1 (z j) := by
      intro j
      by_cases hj : j = i
      · subst j
        unfold z
        rw [Pi.single_eq_same]
        exact WLow.teich (Low.X le_rfl)
      · simp [z,hj]
    have he : around (σ:=σ) (s:=s) x (X none) = C x + X none :=
      aeval_X (fun i => Option.elim i (C x + X none) (fun j => X (some j))) none
    refine ⟨_,small_graph_move jetWt_nonneg F u z hz,?_⟩
    rw [param_graph_map _ (fun z => aeval_C _ _),map_graph,Function.comp_update,W.map_teich,he]
    change _ = normal (graph s F u * ((graph s F u)⁻¹ * graph s F (u+z)))
    rw [mul_inv_cancel_left]
    apply normal_graph_eq
    intro j
    by_cases hj : j = i
    · subst j; simp [u,z]
    · simp [u,z,hj]

end Singmaster.Growing.Graph
