import Growing07.GraphGroup

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial
open scoped Classical
variable {σ τ R : Type*} [CommRing R] {s : ℕ}

theorem trunc_C [NeZero s] (c : R) : trunc s (C (σ:=σ) c) = C c := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_trunc,coeff_C]
  by_cases h : 0 = m
  · subst m; simp [NeZero.pos s]
  · simp [h]

theorem trunc_sub (s : ℕ) (P Q : MvPolynomial σ R) :
    trunc s (P-Q) = trunc s P - trunc s Q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_sub,coeff_trunc]
  split <;> simp

theorem trunc_add (s : ℕ) (P Q : MvPolynomial σ R) :
    trunc s (P+Q) = trunc s P + trunc s Q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_add_apply,coeff_trunc]
  split <;> simp

theorem trunc_sum {ι : Type*} (s : ℕ) (S : Finset ι) (P : ι → MvPolynomial σ R) :
    trunc s (∑ i ∈ S, P i) = ∑ i ∈ S, trunc s (P i) := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_sum,coeff_trunc]
  split <;> simp_all

theorem trunc_C_mul (s : ℕ) (c : R) (P : MvPolynomial σ R) :
    trunc s (C c*P) = C c*trunc s P := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_C_mul,coeff_trunc]
  split <;> simp

theorem trunc_rename (s : ℕ) {e : σ → τ} (he : Function.Injective e) (P : MvPolynomial σ R) :
    trunc s (rename e P) = rename e (trunc s P) := by
  apply MvPolynomial.ext
  intro m
  by_cases h : ∃ n, Finsupp.mapDomain e n = m
  · obtain ⟨n,rfl⟩ := h
    simp only [coeff_trunc,coeff_rename_mapDomain e he, Finsupp.degree_mapDomain]
  · have hx (Q : MvPolynomial σ R) : (rename e Q).coeff m = 0 := by
      by_contra hc
      have hm := mem_support_iff.mpr hc
      rw [support_rename_of_injective he] at hm
      obtain ⟨n,_,hn⟩ := Finset.mem_image.mp hm
      exact h ⟨n,hn⟩
    simp [coeff_trunc,hx]

theorem translate_rename (v : τ → R) (e : σ → τ) (P : MvPolynomial σ R) :
    translate v (rename e P) = rename e (translate (v ∘ e) P) := by
  have h : (translate v).comp (rename e) = (rename e).comp (translate (v ∘ e)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate_X]
  exact DFunLike.congr_fun h P

theorem deg_translate (i : σ) (v : σ → R) (P : MvPolynomial σ R) :
    degreeOf i (translate v P) ≤ degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have h : hasse m P ≠ 0 := by
    have hj := mem_support_iff.mp hm
    intro e
    change coeff m (translate v P) ≠ 0 at hj
    rw [coeff_translate,e,map_zero] at hj
    contradiction
  obtain ⟨n,hn⟩ := support_nonempty.mpr h
  have hm' := monomial_le_degreeOf i (mem_support_of_mem_support_hasse hn)
  simpa only [Finsupp.add_apply] using (Nat.le_add_left (m i) (n i)).trans hm'

def axis (i j : Fin 2) : Fin 4 := finProdFinEquiv (i,j)
def axisInv (x : Fin 4) : Fin 2 × Fin 2 := finProdFinEquiv.symm x

@[simp] theorem axisInv_axis (i j : Fin 2) : axisInv (axis i j) = (i,j) :=
  finProdFinEquiv.symm_apply_apply _

@[simp] theorem axis_axisInv (x : Fin 4) : axis (axisInv x).1 (axisInv x).2 = x :=
  finProdFinEquiv.apply_symm_apply _

theorem axis_inj (i : Fin 2) : Function.Injective (axis i) :=
  fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

theorem axis_disjoint {i i' : Fin 2} (h : i ≠ i') (j j' : Fin 2) :
    axis i j ≠ axis i' j' :=
  fun e => h (congrArg Prod.fst (finProdFinEquiv.injective e))

theorem deg_axis {i i' : Fin 2} (h : i ≠ i') (j : Fin 2) (P : MvPolynomial (Fin 2) R) :
    degreeOf (axis i j) (rename (axis i') P) = 0 := by
  by_contra hh
  obtain ⟨j',_,hj'⟩ := Finset.mem_image.mp
    (vars_rename (axis i') P (mem_vars_iff_degreeOf_ne_zero.mpr hh))
  exact axis_disjoint h j j' hj'.symm

end Singmaster.Growing.Graph
