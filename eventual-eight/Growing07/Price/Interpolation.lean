import Growing07.Price.Taylor
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simultaneous interpolation on a common monomial support

We select an exponential Vandermonde basis on the support itself, not
a product grid. Consequently there is no loss for disconnected or
non-downward-closed support. All Hasse rows use the same nodes.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open MvPolynomial
open scoped Classical

variable {K σ : Type} [Field K] [Infinite K]

def evalMono (S : Finset (σ →₀ ℕ)) (z : σ → K) (i : S) : K :=
  eval z (monomial i.val 1)

private lemma evalMono_span (S : Finset (σ →₀ ℕ)) (u : S → K) :
    u ∈ Submodule.span K (Set.range (evalMono (K := K) S)) := by
  by_contra hu
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hlin (w : S → K) : φ w = ∑ i : S, φ (Pi.single i 1) * w i := by
    have hw : w = ∑ i : S, w i • Pi.single i (1 : K) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hw,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])
  let P : MvPolynomial σ K := ∑ i : S, monomial i.val (φ (Pi.single i 1))
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro z
    have h : φ (evalMono S z) = 0 := by
      rw [← Submodule.mem_bot K,←hker]
      exact Submodule.mem_map.mpr ⟨_,Submodule.subset_span ⟨z,rfl⟩,rfl⟩
    rw [hlin] at h
    simpa [P,evalMono,eval_monomial] using h
  have hp (i : S) : φ (Pi.single i 1) = 0 := by
    have he := congrArg (coeff i.val) hP
    simp [P,coeff_sum_apply,coeff_monomial] at he
    exact he
  exact hφ (by rw [hlin]; simp [hp])

/-- Common nodes for every supported polynomial, center and order. -/
theorem interpolation (K : Type) [Field K] [Infinite K] (S : Finset (σ →₀ ℕ)) :
    ∃ (J : Type) (_ : Fintype J) (node : J → σ → K)
      (c : (σ → K) → (σ →₀ ℕ) → J → K), Fintype.card J ≤ S.card ∧
      ∀ z h (P : MvPolynomial σ K), P.support ⊆ S →
       (translate z P).coeff h = ∑ j, c z h j * eval (node j) P := by
  obtain ⟨J,node,_,hspan,hli⟩ := exists_linearIndependent' K (evalMono (K := K) S)
  have := hli.finite
  let := Fintype.ofFinite J
  have hcard : Fintype.card J ≤ S.card := by
    simpa [Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
  have hall (z : σ → K) (h : σ →₀ ℕ) :
      ∃ c : J → K, ∀ i : S, (translate z (monomial i.val 1)).coeff h =
        ∑ j, c j * eval (node j) (monomial i.val 1) := by
    let f := fun i : S => (translate z (monomial i.val 1)).coeff h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan.symm ▸ evalMono_span S f)
    exact ⟨c,fun i => by simpa [evalMono,f,Finset.sum_apply] using congrFun hc.symm i⟩
  choose c hc using hall
  refine ⟨J,inferInstance,node,c,hcard,?_⟩
  intro z h P hP
  have he : P = ∑ i : S, monomial i.val (P.coeff i.val) := by
    rw [Finset.sum_coe_sort S (fun i => monomial i (P.coeff i))]
    exact P.as_sum.trans (Finset.sum_subset hP (fun i _ hi =>
      by simp [notMem_support_iff.mp hi]))
  rw [he,map_sum,coeff_sum_apply]
  simp_rw [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j (i : S) => c z h j *
    eval (node j) (monomial i.val (P.coeff i.val)))]
  apply Finset.sum_congr rfl
  intro i _
  have he' : monomial i.val (P.coeff i.val) =
      C (P.coeff i.val) * (monomial i.val 1 : MvPolynomial σ K) := by
    rw [C_mul_monomial,mul_one]
  simp_rw [he',map_mul,translate_C,coeff_C_mul_apply,hc z h i,eval_C,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Singmaster.Growing.Price
