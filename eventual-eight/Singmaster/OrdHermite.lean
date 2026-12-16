import Singmaster.OrdSelectors
import Singmaster.WittNormalize

set_option autoImplicit false
noncomputable section
namespace Singmaster
open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Classical

/-- Select a label by its two axis coordinates and prescribe one ordinary
Taylor monomial at that label. At every other label the entire truncated
ordinary jet is zero. -/
theorem exists_ord_hermite_basis_term {α σ K : Type*} [Field K]
    (x : α → σ → K) (j : Fin 2 → σ)
    (hinj : Function.Injective (fun a i => x a (j i)))
    (S : Fin 2 → Finset K) (hS : ∀ a i, x a (j i) ∈ S i)
    (a : α) (J : ℕ) (m : σ →₀ ℕ) (hm : m.degree ≤ J) :
    ∃ f : MvPolynomial σ K,
      (∀ w : σ → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
        Deg w ((S 0).card*(J+1:ℕ)*w (j 0)+(S 1).card*(J+1:ℕ)*w (j 1)+(J:ℝ)) f) ∧
      ∀ (b : α) (k : σ →₀ ℕ), k.degree ≤ J →
        (translate (x b) f).coeff k =
          if b=a then (monomial m (1:K)).coeff k else 0 := by
  classical
  obtain ⟨Q,hQ,hjet⟩ := exists_ord_two_axis_selector x j hinj S hS a J
  let R := translate (-x a) (monomial m (1:K))
  have hR : R.totalDegree ≤ J :=
    (totalDegree_translate_le _ _).trans ((totalDegree_monomial_le m (1:K)).trans hm)
  refine ⟨Q*R, ?_, ?_⟩
  · intro w hw
    exact (hQ w (fun i => (hw i).1)).mul (deg_of_totalDegree_le hR (fun i => (hw i).2))
  · intro b k hk
    have hrefl : OrdJet (x b) J R R := fun _ _ => rfl
    have h := ((hjet b).mul hrefl) k hk
    rw [ordTranslate_eq_translate] at h
    by_cases hba : b = a
    · subst b
      have htrans : translate (x a) R = monomial m (1:K) := by
        dsimp [R]
        rw [translate_translate, add_neg_cancel, translate_zero]
        rfl
      simpa only [ite_true, one_mul, htrans] using h
    · simpa [hba, map_zero] using h

end Singmaster
