import Growing07.GraphNormal
import Growing07.GraphWeights

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {w : τ → ℝ}

def Small (w : τ → ℝ) (g : G σ s (W p s (MvPolynomial τ K))) : Prop :=
  (∀ i, WLow w 1 (g.u i)) ∧ ∀ a, WLow w 1 (g.poly.coeff a)

theorem wLow_coeff_translate_sub (hw : ∀ i, 0 ≤ w i)
    (u : σ → W p s (MvPolynomial τ K)) (hu : ∀ i, WLow w 1 (u i))
    (F : MvPolynomial σ (W p s (MvPolynomial τ K))) (a : σ →₀ ℕ) :
    WLow w 1 ((translate u F - F).coeff a) := by
  classical
  let H := hasse a F - C (F.coeff a)
  have h0 : H.coeff 0 = 0 := by
    dsimp only [H]
    simp only [coeff_sub, coeff_C, ite_true]
    rw [← constantCoeff_eq, constantCoeff_hasse, sub_self]
  have he : (translate u F - F).coeff a = eval u H := by
    simp only [coeff_sub, coeff_translate]
    simp [H]
  rw [he, eval_eq]
  apply WLow.sum
  intro b hb
  have hn : b ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hb) h0
  have hP : WLow w (b.degree : ℝ) (∏ i ∈ b.support, u i ^ b i) := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact WLow.prod fun i _ => by simpa using (hu i).pow (b i)
  apply ((WLow.any hw : WLow w 0 (H.coeff b)).mul hP).mono
  rw [zero_add]
  have hpos : 0 < b.degree := Nat.pos_of_ne_zero (fun h => hn ((Finsupp.degree_eq_zero_iff _).mp h))
  exact_mod_cast hpos

theorem Small.mul (hw : ∀ i, 0 ≤ w i) {g h : G σ s (W p s (MvPolynomial τ K))}
    (hg : Small w g) (hh : Small w h) : Small w (g * h) := by
  refine ⟨fun i => (hg.1 i).add (hh.1 i), fun a => ?_⟩
  rw [mul_poly, coeff_add_apply]
  exact (wLow_coeff_translate_of_nonneg h.u g.poly hw hg.2 a).add (hh.2 a)

theorem Small.conjugate (hw : ∀ i, 0 ≤ w i) {g : G σ s (W p s (MvPolynomial τ K))}
    (hg : Small w g) (h : G σ s (W p s (MvPolynomial τ K))) : Small w (h*g*h⁻¹) := by
  constructor
  · intro i
    simpa only [mul_u, inv_u, add_right_comm h.u g.u (-h.u), add_neg_cancel, zero_add] using hg.1 i
  · intro a
    have he : (h*g*h⁻¹).poly =
        translate (-h.u) (translate g.u h.poly - h.poly) + translate (-h.u) g.poly := by
      simp only [mul_poly, inv_u, inv_poly, map_add, map_sub]
      abel
    rw [he, coeff_add_apply]
    exact (wLow_coeff_translate_of_nonneg (-h.u) _ hw
      (wLow_coeff_translate_sub hw g.u hg.1 h.poly) a).add
      (wLow_coeff_translate_of_nonneg (-h.u) g.poly hw hg.2 a)

theorem Small.normal (hw : ∀ i, 0 ≤ w i) {g : G σ s (W p s (MvPolynomial τ K))}
    (hg : Small w g) : Small w (normal g) := by
  constructor
  · intro i j
    rw [normal_u, slot_lo]
    split
    · exact hg.1 i j
    · exact Low.zero
  · intro a j
    rw [normal_poly, coeff_lowP, slot_lo]
    split
    · exact wLow_coeff_translate_of_nonneg (-upper g) g.poly hw hg.2 a j
    · exact Low.zero

end Singmaster.Growing.Graph
