import Growing07.GraphNormal
import Growing07.GraphWeights

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R S : Type*} {p s : ℕ} [Fact p.Prime] [CommRing R] [CommRing S]
variable {g h l : G σ s (W p s R)}
variable {τ K : Type*} [CommRing K] {w : τ → ℝ}
variable {x y : G σ s (W p s (MvPolynomial τ K))}

/-- Each step-a coordinate is a Witt expression with normalized
weighted degree at most a. -/
def Graded (w : τ → ℝ) (x : G σ s (W p s (MvPolynomial τ K))) : Prop :=
  (∀ i, WDeg w 1 (x.u i)) ∧
    ∀ a, WDeg w (↑(s-a.degree):ℝ) (x.poly.coeff a)

omit [Fact p.Prime] in
theorem deg_lo {x : W p s (MvPolynomial τ K)} {d : ℝ} (n : ℕ) (hx : WDeg w d x) :
    WDeg w d (lo n x) := by
  intro j
  rw [slot_lo]
  split
  · exact hx j
  · exact Deg.zero

omit [Fact p.Prime] in
theorem deg_hi {x : W p s (MvPolynomial τ K)} {d : ℝ} (n : ℕ) (hx : WDeg w d x) :
    WDeg w d (hi n x) := by
  intro j
  rw [slot_hi]
  split
  · exact Deg.zero
  · exact hx j

theorem Graded.mul (hx : Graded w x) (hy : Graded w y) : Graded w (x*y) := by
  refine ⟨fun i => (hx.1 i).add (hy.1 i),?_⟩
  intro a
  rw [mul_poly,coeff_add_apply]
  exact (wDeg_coeff_translate _ _ hy.1 x.degree_lt hx.2 a).add (hy.2 a)

theorem Graded.inv (hx : Graded w x) : Graded w x⁻¹ := by
  refine ⟨fun i => (hx.1 i).neg,?_⟩
  intro a
  rw [inv_poly,coeff_neg_apply]
  exact (wDeg_coeff_translate (-x.u) _ (fun i => (hx.1 i).neg) x.degree_lt hx.2 a).neg

theorem Graded.normal (hx : Graded w x) : Graded w (normal x) := by
  refine ⟨fun i => deg_lo _ (hx.1 i),?_⟩
  intro a
  rw [normal_poly,coeff_lowP]
  exact deg_lo _ (wDeg_coeff_translate (-upper x) _ (fun i => (deg_hi _ (hx.1 i)).neg)
    x.degree_lt hx.2 a)

variable [NeZero s]
theorem Graded.constant (g : G σ s (W p s K)) :
    Graded w (map (W.map C) g) := by
  refine ⟨fun _ => WDeg.map_C.mono zero_le_one,?_⟩
  intro a
  rw [map_poly,coeff_map_apply]
  exact WDeg.map_C.mono (by positivity)

theorem Graded.tau {d : W p s (MvPolynomial τ K)} (hd : WDeg w s d) :
    Graded w (tau (σ:=σ) d) := by
  classical
  refine ⟨fun _ => WDeg.zero,?_⟩
  intro a
  rw [tau_poly,coeff_C_apply]
  split
  next h =>
    subst a
    simpa using hd
  · exact WDeg.zero

end Singmaster.Growing.Graph
