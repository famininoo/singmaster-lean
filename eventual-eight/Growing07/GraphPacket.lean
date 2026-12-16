import Growing07.GraphFrame
import Growing07.GraphJet

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
open scoped Classical Matrix
variable {σ τ K R : Type*} [CommRing K] [CommRing R] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {g h : G σ s (W p s K)}

theorem Deep.map (hh : Deep h) (f : K →+* R) : Deep (Graph.map (W.map f) h) := by
  refine ⟨fun i => map_mem_V f (hh.1 i),fun a => ?_⟩
  rw [map_poly,coeff_map_apply]
  exact map_mem_V f (hh.2 a)

variable [Fintype σ] [CharP K p]
variable (S : Finset (Slot σ s →₀ ℕ)) {d : ℝ}
local notation "B" => smallMonomials σ s p d

theorem point_of_increment (g : G σ s (W p s K)) (x : G σ s (W p s (MvPolynomial τ K))) :
    (fun i => aeval (get (normal x)) (point g i)) =
      get (normal (map (W.map C) g * x)) := by
  rw [aeval_point,algebraMap_eq,act,cell_get_of_short (short_normal x),normal_mul_normal]

/-- Full (not necessarily normal) increments with a lower weight bound
produce vectors of the original packet. -/
theorem jet_mem (g : G σ s (W p s K)) {w : τ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : G σ s (W p s (MvPolynomial τ K))} (hx : Small w x)
    (k : τ →₀ ℕ) (hk : weight w k ≤ d) :
    (fun v : ↥S => (aeval (get (normal (map (W.map C) g * x)))
      (monomial v.val (1:K))).coeff k) ∈ packetSpan S B g := by
  let y := get (normal x)
  let b : ↥B → K := fun i => (aeval y (monomial i.val (1:K))).coeff k
  refine ⟨b,?_⟩
  funext v
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply,dotProduct,←point_of_increment,
    ←aeval_bind₁,←aeval_eq_bind₁]
  have hy : ∀ i, Low w (smallWt p i) (y i) := (hx.normal hw).get
  refine Eq.trans ?_ (coeff_aeval_eq_sum_of_low y hy (aeval (point g) (monomial v.val (1:K)))
    B (fun _ h => mem_smallMonomials.mpr h) k hk).symm
  exact Finset.sum_attach B
    (fun m => (aeval (point g) (monomial v.val (1:K))).coeff m *
      (aeval y (monomial m (1:K))).coeff k)

theorem packetSpan_mul_deep_le (g : G σ s (W p s K)) (hh : Deep h) (d : ℝ) :
    packetSpan S (smallMonomials σ s p d) (g*h) ≤
      packetSpan S (smallMonomials σ s p d) g := by
  rw [packetSpan,Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let x : G σ s (W p s (MvPolynomial (Slot σ s) K)) := cell p X
  let a : G σ s (W p s (MvPolynomial (Slot σ s) K)) := map (W.map C) h
  have hx : Small (smallWt p) x := small_cell (fun _ => Low.X le_rfl)
  have hw : ∀ j : Slot σ s, 0 ≤ smallWt p j := fun _ => zero_le_one.trans (smallWt_one_le _)
  have ha : Deep a := hh.map C
  have he : get (normal (map (W.map C) g * (a*x*a⁻¹))) = point (g*h) := by
    rw [← mul_assoc, normal_mul_deep _ ha.inv, ← mul_assoc,point,map_mul]
    rfl
  have hm := jet_mem S g hw (hx.conjugate hw a) i.val (mem_smallMonomials.mp i.property)
  rw [he] at hm
  exact hm

theorem packetSpan_normal_eq (he : normal g = normal h) (d : ℝ) :
    packetSpan S (smallMonomials σ s p d) g =
      packetSpan S (smallMonomials σ s p d) h := by
  apply le_antisymm
  · simpa only [mul_inv_cancel_left] using
      (packetSpan_mul_deep_le S h (normal_eq_iff.mp he.symm) d)
  · simpa only [mul_inv_cancel_left] using
      (packetSpan_mul_deep_le S g (normal_eq_iff.mp he) d)

theorem frame_normal_eq (he : normal g = normal h) (hB : B ⊆ S) :
    frame S B g = frame S B h :=
  frame_eq_of_span hB (packetSpan_normal_eq S he d).le

end Singmaster.Growing.Graph
