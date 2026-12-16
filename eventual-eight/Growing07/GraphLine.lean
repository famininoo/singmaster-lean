import Growing07.GraphCartier
import Growing07.Transport.Words

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Singmaster.Growing.Transport
open scoped Classical
variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [DecidableEq σ]
variable {w : τ → ℝ}

theorem graded_line (d : Direction σ s) {t : W p s (MvPolynomial τ K)}
    (ht : WDeg w 1 t) : Graded w (line d t) := by
  cases d with
  | inl i =>
    refine ⟨fun j => ?_,fun a => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [line] using ht
      · simp [line,h]
    · simp [line]
  | inr a =>
    refine ⟨fun i => ?_,fun b => ?_⟩
    · simp [line]
    · simp only [line,coeff_monomial]
      split
      next h =>
        subst b
        have ha : s-a.val.degree = 1 := by have := a.property; omega
        simpa only [ha,Nat.cast_one] using ht
      · exact WDeg.zero

theorem small_line (d : Direction σ s) {t : W p s (MvPolynomial τ K)}
    (ht : WLow w 1 t) : Small w (line d t) := by
  cases d with
  | inl i =>
    refine ⟨fun j => ?_,fun a => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [line] using ht
      · simp [line,h]
    · simp [line]
  | inr a =>
    refine ⟨fun i => ?_,fun b => ?_⟩
    · simp [line]
    · simp only [line,coeff_monomial]
      split
      · exact ht
      · exact WLow.zero

theorem deep_line (d : Direction σ s) {t : W p s K} (ht : W.base t = 0) :
    Deep (line d t) := by
  have hv : t ∈ V p s K 1 := by
    apply mem_V.mpr
    intro j hj
    have he : j = 0 := Fin.ext (by show j.val = 0;omega)
    rw [he,←W.base_apply,ht]
  cases d with
  | inl i =>
    refine ⟨fun j => ?_,fun a => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [line] using hv
      · simp [line,h]
    · simp [line]
  | inr a =>
    refine ⟨fun i => ?_,fun b => ?_⟩
    · simp [line]
    · simp only [line,coeff_monomial]
      split
      next h =>
        subst b
        have ha : s-a.val.degree = 1 := by have := a.property; omega
        simpa only [ha] using hv
      · exact Ideal.zero_mem _

variable [CharP K p]

theorem normal_line_eq (d : Direction σ s) {t u : W p s K} (he : W.base t = W.base u) :
    normal (line d t) = normal (line d u) := by
  rw [normal_eq_iff,←line_neg,←line_add]
  apply deep_line
  rw [map_add,map_neg,he,neg_add_cancel]

def linePath [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP K p] (d : Direction σ s) :
    Path 1 (fun x : K => line d (W.teich (p:=p) x)) where
  poly := line d (W.teich (X none))
  grade := graded_line _ (WDeg.teich (Deg.X (by simp [axisWt])))
  eval x := by
    rw [map_line,map_line,W.map_teich,W.map_teich]
    have he : evalAt (σ:=σ) (s:=s) x (X none) = C x :=
      aeval_X (fun i => Option.elim i (C x) X) none
    rw [he]
  shift x := by
    refine ⟨line d (W.teich (X none)),small_line _ (WLow.teich (Low.X le_rfl)),?_⟩
    rw [map_line,map_line,W.map_teich,W.map_teich,←line_add]
    apply normal_line_eq
    have he : around (σ:=σ) (s:=s) x (X none) = C x + X none :=
      aeval_X (fun i => Option.elim i (C x + X none) (fun j => X (some j))) none
    rw [map_add,W.base_teich,W.base_teich,W.base_teich,he]

end Singmaster.Growing.Graph
