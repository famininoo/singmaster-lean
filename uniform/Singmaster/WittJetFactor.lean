import Singmaster.WittBox
import OAI.NumberTheory.ABC.Witt.AxisPowers
import OAI.NumberTheory.ABC.Witt.JetBasic

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s K} {b : ℕ} {i : σ}
variable {S : Set (σ → W p s K)}

/-- One bounded polynomial quotient works simultaneously at every specified center. -/
def JetFactor (S : Set (σ → W p s K)) (m : σ → ℕ) (i : σ) (b : ℕ)
    (r d : ℝ) (f : WP σ s K) : Prop :=
  ∃ L, WBox p m d L ∧ ∀ z ∈ S, Jet z r f (X (i,(0:Fin s))^b * L)

namespace JetFactor

theorem mono (hf : JetFactor S m i b r d f) (he : d ≤ e) (ht : t ≤ r) :
    JetFactor S m i b t e f := by
  obtain ⟨L,hL,hj⟩ := hf
  exact ⟨L,hL.mono he,fun z hz => (hj z hz).mono ht⟩

theorem congr (hf : JetFactor S m i b r d f) (hg : ∀ z ∈ S, Jet z r g f) :
    JetFactor S m i b r d g := by
  obtain ⟨L,hL,hj⟩ := hf
  exact ⟨L,hL,fun z hz => (hg z hz).trans (hj z hz)⟩

theorem zero : JetFactor S m i b r d 0 :=
  ⟨0,WBox.zero,fun _ _ => Jet.of_eq (mul_zero _).symm⟩

theorem add (hf : JetFactor S m i b r d f) (hg : JetFactor S m i b r d g) :
    JetFactor S m i b r d (f+g) := by
  obtain ⟨L,hL,hj⟩ := hf
  obtain ⟨M,hM,hk⟩ := hg
  exact ⟨L+M,hL.add hM,fun z hz => by rw [mul_add]; exact (hj z hz).add (hk z hz)⟩

theorem sum {ι : Type*} {u : Finset ι} {F : ι → WP σ s K}
    (hF : ∀ j ∈ u, JetFactor S m i b r d (F j)) :
    JetFactor S m i b r d (∑ j ∈ u, F j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact add (hF _ (Finset.mem_insert_self _ _)) (ih (fun a ha => hF _ (Finset.mem_insert_of_mem ha)))

theorem mul_left (hf : JetFactor S m i b r d f) (hg : WBox p m e g) :
    JetFactor S m i b r (e+d) (g*f) := by
  obtain ⟨L,hL,hj⟩ := hf
  exact ⟨g*L,hg.mul hL,fun z hz => by rw [mul_left_comm]; exact (hj z hz).mul_left _⟩

theorem mul_right (hf : JetFactor S m i b r d f) (hg : WBox p m e g) :
    JetFactor S m i b r (d+e) (f*g) := by
  rw [mul_comm,add_comm]
  exact hf.mul_left hg

theorem of_low (hf : WBox p m d f)
    (hl : Low (Pi.single (i,(0:Fin s)) 1) (b:ℝ) f) :
    JetFactor S m i b r d f := by
  let v : Unit → σ × Fin s := fun _ => (i,0)
  let B : Unit → ℕ := fun _ => b
  have he : (∏ j, X (v j) ^ B j) * divAxes f v B = f := by
    apply prod_mul_divAxes (fun _ _ _ => Subsingleton.elim _ _)
    intro a ha j
    have h := hl a ha
    dsimp only at h
    rw [Finsupp.weight_single_index, nsmul_eq_mul, mul_one] at h
    exact Nat.cast_le.mp h
  refine ⟨divAxes f v B, ⟨?_,?_⟩, fun z _ => Jet.of_eq ?_⟩
  · exact (hf.en.divAxes v B).mono (sub_le_self _
      (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _)))
  · intro k
    exact ((hf.axis k).divAxes v B).mono (sub_le_self _
      (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (wAxis_nonneg _ _)))
  · simpa only [Fintype.prod_unique] using he.symm

end JetFactor
end Singmaster
