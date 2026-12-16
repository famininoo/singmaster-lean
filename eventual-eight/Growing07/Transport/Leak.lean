import OAI.NumberTheory.ABC.Transport.Matrix
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Splitting leakage after a common prefix

The prefix is shared across labels, so its discrepancy is paid for
only once as a codimension. Rank of the remainder is bounded separately
for each label. Works after arbitrary scalar reduction into a field.
-/
set_option autoImplicit false
noncomputable section

namespace Singmaster.Growing.Transport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
variable {D V B K I : Type} [Fintype D] [Fintype V] [Fintype B] [Field K]

/-- The precise common-domain conclusion of the leakage part of
`assembly.tex`. There is no extra factor counting labels in the bound. -/
def SplitLeak (r t : ℝ) (x : D → Matrix V B K)
    (z : I → D → Matrix V B K) (W : I → Matrix D D K) : Prop :=
  ∃ U : Submodule K ((D × B) → K),
    (Module.finrank K (((D × B) → K) ⧸ U):ℝ) ≤ r ∧
    ∀ i, ∃ E E' : Matrix (D × V) (D × B) K,
      discrepancy x (z i) (W i) = E + E' ∧ U ≤ LinearMap.ker E.mulVecLin ∧ LowRank t E'

theorem common_prefix {r t : ℝ} {x y : D → Matrix V B K}
    {z : I → D → Matrix V B K} {R : Matrix D D K} {S : I → Matrix D D K}
    (hR : LowRank r (discrepancy x y R))
    (hS : ∀ i, LowRank t (discrepancy y (z i) (S i))) :
    SplitLeak r t x z (fun i => S i * R) := by
  classical
  let P := discrepancy x y R
  refine ⟨LinearMap.ker P.mulVecLin, ?_, fun i => ?_⟩
  · rw [P.mulVecLin.quotKerEquivRange.finrank_eq]
    exact hR
  · refine ⟨(S i ⊗ₖ (1 : Matrix V V K)) * P,
      discrepancy y (z i) (S i) * (R ⊗ₖ (1 : Matrix B B K)),
      discrepancy_mul x y (z i) R (S i), ?_, (hS i).mul_right _⟩
    rw [mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _

theorem common_prefix_map {A : Type} [CommRing A] (f : A →+* K)
    {r t : ℝ} {x y : D → Matrix V B K}
    {z : I → D → Matrix V B K} {R : Matrix D D A} {S : I → Matrix D D A}
    (hR : LowRank r (discrepancy x y (R.map f)))
    (hS : ∀ i, LowRank t (discrepancy y (z i) ((S i).map f))) :
    SplitLeak r t x z (fun i => (S i * R).map f) := by
  simp only [Matrix.map_mul]
  exact common_prefix hR hS

theorem chain_leak {r t : ℝ} {x y z : D → Matrix V B K} {R S : Matrix D D K}
    (hR : LowRank r (discrepancy x y R)) (hS : LowRank t (discrepancy y z S)) :
    LowRank (r+t) (discrepancy x z (S*R)) := by
  classical
  rw [discrepancy_mul x y z R S]
  exact (hR.mul_left _).add (hS.mul_right _)

end Singmaster.Growing.Transport
