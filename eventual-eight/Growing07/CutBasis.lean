import Growing07.CutBoard

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]

/-- Decompose only the variable side of a cut.
The two selected factors *share* the same exponent. -/
theorem jet_pair {S : Finset (Ord σ)} (z : σ → K) (h : Ord σ) (P : Poly σ K)
    {Q : Poly σ K} (hq : Q.support ⊆ S) :
    jet z h (P * Q) = ∑ a ∈ S, jet z h (P * monomial a 1) * Q.coeff a := by
  rw [jet_mul]
  simp_rw [fun ab : Ord σ × Ord σ => jet_linear z ab.2 hq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [jet_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros;ring

variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def basis (a : Ord σ) (d : I → A) (u : I → V → K) (l : J) (o : (I → B) × O) : K :=
  (P.read d *ᵥ wired u (fun r => (P.back (l,r)).coeff a)) o

def coeff (t : T) (h : Ord σ) (j k : J) (a : Ord σ) : K :=
  jet (P.z t) h (P.front (j,k) * monomial a 1)

theorem run_basis {S : Finset (Ord σ)} (hs : ∀ j, (P.back j).support ⊆ S)
    (t : T) (h : Ord σ) (d : I → A) (u : I → V → K) (j k l : J) (o : (I → B) × O) :
    P.run t h d u j k l o = ∑ a ∈ S, P.coeff t h j k a * P.basis a d u l o := by
  have he (r : R) : P.packet t h j k l r =
      ∑ a ∈ S, P.coeff t h j k a * (P.back (l,r)).coeff a := by
    unfold coeff
    rw [← jet_pair _ _ _ (hs (l,r))]
    simp only [packet,front,back,mul_assoc]
  simp only [run,basis,mulVec,dotProduct,wired,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intros;ring

def atom (a : Ord σ) (d : I → A) (v : I → V) (l : J) (o : (I → B) × O) : K :=
  ∑ r : R, P.read d o (v,r) * (P.back (l,r)).coeff a

theorem basis_atom (a : Ord σ) (d : I → A) (u : I → V → K) (l : J) (o : (I → B) × O) :
    P.basis a d u l o = ∑ v : I → V, (∏ i, u i (v i)) * P.atom a d v l o := by
  simp only [basis,atom,mulVec,dotProduct,wired,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem basis_smul (a : Ord σ) (d : I → A) (u : I → V → K) (l : J) (o : (I → B) × O)
    (f : I → K) :
    P.basis a d (fun i v => f i * u i v) l o = (∏ i, f i) * P.basis a d u l o := by
  simp only [basis_atom,Finset.prod_mul_distrib,Finset.mul_sum,mul_assoc]

end Board
end Singmaster.Growing.Cuts
