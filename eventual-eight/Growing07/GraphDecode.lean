import Growing07.GraphTransfer

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Matrix Kronecker
variable {σ I K Row Col : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [Fintype σ] [DecidableEq I] [Fintype I] [Fintype Row] [CharP K p]
variable {D d e r β : ℝ}
local notation "Out" => MvPolynomial (I × Slot σ s) K
local notation "V₀" => Ambient σ s p D
local notation "B₀" => Aperture σ s p d
local notation "S" => largeMonomials σ s p D
local notation "B" => smallMonomials σ s p d

def OneChannel (e : ℝ) (M : Matrix Col Row (WP I s K)) : Prop :=
  ∀ a b i, Deg (fun x => if x.1 = i then wt p x else 0) e (M a b)

def Evaluates (M : Matrix Col Row (WP I s K)) (z : I → W p s K) (r : ℝ)
    (U : Matrix Row Col K) (Y : Matrix Col Col K) : Prop :=
  ∀ a b, Jet z r (∑ j, M a j * C (U j b)) (C (Y a b))

omit [Fintype I] in
theorem transfer_evaluates (u c : W p s K) (hu : u*c = 1)
    (g : I → G σ s (W p s K)) (z : I → W p s K)
    {M : Matrix Col Row (WP I s K)} (he : 0 ≤ e) (hM : OneChannel (p:=p) e M)
    {U : Matrix Row Col K} {Y : Matrix Col Col K} (hz : Evaluates M z r U Y)
    (a b : Col) :
    Residual (shifted c g z) (s*e) r
      ((M.map (transfer u g) * U.map (C (σ:=I × Slot σ s))) a b - C (Y a b)) := by
  let f := (∑ j, M a j * C (U j b)) - C (Y a b)
  have hh : Jet z r f 0 := by rw [Jet,sub_zero]; exact hz a b
  have hd (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) e f := by
    apply Deg.sub _ (Deg.C he)
    apply Deg.sum
    intro j _
    rw [mul_comm]
    exact (hM a j i).C_mul _
  have ht := transfer_residual u c hu g z f hd hh
  simpa only [f,map_sub,map_sum,map_mul,algHom_C,algebraMap_eq,Matrix.mul_apply,
    Matrix.map_apply] using ht

abbrev Dec (σ I K Row Col : Type*) [Fintype σ] [Fintype I] (p s : ℕ)
    [Fact p.Prime] [NeZero s] (D d : ℝ) :=
  Matrix ((I → Aperture σ s p d) × Col) ((I → Ambient σ s p D) × Row) K

def decoder (h : s*d ≤ D) (u : W p s K) (g : I → G σ s (W p s K))
    (M : Matrix Col Row (WP I s K)) : Dec σ I K Row Col p s D d :=
  inflate (Subtype.val : V₀ → Slot σ s →₀ ℕ) (embed (σ:=σ) (p:=p) h)
    (M.map (transfer u g))

theorem decoder_spec (u c : W p s K) (hu : u*c = 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : s*d ≤ D) (hDE : s*d + s*e ≤ D) (hr : (d+β*D)*Fintype.card I ≤ r)
    (g : I → G σ s (W p s K)) (z : I → W p s K)
    {M : Matrix Col Row (WP I s K)} (hM : OneChannel (p:=p) e M)
    {U : Matrix Row Col K} {Y : Matrix Col Col K} (hz : Evaluates M z r U Y)
    (P : I → Matrix V₀ B₀ K) (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I)
    (hP : ∀ i ∉ J, P i = frame S B (shifted c g z i)) :
    decoder h u g M * (piKronecker P ⊗ₖ U) =
      piKronecker (fun i => tests S B K * P i) ⊗ₖ Y :=
  read_jets hd h hDE hr (shifted c g z) _ _ _ _ J hJ hP
    (transfer_evaluates u c hu g z he hM hz)

end Singmaster.Growing.Graph
