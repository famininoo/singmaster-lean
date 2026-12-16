import Growing07.GraphDecode

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Matrix Kronecker
variable {σ I K V B Row Col : Type*} [CommRing K] [Fintype I] [DecidableEq I]

/-- Product of channel vectors, with an extra ordinary probe leg. -/
def wired (v : I → V → K) (x : Row → K) : (I → V) × Row → K :=
  fun i => (∏ j, v j (i.1 j)) * x i.2

omit [DecidableEq I] in
theorem wired_col (P : I → Matrix V B K) (y : I → B) (U : Matrix Row Col K) (c : Col) :
    (piKronecker P ⊗ₖ U).col (y,c) = wired (fun i => (P i).col (y i)) (U.col c) := by
  ext ⟨i,j⟩
  simp only [Matrix.col_apply, Matrix.kronecker_apply,piKronecker_apply,wired]

theorem wired_mul [Fintype B] [Fintype Col] (P : I → Matrix V B K)
    (y : I → B → K) (U : Matrix Row Col K) (z : Col → K) :
    (piKronecker P ⊗ₖ U) *ᵥ wired y z =
      wired (fun i => P i *ᵥ y i) (U *ᵥ z) := by
  let T := fun i => Matrix.replicateCol Unit (y i)
  let X := Matrix.replicateCol Unit z
  have h : wired y z = (piKronecker T ⊗ₖ X).col (fun _ => (),()) :=
    (wired_col T _ X _).symm
  rw [h]
  change ((piKronecker P ⊗ₖ U) * (piKronecker T ⊗ₖ X)).col (fun _ => (),()) = _
  rw [←Matrix.mul_kronecker_mul,←piKronecker_mul,wired_col]
  rfl

variable {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ] [CharP K p]
variable {D d e r β : ℝ}
local notation "V₀" => Ambient σ s p D
local notation "B₀" => Aperture σ s p d
local notation "S" => largeMonomials σ s p D
local notation "T" => smallMonomials σ s p d

omit [CharP K p] [DecidableEq I] [Fintype I] in
theorem channels_factor (hd : 0 ≤ d) (g : I → G σ s (W p s K))
    (J : Finset I) (v : I → V₀ → K)
    (hv : ∀ i ∉ J, v i ∈ (frame S T (g i)).mulVecLin.range) :
    ∃ P : I → Matrix V₀ B₀ K, ∃ y : I → B₀ → K, (∀ i ∉ J, P i = frame S T (g i)) ∧
      (∀ i, P i *ᵥ y i = v i) := by
  classical
  have he (i : I) : ∃ P : Matrix V₀ B₀ K, ∃ y : B₀ → K,
      (i ∉ J → P = frame S T (g i)) ∧ P *ᵥ y = v i := by
    by_cases hi : i ∈ J
    · let j : B₀ := ⟨0,mem_smallMonomials.mpr (by simpa using hd)⟩
      refine ⟨Matrix.replicateCol _ (v i),Pi.single j 1, fun h => (h hi).elim,?_⟩
      rw [Matrix.mulVec_single_one]
      rfl
    · obtain ⟨y,hy⟩ := hv i hi
      exact ⟨_, y,fun _ => rfl,hy⟩
  choose P y hy using he
  exact ⟨P,y,fun i => (hy i).1,fun i => (hy i).2⟩

variable [Fintype Row] [Fintype Col]
theorem decoder_vector (u c : W p s K) (hu : u*c = 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : s*d ≤ D) (hDE : s*d + s*e ≤ D) (hr : (d+β*D)*Fintype.card I ≤ r)
    (g : I → G σ s (W p s K)) (z : I → W p s K)
    {M : Matrix Col Row (WP I s K)} (hM : OneChannel (p:=p) e M)
    {x : Row → K} {t : Col → K}
    (hz : ∀ a, Jet z r (∑ j, M a j * C (x j)) (C (t a)))
    (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I)
    (v : I → V₀ → K) (hv : ∀ i ∉ J, v i ∈ (frame S T (shifted c g z i)).mulVecLin.range) :
    decoder h u g M *ᵥ wired v x = wired (fun i => tests S T K *ᵥ v i) t := by
  obtain ⟨P,y,hP,hy⟩ := channels_factor hd (shifted c g z) J v hv
  let U := Matrix.replicateCol Col x
  let Y := Matrix.replicateCol Col t
  have ht : Evaluates M z r U Y := fun a _ => hz a
  have hm := decoder_spec u c hu hd he h hDE hr g z hM ht P J hJ hP
  funext b
  let a : Col → K := Pi.single b.2 (1:K)
  have hU : U *ᵥ a = x := by rw [show a = Pi.single b.2 1 from rfl, Matrix.mulVec_single_one]; rfl
  have hY : Y *ᵥ a = t := by rw [show a = Pi.single b.2 1 from rfl, Matrix.mulVec_single_one]; rfl
  have hsum := congrArg (fun Z => Z *ᵥ wired y a) hm
  rw [← Matrix.mulVec_mulVec, wired_mul,wired_mul,hU,hY] at hsum
  simp only [← Matrix.mulVec_mulVec,hy] at hsum
  exact congrFun hsum b

end Singmaster.Growing.Graph
