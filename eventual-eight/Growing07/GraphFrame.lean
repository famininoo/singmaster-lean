import Growing07.GraphMixed
import Growing07.GraphCounts
import OAI.NumberTheory.ABC.Decoder.Packet
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Frames on the polynomial graph group. We use arbitrary finite sets S of
ambient monomials and T of test monomials. In contrast to a choice
of lifts for all matrices, two direct inverse identities suffice.
The common-projection terminology follows OpenAI/math, ABC/Decoder/PacketFrame.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
open scoped Classical Matrix
variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable (S T : Finset (Slot σ s →₀ ℕ))

def actionMat (g : G σ s (W p s K)) : Matrix (↥S) (↥T) K :=
  Matrix.of fun i j => (aeval (point g) (monomial i.val (1 : K))).coeff j.val

def tests (K : Type*) [CommRing K] : Matrix (↥T) (↥S) K :=
  Matrix.of fun b v => if b.val = v.val then 1 else 0

def frame (g : G σ s (W p s K)) : Matrix (↥S) (↥T) K :=
  actionMat S T g * (actionMat T T g)⁻¹

def packetSpan (g : G σ s (W p s K)) : Submodule K (↥S → K) :=
  (actionMat S T g).mulVecLin.range

variable {S T}
omit [Fintype σ] [NeZero s] [Fact p.Prime] in
theorem tests_mul {ι : Type*} (h : T ⊆ S) (M : Matrix (↥S) ι K) (b : ↥T) (i : ι) :
    (tests S T K * M) b i = M ⟨b.val, h b.property⟩ i := by
  classical
  have he (v : ↥S) : b.val = v.val ↔ (⟨b.val, h b.property⟩ : ↥S) = v :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  simp [Matrix.mul_apply, tests, he]

theorem tests_actionMat (h : T ⊆ S) (g : G σ s (W p s K)) :
    tests S T K * actionMat S T g = actionMat T T g := by
  ext b i
  rw [tests_mul h]
  rfl

variable [CharP K p]
theorem det_actionMat (T : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    (actionMat T T g).det = 1 :=
  det_translate g Subtype.val Subtype.val_injective

theorem tests_frame (h : T ⊆ S) (g : G σ s (W p s K)) :
    tests S T K * frame S T g = 1 := by
  rw [frame, ← Matrix.mul_assoc, tests_actionMat h, Matrix.mul_nonsing_inv]
  rw [det_actionMat]
  exact isUnit_one

theorem frame_actionMat (S T : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    frame S T g * actionMat T T g = actionMat S T g := by
  rw [frame, Matrix.mul_assoc, Matrix.nonsing_inv_mul, Matrix.mul_one]
  rw [det_actionMat]
  exact isUnit_one

theorem frame_range (S T : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    (frame S T g).mulVecLin.range = packetSpan S T g := by
  apply le_antisymm
  · rw [frame, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [packetSpan, ← frame_actionMat S T g, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

theorem frame_tests_mem {g : G σ s (W p s K)} (h : T ⊆ S)
    {u : ↥S → K} (hu : u ∈ packetSpan S T g) :
    (frame S T g) *ᵥ (tests S T K *ᵥ u) = u := by
  rw [← frame_range] at hu
  obtain ⟨b,rfl⟩ := hu
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec _ (tests _ _ _) _, tests_frame h,
    Matrix.one_mulVec]

theorem frame_eq_of_span {g h : G σ s (W p s K)} (hTS : T ⊆ S)
    (he : packetSpan S T g ≤ packetSpan S T h) : frame S T g = frame S T h := by
  apply Matrix.ext_of_mulVec_single
  intro b
  have hm := frame_tests_mem (g:=h) hTS (he (by
    rw [← frame_range]
    exact LinearMap.mem_range_self (frame S T g).mulVecLin (Pi.single b 1)))
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec _ (tests _ _ _) _, tests_frame hTS, Matrix.one_mulVec] at hm
  exact hm.symm

theorem finrank_packetSpan [Nontrivial K] (h : T ⊆ S) (g : G σ s (W p s K)) :
    Module.finrank K (packetSpan S T g) = T.card := by
  have hi : Function.Injective (frame S T g).mulVecLin := by
    intro x y he
    have := congrArg (tests S T K).mulVec he
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,tests_frame h,Matrix.one_mulVec]
      using this
  rw [←frame_range, LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_coe]

omit [CharP K p] in
theorem packetSpan_mono {T' : Finset (Slot σ s →₀ ℕ)} (h : T ⊆ T')
    (S : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    packetSpan S T g ≤ packetSpan S T' g := by
  rw [packetSpan, packetSpan, Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val,h i.property⟩,rfl⟩

theorem packetSpan_full (S : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    packetSpan S S g = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨(actionMat S S g)⁻¹ *ᵥ x,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv,Matrix.one_mulVec]
  rw [det_actionMat]
  exact isUnit_one

omit [Fintype σ] [CharP K p] [Fact p.Prime] in
theorem weight_small_le_large (m : Slot σ s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (largeWt p) m := by
  rw [weight_apply,weight_apply]
  exact Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (smallWt_le_largeWt p i) _

omit [CharP K p] [Fact p.Prime] in
theorem weight_large_le (m : Slot σ s →₀ ℕ) :
    weight (largeWt p) m ≤ s * weight (smallWt p) m := by
  simp only [weight_eq_sum,nsmul_eq_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left (largeWt_le p i) (by positivity)

theorem tests_subset {D d : ℝ} (h : s*d ≤ D) :
    smallMonomials σ s p d ⊆ largeMonomials σ s p D := by
  intro m hm
  exact mem_largeMonomials.mpr ((weight_large_le m).trans
    ((mul_le_mul_of_nonneg_left (mem_smallMonomials.mp hm) (Nat.cast_nonneg _)).trans h))

theorem packetSpan_unrestricted (D : ℝ) (g : G σ s (W p s K)) :
    packetSpan (largeMonomials σ s p D) (smallMonomials σ s p D) g = ⊤ := by
  apply top_unique
  rw [←packetSpan_full (largeMonomials σ s p D) g]
  exact packetSpan_mono (fun m hm => mem_smallMonomials.mpr
    ((weight_small_le_large m).trans (mem_largeMonomials.mp hm))) _ _

/-- The actual graph packet, with arbitrary real cutoffs. -/
def packet (ι : Type) [Fintype ι] (p s : ℕ) [Fact p.Prime] [NeZero s]
    (D d : ℝ) (hd : 0 ≤ d) (h : s*d ≤ D) :
    OAI.NumberTheory.ABC.Decoder.Packet (G ι s (W p s (ZMod p))) p where
  V := ↥(largeMonomials ι s p D)
  B := ↥(smallMonomials ι s p d)
  inhV := ⟨0, tests_subset h (mem_smallMonomials.mpr (by simpa using hd))⟩
  inhB := ⟨0, mem_smallMonomials.mpr (by simpa using hd)⟩
  π := tests _ _ _
  F := frame _ _
  left_inv g := tests_frame (tests_subset h) g

end Singmaster.Growing.Graph
