import Growing07.GraphLift
import OAI.NumberTheory.ABC.Decoder.Inflate

/-!
Adapted from OpenAI/math ABC/Decoder/JetDecode (Apache-2.0;
see OAI-LICENSE.txt). The input here is the graph action over full
Witt lifts. The four cutoffs may be specified independently.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open MvPolynomial Finsupp OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Matrix Kronecker
variable {σ I K : Type*} [CommRing K] {p s : ℕ}
variable [Fintype I] [DecidableEq I] [Fintype σ] [NeZero s] [Fact p.Prime]
variable {D d e r β : ℝ}

def channel (p : ℕ) (i : I) (x : I × Slot σ s) : ℝ :=
  if x.1 = i then largeWt p x.2 else 0

omit [Fintype σ] [NeZero s] [Fact p.Prime] in
theorem weight_channel (i : I) (m : (I × Slot σ s) →₀ ℕ) :
    weight (channel p i) m = weight (largeWt p) (m.curry i) := by
  rw [weight_eq_sum_curry,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channel]
  · intro j _ hj
    simp [channel,hj,weight_apply]

abbrev Ambient (σ : Type*) [Fintype σ] (s p : ℕ) [NeZero s] [Fact p.Prime] (D : ℝ) :=
  ↥(largeMonomials σ s p D)
abbrev Aperture (σ : Type*) [Fintype σ] (s p : ℕ) [Fact p.Prime] (d : ℝ) :=
  ↥(smallMonomials σ s p d)

local notation "V₀" => Ambient σ s p D
local notation "B₀" => Aperture σ s p d
local notation "S" => largeMonomials σ s p D
local notation "B" => smallMonomials σ s p d

def embed (h : s*d ≤ D) (b : B₀) : V₀ := ⟨b.val,tests_subset h b.property⟩

theorem test_degree (h : s*d ≤ D) (b : I → B₀) (i : I) :
    Deg (channel p i) (s*d) (testMonomial (k:=K) Subtype.val (embed h) b) := by
  apply Deg.monomial
  rw [weight_channel,joint,curry_joinAddEquiv]
  exact (weight_large_le (b i).val).trans
    (mul_le_mul_of_nonneg_left (mem_smallMonomials.mp (b i).property) (Nat.cast_nonneg _))

theorem support_test (h : s*d ≤ D) (he : s*d + e ≤ D) (b : I → B₀)
    {f : MvPolynomial (I × Slot σ s) K} (hf : ∀ i, Deg (channel p i) e f) :
    ∀ m ∈ (testMonomial Subtype.val (embed h) b * f).support,
      m ∈ Set.range (joint (Subtype.val : V₀ → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i,mem_largeMonomials.mpr ?_⟩,joinAddEquiv_curry _⟩
  rw [←weight_channel i m]
  exact ((test_degree h b i).mul (hf i) m hm).trans he

theorem joint_bound (hd : 0 ≤ d) (hD : 0 ≤ D)
    (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I) (v : I → V₀)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ d) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (d+β*D)*Fintype.card I := by
  rw [joint,weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (d + if j ∈ J then D else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · exact (weight_small_le_large (v j).val).trans
          ((mem_largeMonomials.mp (v j).property).trans (le_add_of_nonneg_left hd))
      · rw [add_zero]; exact hv j ‹_›
    _ = Fintype.card I * d + J.card * D := by simp [Finset.sum_add_distrib]
    _ ≤ Fintype.card I * d + β * Fintype.card I * D := by gcongr
    _ = _ := by ring

def Residual (g : I → G σ s (W p s K)) (e r : ℝ)
    (f : MvPolynomial (I × Slot σ s) K) : Prop :=
  (∀ i, Deg (channel p i) e f) ∧
  High (fun x => smallWt p x.2) r (inBlocks (fun i => point (g i)) f)

variable [CharP K p] {Row Col : Type*} [Fintype Row]

set_option maxHeartbeats 400000 in
theorem read_jets (hd : 0 ≤ d) (h : s*d ≤ D) (he : s*d + e ≤ D)
    (hr : (d+β*D)*Fintype.card I ≤ r)
    (g : I → G σ s (W p s K)) (F : Matrix Col Row (MvPolynomial (I × Slot σ s) K))
    (U : Matrix Row Col K) (target : Matrix Col Col K)
    (P : I → Matrix V₀ B₀ K)
    (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I)
    (hP : ∀ i ∉ J, P i = frame S B (g i))
    (hf : ∀ a b, Residual g e r ((F * U.map (C (σ:=I × Slot σ s))) a b - C (target a b))) :
    inflate (Subtype.val : V₀ → Slot σ s →₀ ℕ) (embed (σ:=σ) (p:=p) h) F * (piKronecker P ⊗ₖ U) =
      piKronecker (fun i => tests S B K * P i) ⊗ₖ target := by
  choose Q hQ hz using fun i => lift_frame (g i) (tests_subset h) (P i)
  refine inflate_correct (addr := (Subtype.val : V₀ → Slot σ s →₀ ℕ)) Subtype.val_injective (embed (σ:=σ) (p:=p) h) (tests S B K) (tests_apply (tests_subset h))
    (fun i => point (g i)) F U target P Q hQ ?_
  intro b a a'
  refine ⟨support_test h he b (hf a a').1,?_⟩
  intro v c hn
  rw [piKronecker_apply] at hn
  rw [map_mul]
  apply ((hf a a').2.mul_left (fun x => zero_le_one.trans (smallWt_one_le _))).coeff_eq_zero
  refine (joint_bound hd ((mul_nonneg (Nat.cast_nonneg _) hd).trans h) J hJ v ?_).trans hr
  intro j hj
  exact mem_smallMonomials.mp (by
    by_contra hv
    exact hn (Finset.prod_eq_zero (Finset.mem_univ j) (hz j (hP j hj) (v j) hv (c j))))

end Singmaster.Growing.Graph
