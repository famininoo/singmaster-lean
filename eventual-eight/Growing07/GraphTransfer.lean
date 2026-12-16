import Growing07.GraphCentral
import Growing07.GraphRead
import OAI.NumberTheory.ABC.Witt.Eval
import OAI.NumberTheory.ABC.Witt.WeightsSubst

/-!
Adapted in part from OpenAI/math ABC/Decoder/Transfer (Apache-2.0;
see OAI-LICENSE.txt). We work over actual Witt centers and compensate
for a fixed invertible scalar multiplying every central translation.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder MvPolynomial
variable {σ I K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [Fintype σ] [DecidableEq I]
local notation "Out" => MvPolynomial (I × Slot σ s) K
local notation "WC" => W p s (MvPolynomial (Slot σ s) K)

def combine (θ : I → WC) (i : I) : W p s Out := W.map (rename (Prod.mk i)) (θ i)

omit [NeZero s] [Fintype σ] in
theorem combine_deg (θ : I → WC) (hθ : ∀ i, WDeg (largeWt p) s (θ i))
    (f : WP I s K) (i : I) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channel p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channel])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channel, h])

omit [Fintype σ] [DecidableEq I] [NeZero s] in
theorem combine_subst (θ : I → WC)
    (c : I → Slot σ s → MvPolynomial (Slot σ s) K) (i : I) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]

omit [Fintype σ] [DecidableEq I] [NeZero s] in
theorem combine_shift (z : I → W p s K) (y : I → WC) (i : I) :
    combine (fun j => W.map C (z j) + y j) i =
      W.map (algebraMap K Out) (z i) + combine y i := by
  unfold combine
  rw [map_add]
  congr 1
  apply W.ext; intro r
  simp only [W.slot_map,rename_C,algebraMap_eq]

variable [CharP K p]
def shifted (c : W p s K) (g : I → G σ s (W p s K)) (z : I → W p s K) :
    I → G σ s (W p s K) := fun i => tau (c*z i) * g i

def transfer (u : W p s K) (g : I → G σ s (W p s K)) :
    WP I s K →ₐ[K] Out :=
  waeval (combine (fun i => centerMask u (g i)))

omit [DecidableEq I] in
theorem transfer_shift (u c : W p s K) (hu : u*c = 1) (g : I → G σ s (W p s K))
    (z : I → W p s K) (f : WP I s K) :
    inBlocks (fun i => point (shifted c g z i)) (transfer u g f) =
      waeval (combine (fun _ : I => centerInc σ u)) (shift z f) := by
  rw [transfer,algHom_waeval,waeval_shift]
  apply waeval_congr
  intro i
  rw [combine_subst]
  simp only [shifted,aeval_centerMask u c hu]
  exact combine_shift _ _ _

theorem transfer_residual (u c : W p s K) (hu : u*c = 1) (g : I → G σ s (W p s K))
    (z : I → W p s K) (f : WP I s K) {r d : ℝ}
    (hd : ∀ i : I, Deg (fun x => if x.1 = i then wt p x else 0) d f)
    (hf : Jet z r f 0) :
    Residual (shifted c g z) (s*d) r (transfer u g f) := by
  refine ⟨fun i => combine_deg _ (fun j => deg_centerMask u (g j)) f i (hd i),?_⟩
  rw [transfer_shift u c hu]
  rw [Jet,sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i,j⟩
  simp only [combine,W.slot_map]
  have h := low_centerInc (σ:=σ) u j
  rw [one_mul] at h
  exact h.rename (fun _ => le_rfl)

end Singmaster.Growing.Graph
