import Growing07.GraphVector
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)


variable {K σ X Y J : Type} [Field K]

abbrev Poly (σ K : Type) [Field K] := MvPolynomial σ K
abbrev Ord (σ : Type) := σ →₀ ℕ

def jet (z : σ → K) (h : Ord σ) (P : Poly σ K) : K := (translate z P).coeff h

theorem jet_mul (z : σ → K) (h : Ord σ) (P Q : Poly σ K) :
    jet z h (P*Q) =
      ∑ ab ∈ Finset.antidiagonal h, jet z ab.1 P * jet z ab.2 Q := by
  simp only [jet,map_mul,coeff_mul]

omit [Field K] in
theorem antidiag_le {h : Ord σ} {ab : Ord σ × Ord σ} (e : ab ∈ Finset.antidiagonal h) :
    ab.1 ≤ h ∧ ab.2 ≤ h := by
  rw [← Finset.mem_antidiagonal.mp e]
  exact ⟨le_add_of_nonneg_right zero_le,le_add_of_nonneg_left zero_le⟩

theorem jet_linear {S : Finset (Ord σ)} (z : σ → K) (h : Ord σ) {P : Poly σ K}
    (hP : P.support ⊆ S) :
    jet z h P = ∑ a ∈ S, (P.coeff a) * jet z h (monomial a 1) := by
  have he : P = ∑ a ∈ S, C (P.coeff a) * monomial a 1 := by
    simp only [C_mul_monomial,mul_one]
    refine (as_sum P).trans (Finset.sum_subset hP ?_)
    intro a _ ha
    have h₀ := notMem_support_iff.mp ha
    simp only [h₀,map_zero]
  conv => lhs; rw [he]
  simp only [jet,map_sum,map_mul,translate_C,coeff_sum,coeff_C_mul]

def rows (A : Matrix X Y K) : Submodule K (Y → K) := Submodule.span K (Set.range A.row)

theorem row_mem (A : Matrix X Y K) (x : X) : A.row x ∈ rows A :=
  Submodule.subset_span (Set.mem_range_self x)

theorem rank_of_rows [Fintype Y] [Finite X] [Finite J] {A : Matrix X Y K} {D : Matrix J Y K}
    (h : ∀ x, A.row x ∈ rows D) : A.rank ≤ D.rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h x

theorem rows_sum {ι : Type} (A : Matrix X Y K) (s : Finset ι) (f : ι → Y → K)
    (h : ∀ i ∈ s, f i ∈ rows A) : (fun y => ∑ i ∈ s, f i y) ∈ rows A := by
  simpa only [← Finset.sum_apply] using Submodule.sum_mem (rows A) h

theorem rows_mul (A : Matrix X Y K) {f : Y → K} (c : K) (h : f ∈ rows A) :
    (fun y => c*f y) ∈ rows A := (rows A).smul_mem c h

theorem rows_kron {X' Y' : Type} (A : Matrix X Y K) (B : Matrix X' Y' K)
    (x : X) {f : Y' → K} (hf : f ∈ rows B) :
    (fun y : Y × Y' => A x y.1 * f y.2) ∈ rows (A ⊗ₖ B) := by
  induction hf using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact row_mem (A ⊗ₖ B) (x,i)
  | zero => simp only [Pi.zero_apply,mul_zero];exact (rows (A ⊗ₖ B)).zero_mem
  | add u v _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply,mul_add]
      exact (rows (A ⊗ₖ B)).add_mem ih₁ ih₂
  | smul c u _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (A _ _)]
      exact rows_mul _ c ih

def stock (P : J → Poly σ K) (S : Finset (Ord σ)) : Matrix (↥S) J K :=
  .of fun m j => (P j).coeff m.val

theorem stock_mem {P : J → Poly σ K} {S : Finset (Ord σ)} (hp : ∀ j, (P j).support ⊆ S)
    (z : σ → K) (h : Ord σ) : (fun j => jet z h (P j)) ∈ rows (stock P S) := by
  simp_rw [fun j => jet_linear z h (hp j)]
  apply rows_sum
  intro i hi
  simp_rw [mul_comm _ (jet _ _ _)]
  exact rows_mul _ _ (row_mem (stock P S) ⟨i,hi⟩)

end Singmaster.Growing.Cuts
