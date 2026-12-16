import Singmaster.WittSplit

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {n : Fin 2 → ℕ} {v : Fin 2 → ℝ} {ζ : σ → W p s K}
variable {b t : ℕ} {r d e z r' d' e' z' : ℝ} {F H : WP (Fin 2) s K}

/-- A bounded split whose retained witness vanishes at the specified point. -/
def WCorrect (S : Set (σ → W p s K)) (M : σ → ℕ) (g : σ)
    (x : Fin 2 → σ) (n : Fin 2 → ℕ) (v : Fin 2 → ℝ) (ζ : σ → W p s K)
    (b t : ℕ) (r d e z : ℝ) (F : WP (Fin 2) s K) : Prop :=
  ∃ A, WBox p n d A ∧ Deg (scaledWt p v) e A ∧ waeval (ζ ∘ x) A = 0 ∧
    JetFactor S M g t r z (X (g,(0:Fin s))^b *
      waeval (p := p) (fun j => wx (x j)) (F-A))

namespace WCorrect

theorem high (hf : JetFactor S M g t r z
    (X (g,(0:Fin s))^b * waeval (p := p) (fun j => wx (x j)) F)) :
    WCorrect S M g x n v ζ b t r d e z F := by
  refine ⟨0,WBox.zero,Deg.zero,map_zero _,?_⟩
  rwa [sub_zero]

theorem zero : WCorrect S M g x n v ζ b t r d e z 0 := by
  apply high
  rw [map_zero,mul_zero]
  exact JetFactor.zero

theorem add (hf : WCorrect S M g x n v ζ b t r d e z F)
    (hh : WCorrect S M g x n v ζ b t r d e z H) :
    WCorrect S M g x n v ζ b t r d e z (F+H) := by
  obtain ⟨A,hA,ha,ha₀,hf'⟩ := hf
  obtain ⟨B,hB,hb,hb₀,hh'⟩ := hh
  refine ⟨A+B,hA.add hB,ha.add hb,?_,?_⟩
  · rw [map_add,ha₀,hb₀,add_zero]
  · rw [add_sub_add_comm,map_add,mul_add]
    exact hf'.add hh'

theorem sum {ι : Type*} {u : Finset ι} {Q : ι → WP (Fin 2) s K}
    (hQ : ∀ j ∈ u, WCorrect S M g x n v ζ b t r d e z (Q j)) :
    WCorrect S M g x n v ζ b t r d e z (∑ j ∈ u, Q j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact add (hQ _ (Finset.mem_insert_self _ _)) (ih (fun a ha => hQ _ (Finset.mem_insert_of_mem ha)))

theorem mono (hf : WCorrect S M g x n v ζ b t r d e z F)
    (hdr : d ≤ d') (her : e ≤ e') (hzr : z ≤ z') (hrr : r' ≤ r) :
    WCorrect S M g x n v ζ b t r' d' e' z' F := by
  obtain ⟨A,hA,ha,ha₀,hf'⟩ := hf
  exact ⟨A,hA.mono hdr,ha.mono her,ha₀,hf'.mono hzr hrr⟩

end WCorrect

/-- A vanishing multiplier makes the retained witness vanish and adds
its extracted base exponent to the split remainder. -/
theorem WSplit.correct_mul (hf : WSplit S M g x n v b t r d e z F)
    (hH : WBox p n d' H) (hh : Deg (scaledWt p v) e' H)
    (hH₀ : waeval (ζ ∘ x) H = 0)
    (hjet : JetFactor S M g b r z' (waeval (p := p) (fun j => wx (x j)) H)) :
    WCorrect S M g x n v ζ b (t+b) r (d+d') (e+e') (z+z') (F*H) := by
  obtain ⟨A,hA,ha,hf'⟩ := hf
  refine ⟨A*H,hA.mul hH,ha.mul hh,?_,?_⟩
  · rw [map_mul,hH₀,mul_zero]
  · rw [← sub_mul,map_mul,← mul_assoc]
    exact hf'.mul hjet

end Singmaster
