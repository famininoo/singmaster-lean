import Singmaster.ProbeSite
import Singmaster.ProbeTruth

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p s q t N k J r T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin (data k) → ℕ}
local notation "A" => wElimCost s q
local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t
local notation "T₁" => support₁ l η k B C₀ T
local notation "T₂" => support₂ l η k B C₀ T
local notation "Y" => digits K k ^ (B*(T-2*J))
local notation "Z" => truePoint K a l U θ d
local notation "Z'" => truePoint (W p s K) a l U θ d
local notation "H" => substitute K p s k
local notation "Ω" => wCenters p s K sx sg sy (lengths l U)
local notation "Ω'" => (wThrough H ⁻¹' Ω)
local notation "P₀" => P p s
local notation "wd" => budget B C₀ * T * P₀

def nodes (K : Type*) [Field K] (a U : Fin 2 → ℕ) (i : Fin 2) : Finset K :=
  (Finset.range (U i)).image (fun h : ℕ => (a i:K)+h)

theorem nodes_card_le (K : Type*) [Field K] (a U : Fin 2 → ℕ) (i : Fin 2) :
    (nodes K a U i).card ≤ U i :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem nodes_mem (u : Labels U) (i : Fin 2) :
    Z u (x i) ∈ nodes K a U i :=
  Finset.mem_image.mpr ⟨(u i).val,Finset.mem_range.mpr (u i).isLt,rfl⟩

namespace Shape
variable (h : Shape s q t N a l U η)
include h

/-- Ordinary independence precedes the prime. -/
theorem ranks [CharZero K]
    (hN : ∑ i : Fin k, θ^i.val*d (front i) = N)
    (r₀ : Plan l η k B C₀ T J)
    (hr : (data k+5)*r ≤ J) :
    LinearIndependent K (ordColumns Z (@multi k r) 1 T₁).col ∧
    LinearIndependent K (ordColumns Z (@multi k r) Y T₂).col := by
  have hi : Function.Injective (fun u i => Z u (x i)) :=
    labels_add_injective (fun i => (a i:K))
  refine r₀.ranks Z hi nodes_mem
    (fun i => (nodes_card_le K a U i).trans (h.extra_le i))
    multi_injective (fun i => (multi_degree_le i).trans hr) ?_
  intro u
  rw [eval_truePoint_digits a l U θ d u hN]
  exact Nat.cast_ne_zero.mpr h.value_pos.ne'

variable [Fact p.Prime]
theorem true_centers (hN : ∑ i : Fin k, θ^i.val*d (front i) = N)
    (u : Labels U) : Z' u ∈ Ω' :=
  wThrough_truePoint_mem_wCenters a l U θ d u h.choose
    (fun i => (h.bound i).trans (h.big i)) hN

end Shape
end Singmaster.Probes
