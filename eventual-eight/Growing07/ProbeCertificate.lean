import Growing07.ProbeSite
import Growing07.ProbeTruth

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p s q t N k J r T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}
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
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (r₀ : Plan l η k B C₀ T J)
    (hr : (k+5)*r ≤ J) :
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
theorem true_centers (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Labels U) : Z' u ∈ Ω' :=
  wThrough_truePoint_mem_wCenters a l U θ d u h.choose
    (fun i => (h.bound i).trans (h.big i)) hN

variable [NeZero s] [CharP K p] [PerfectRing K p]

theorem probe (hp : LargePrime s q N a l U p)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Labels U) :
    WProbe Ω (size (lengths l U)) sg (rate l η) (wThrough H (Z' u)) B C₀ := by
  obtain ⟨w,hw,hc⟩ := h.problem
  have he : lengths l U = ![lengths l U 0,lengths l U 1] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have hi (i : Fin 2) : (u i).val ≤ 2*l 1 := by
    have hle : l i ≤ l 1 := by
      fin_cases i
      · exact h.strict.le
      · exact le_rfl
    exact (u i).isLt.le.trans ((h.extra_le i).trans (by omega))
  have hz (i : Fin 2) : W.base (wThrough H (Z' u) (sx i)) = (a i:K)+(u i).val := by
    rw [wThrough_truePoint_sx,map_add,map_natCast,map_natCast]
  have hg : W.base (wThrough H (Z' u) sg) ≠ 0 := by
    rw [wThrough_truePoint_sg a l U θ d u hN,map_natCast]
    intro hh
    have hdiv := (CharP.cast_eq_zero_iff K p N).mp hh
    exact (not_le_of_gt hp.1) (Nat.le_of_dvd h.value_pos hdiv)
  have key := (h.site hp).of_conflict (L:=2) hc h.small h.sorted (h.bound 1) hw
    hp.2.1 hp.2.2 (hi 0) (hi 1) (hz 0) (hz 1) hg
  rwa [← he] at key

/-- Both polynomial identities in the certificate, including arbitrary
auxiliary centers satisfying both exact Witt equations. -/
theorem certificate (hp : LargePrime s q N a l U p)
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (r₀ : Plan l η k B C₀ T J)
    (hr : (k+5)*r ≤ J) :
    WMatrix Ω' Z' (@multi k r) Y (J*P₀) (wd+J*P₀) J T₁ T₂ := by
  have hu : ∀ i, U i ≤ p :=
    fun i => (Nat.le_add_left _ _).trans (h.below hp i)
  have hi : Function.Injective (fun u i => center (Z' u) (x i)) := by
    simp only [center_truePoint]
    exact labels_add_injective_charP hu (fun i => (a i:K))
  have hz (u : Labels U) (i : Fin 2) : center (Z' u) (x i) ∈ nodes K a U i := by
    rw [center_truePoint]
    exact nodes_mem u i
  exact r₀.matrix h.real (h.true_centers hN) hi hz
    (fun i => (nodes_card_le K a U i).trans (h.extra_le i))
    multi_injective (fun i => (multi_degree_le i).trans hr) (h.probe hp hN)

end Shape
end Singmaster.Growing.Probes
