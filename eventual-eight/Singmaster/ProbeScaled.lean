import Singmaster.ProbeCertificate

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt

theorem WMatrix.mono {σ α β : Type} {K : Type*} [Field K] {p s J : ℕ}
    [Fact p.Prime] [NeZero s]
    {S : Set (σ → W p s K)} {z : α → σ → W p s K} {L : β → σ →₀ ℕ}
    {h : MvPolynomial σ K} {D d E e : ℝ} {I I' : Finset (σ →₀ ℕ)}
    (u : WMatrix S z L h D E J I I') (hd : d ≤ D) (he : E ≤ e) :
    WMatrix S z L h d e J I I' := by
  obtain ⟨G,hG,ht,ha⟩ := u
  exact ⟨G,fun i r => (hG i r).mono he,
    fun i b => (ht i b).mono hd,fun y hy k hk i => (ha y hy k hk i).mono hd⟩

namespace Probes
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

variable {ρ : ℝ}

def order (ρ : ℝ) (T : ℕ) : ℕ := ⌊ρ*T⌋₊
def sideOrder (k J : ℕ) : ℕ := J/(2*(data k+5))

theorem sideOrder_le (k J : ℕ) : (data k+5)*sideOrder k J ≤ J :=
  (Nat.mul_le_mul_right _ (show data k+5 ≤ 2*(data k+5) by omega)).trans (Nat.mul_div_le _ _)

structure Window (j c k T : ℕ) (ρ : ℝ) : Prop where
  positive : 0 < k
  dim : data k+5 ≤ T
  small : 40*ρ*budget j c ≤ 1
  large : 2 ≤ ρ*T

theorem Window.margin {j c : ℕ} (u : Window j c k T ρ) :
    ρ/2*T ≤ (order ρ T:ℝ) := by
  unfold order
  linarith [Nat.lt_floor_add_one (ρ*T),u.large]

namespace Shape
variable (h : Shape s q t N a l U η)
include h

theorem plan (u : Window B C₀ k T ρ) : Plan l η k B C₀ T (order ρ T) := by
  have ht : 0 < B := by have := h.scale.hq; omega
  refine ⟨h.positive,u.positive,ht,h.hη,h.hη',?_,?_,u.dim⟩
  · exact Nat.le_floor (by push_cast; linarith [u.large])
  · have hh : (order ρ T:ℝ) ≤ ρ*T := Nat.floor_le (by linarith [u.large])
    have hb : 0 ≤ budget B C₀ := by unfold budget; positivity
    have h₁ := mul_le_mul_of_nonneg_right hh hb
    have h₂ := mul_le_mul_of_nonneg_right u.small (Nat.cast_nonneg (α:=ℝ) T)
    linarith only [h₁,h₂]

theorem ordinary [CharZero K]
    (hN : ∑ i : Fin k, θ^i.val*d (front i) = N)
    (u : Window B C₀ k T ρ) :
    let J := order ρ T
    let r := sideOrder k J
    LinearIndependent K (ordColumns Z (@multi k r) 1 T₁).col ∧
    LinearIndependent K (ordColumns Z (@multi k r) (digits K k ^ (B*(T-2*J))) T₂).col :=
  h.ranks hN (h.plan u) (sideOrder_le _ _)

end Shape
end Probes
end Singmaster
