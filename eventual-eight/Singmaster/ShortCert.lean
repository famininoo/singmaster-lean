import Singmaster.ShortStack

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K]
variable {k p s j c T J : ℕ} {η : ℝ} {l : Fin 2 → ℕ}
local notation "P₀" => P p s
local notation "V" => tgt l η k
local notation "F₀" => WP (Vars k) s K

variable [Fact p.Prime] [NeZero s] [CharP K p]
variable {α β : Type} {z : α → Vars k → W p s K} {m : β → Vars k →₀ ℕ}
variable {S : Set (Vars k → W p s K)} {U : Fin 2 → Finset K}

theorem Plan.raw_matrix (r : Plan l η k j c T J)
    (hz : ∀ a, z a ∈ S)
    (hinj : Function.Injective (fun a i => center (z a) (x i)))
    (hU : ∀ a i, center (z a) (x i) ∈ U i)
    (hu : ∀ i, (U i).card ≤ l i)
    (hi : Function.Injective m) (hm : ∀ i, (m i).degree ≤ J)
    (h : ∀ a, Raw l η j c S (z a)) :
    WMatrix S z m (digits K k ^ (j*(T-2*J))) (J*P₀) (budget j c*T*P₀+J*P₀)
      J (support₁ l η k j c T) (support₂ l η k j c T) := by
  have hstack := fun a => (h a).stack r (hz a)
  refine wMatrix_of_stacks hz hinj hU r.nonneg (tgt_le_one l r.hl r.hη₁ r.hk)
    ?_ ?_ hi hm hstack
  · intro a ha
    exact mem_support₁.mpr (fun i => (ha i).trans
      (wFirst_add_extra_le_allow₁ (η:=η) r.hl hu r.hk r.hJ r.hT i))
  · intro a ha
    exact mem_support₂.mpr (fun i => (ha i).trans
      (wSecond_add_extra_le_allow₂ (η:=η) r.hl hu r.hk r.hJ r.hT i))

section Apply

variable {q t N θ : ℕ} {a R : Fin 2 → ℕ} {ρ : ℝ} {b : Fin (data k) → ℕ}
local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t
local notation "Z" => truePoint (W p s K) a l R θ b

theorem Shape.raw_certificate (h : Shape s q t N a l R η)
    (hp : LargePrime s q N a l R p) (u : Window B C₀ k T ρ)
    (hy : ∀ v, Raw l η B C₀ (S ∪ Set.range Z) (Z v)) :
    let J := order ρ T
    let r := sideOrder k J
    WMatrix S Z (@multi k r)
      (digits K k ^ (B*(T-2*J))) (ρ/2*T*P₀)
      ((budget B C₀+1)*T*P₀) J (support₁ l η k B C₀ T) (support₂ l η k B C₀ T) := by
  dsimp only
  have hu : ∀ i, R i ≤ p :=
    fun i => (Nat.le_add_left _ _).trans (h.below hp i)
  have hi : Function.Injective (fun v i => center (Z v) (x i)) := by
    simp only [center_truePoint]
    exact labels_add_injective_charP hu (fun i => (a i:K))
  have hz (v : Labels R) (i : Fin 2) : center (Z v) (x i) ∈ nodes K a R i := by
    rw [center_truePoint]
    exact nodes_mem v i
  have h₀ := (h.plan u).raw_matrix (m:=@multi k (sideOrder k (order ρ T)))
    (fun v => Or.inr (Set.mem_range_self v)) hi hz
    (fun i => (nodes_card_le K a R i).trans (h.extra_le i))
    multi_injective (fun i => (multi_degree_le i).trans (sideOrder_le _ _)) hy
  have horder : order ρ T ≤ T := by have := (h.plan u).order; omega
  have h₁ : (order ρ T:ℝ) ≤ T := by exact_mod_cast horder
  have h₂ : budget B C₀ * T * P₀ + order ρ T * P₀ ≤ (budget B C₀+1)*T*P₀ := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (P_nonneg (p:=p) (s:=s))]
  obtain ⟨G,hG,ht,haux⟩ := h₀.mono (mul_le_mul_of_nonneg_right u.margin P_nonneg) h₂
  exact ⟨G,hG,ht,fun z hz' => haux z (Or.inl hz')⟩

end Apply
end Singmaster.Probes
