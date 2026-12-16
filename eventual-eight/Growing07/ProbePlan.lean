import Growing07.ProbeSubstitution
import Growing07.ProbeSupport
import Growing07.WittMatrix

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {α β : Type}
variable {p s k j c T J : ℕ} [Fact p.Prime] [NeZero s]
variable {n l : Fin 2 → ℕ} {η : ℝ}
variable {U : Fin 2 → Finset K}
variable {z : α → Vars k → W p s K} {m : β → Vars k →₀ ℕ}
local notation "P₀" => P p s
local notation "V" => tgt l η k
local notation "T₁" => support₁ l η k j c T
local notation "T₂" => support₂ l η k j c T
local notation "Y" => digits K k ^ (j*(T-2*J))
local notation "H" => substitute K p s k
local notation "Ω" => wCenters p s K sx sg sy n
local notation "Ω'" => (wThrough H ⁻¹' Ω)
local notation "wd" => budget j c * T * P₀

structure Plan (l : Fin 2 → ℕ) (η : ℝ) (k j c T J : ℕ) : Prop where
  hl : ∀ i, 0 < l i
  hk : 0 < k
  hj : 0 < j
  hη₀ : 0 ≤ η
  hη₁ : η ≤ 1/2
  hJ : 1 ≤ J
  hT : 40*(J:ℝ)*budget j c ≤ T
  dim : k+5 ≤ T

namespace Plan
variable (r : Plan l η k j c T J)
include r

theorem order : 2*J ≤ T := by
  have hb : (1:ℝ) ≤ budget j c := by
    unfold budget
    linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c]
  have hj : 2*(J:ℝ) ≤ T := by
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) J),r.hT,Nat.cast_nonneg (α:=ℝ) J]
  exact_mod_cast hj

theorem nonneg (i : Test) (a : Vars k) : 0 ≤ V i a := by
  have h := r.hη₀
  rcases i with _ | ((i|i)|b)
  · rcases a with (i|i)|a <;> simp only [tgt,Sum.elim_inl,Sum.elim_inr,rate] <;> positivity
  · simp only [tgt]; split <;> norm_num
  · simp only [tgt]; split <;> norm_num
  · cases b
    · simp only [tgt]; split <;> norm_num
    · rcases a with _|a
      · simp [tgt]
      · simp only [tgt,Sum.elim_inr]; split <;> norm_num

omit [Fact p.Prime] [NeZero s] in
theorem cost :
    T*((j+c:ℝ)*P₀) + Fintype.card (Vars k)*P₀ + P₀*(2*J) ≤ wd := by
  have hcard : Fintype.card (Vars k) = k+5 := by
    simp only [Vars,Pair,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    omega
  have hdim : (Fintype.card (Vars k) : ℝ) ≤ T := by
    exact_mod_cast (hcard.le.trans r.dim)
  have ho : 2*(J:ℝ) ≤ T := by exact_mod_cast r.order
  have h : T*(j+c:ℝ) + Fintype.card (Vars k) + 2*J ≤ budget j c * T := by
    unfold budget
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (Nat.cast_nonneg (α:=ℝ) j),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) T]
  linarith only [mul_le_mul_of_nonneg_right h (P_nonneg (p:=p) (s:=s))]

/-- Rank is over any field, in particular the characteristic-zero
field of the true labels. -/
theorem ranks (b : α → Vars k → K)
    (hinj : Function.Injective (fun a i => b a (x i)))
    (hU : ∀ a i, b a (x i) ∈ U i)
    (hu : ∀ i, (U i).card ≤ l i)
    (hi : Function.Injective m) (hm : ∀ i, (m i).degree ≤ J)
    (hg : ∀ a, eval (b a) (digits K k) ≠ 0) :
    LinearIndependent K (ordColumns b m 1 T₁).col ∧
    LinearIndependent K (ordColumns b m Y T₂).col := by
  have ht := tgt_le_one l r.hl r.hη₁ r.hk
  constructor
  · refine rank_of_fits hinj hU r.nonneg ht ?_ hi hm (fun _ => by rw [map_one]; exact one_ne_zero)
    intro a ha
    exact mem_support₁.mpr (fun i => (ha i).trans
      (extra_add_order_le_allow₁ (η:=η) r.hl hu r.hk r.hj r.hJ r.hT i))
  · refine rank_of_fits hinj hU r.nonneg ht ?_ hi hm ?_
    · intro a ha
      exact mem_support₂.mpr (fun i => (ha i).trans
        (extra_add_order_le_allow₂ (η:=η) r.hl hu r.hk r.hJ r.hT i))
    · intro a
      rw [map_pow]
      exact pow_ne_zero _ (hg a)

variable [CharP K p]
theorem matrix
    (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i)
    (hz : ∀ a, z a ∈ Ω')
    (hinj : Function.Injective (fun a i => center (z a) (x i)))
    (hU : ∀ a i, center (z a) (x i) ∈ U i)
    (hu : ∀ i, (U i).card ≤ l i)
    (hi : Function.Injective m) (hm : ∀ i, (m i).degree ≤ J)
    (h : ∀ a, WProbe Ω (size n) sg (rate l η) (wThrough H (z a)) j c) :
    WMatrix Ω' z m Y (J*P₀) (wd+J*P₀) J T₁ T₂ := by
  have hr := substitute_wRoute K p s k j c l n η r.hk r.hj r.hl r.hη₀ r.hη₁ hn
  have hstack := fun a => (h a).stack (by exact le_rfl) (hz a) hr r.hj r.order r.cost
  refine wMatrix_of_stacks hz hinj hU r.nonneg (tgt_le_one l r.hl r.hη₁ r.hk)
    ?_ ?_ hi hm hstack
  · intro a ha
    exact mem_support₁.mpr (fun i => (ha i).trans
      (wFirst_add_extra_le_allow₁ (η:=η) r.hl hu r.hk r.hJ r.hT i))
  · intro a ha
    exact mem_support₂.mpr (fun i => (ha i).trans
      (wSecond_add_extra_le_allow₂ (η:=η) r.hl hu r.hk r.hJ r.hT i))

end Plan
end Singmaster.Growing.Probes
