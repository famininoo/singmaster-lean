import Growing07.GraphPrimitive
import Growing07.GraphCalibrate

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open scoped Classical Matrix

variable {σ : Type} [Fintype σ] {p s q : ℕ} [Fact p.Prime] [NeZero s] {a : ℝ}

omit [NeZero s] in
theorem degreeCap_cast : (degreeCap s q : ℝ) = cap s * q := by
  simp [degreeCap,cap]

omit [NeZero s] in
theorem card_B_pos (ha : 0 ≤ a) : 0 < Fintype.card (BIndex σ s p q a) := by
  unfold BIndex
  rw [Fintype.card_coe]
  exact smallMonomials_card_pos (by positivity)

theorem card_B_le_V (ha : a ≤ 1/4) :
    Fintype.card (BIndex σ s p q a) ≤ Fintype.card (VIndex σ s p q) := by
  unfold BIndex VIndex
  rw [Fintype.card_coe,Fintype.card_coe]
  exact Finset.card_le_card (std_subset ha)

def dimCap (σ : Type) [Fintype σ] (s : ℕ) (a : ℝ) : ℝ :=
  ((cap s+1)/a)^(W₀ σ s)

theorem card_V_le_B (ha : 0 < a) (hq : W₀ σ s ≤ q) :
    (Fintype.card (VIndex σ s p q):ℝ) ≤ dimCap σ s a * Fintype.card (BIndex σ s p q a) := by
  have h₁ : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le slot_card_pos hq)
  have hc := largeMonomials_card_div_smallMonomials_card_le (σ:=σ) (s:=s) (p:=p) ha h₁ (cap_pos s).le
  rw [div_le_iff₀] at hc
  · unfold BIndex VIndex
    rw [Fintype.card_coe,Fintype.card_coe,degreeCap_cast]
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hd : (Fintype.card (Slot σ s):ℝ)/q ≤ 1 :=
      (div_le_one h₁).mpr (by exact_mod_cast hq)
    exact pow_le_pow_left₀ (div_nonneg (add_nonneg (cap_pos s).le (by positivity)) ha.le)
      (div_le_div_of_nonneg_right (add_le_add le_rfl hd) ha.le) _
  · exact_mod_cast (smallMonomials_card_pos (d:=a*q*(p:ℝ)^(s-1)) (σ:=σ) (s:=s) (p:=p)
      (by positivity))

theorem card_V_bound :
    Fintype.card (VIndex σ s p q) ≤ (degreeCap s q * p^(s-1) + 1)^(W₀ σ s) := by
  have hm (x : VIndex σ s p q) (i : Slot σ s) :
      x.val i < degreeCap s q * p^(s-1) + 1 := by
    have h := mem_largeMonomials.mp x.property
    rw [Finsupp.weight_eq_sum] at h
    simp only [nsmul_eq_mul] at h
    have ha : (x.val i:ℝ) ≤ (degreeCap s q:ℝ)*(p:ℝ)^(s-1) := by
      refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (largeWt_one_le i))
        ((Finset.single_le_sum ?_ (Finset.mem_univ i)).trans h)
      intro j _
      exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (largeWt_one_le _))
    exact Nat.lt_succ_of_le (by exact_mod_cast ha)
  let f : VIndex σ s p q → Slot σ s → Fin (degreeCap s q * p^(s-1) + 1) :=
    fun x i => ⟨x.val i, hm x i⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_fun,Fintype.card_fin,W₀] using Fintype.card_le_of_injective f hi

theorem card_V_pow (hp : degreeCap s q < p) :
    Fintype.card (VIndex σ s p q) ≤ p^(s*W₀ σ s) := by
  have h : degreeCap s q * p^(s-1) < p * p^(s-1) :=
    Nat.mul_lt_mul_of_pos_right hp (by have := (Fact.out : p.Prime).pos; positivity)
  rw [←pow_succ',Nat.sub_add_cancel (NeZero.pos s)] at h
  rw [pow_mul]
  exact card_V_bound.trans (Nat.pow_le_pow_left h _)

variable {I α β : Type} [Fintype I] [DecidableEq I]
variable {A : I → σ → ℤ} {S : Set (σ → W p s (ZMod p))}
variable {z : α → σ → W p s (ZMod p)} {L : β → σ →₀ ℕ}
variable {h : MvPolynomial σ (ZMod p)} {J : ℕ} {T₁ T₂ : Finset (σ →₀ ℕ)}

theorem robust_std (H : Robust A S z L h J T₁ T₂ (cap s*q*P p s) (a*q*P p s) (a/cap s)) :
    Robust A S z L h J T₁ T₂ ((degreeCap s q:ℝ)*(p:ℝ)^(s-1)) (a*q*(p:ℝ)^(s-1)) (a/cap s) := by
  rw [degreeCap_cast]
  exact H

end Singmaster.Growing.Graph
