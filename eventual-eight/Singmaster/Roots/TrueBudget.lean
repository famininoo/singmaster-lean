import Singmaster.Roots.JetNorm

/-! Rectangular multiplier rates and the strict savings margin of
the first probe stack. -/


set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin (data k) → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem rect_weight (hl : ∀ i, 0 < l i) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hη : η ≤ 1/2) (hr : r ≤ sideOrder k J) (hJ : 1 ≤ J) (a : Rect U k r) :
    Finsupp.weight (tgt l η k none) a.val ≤ J := by
  obtain ⟨hx,hy,hθ,hd⟩ := mem_rect.mp a.property
  have hx' (i : Fin 2) : (a.val (x i):ℝ) * (l i:ℝ)⁻¹ ≤ ((r:ℝ)+1)/2 := by
    have hm : (a.val (x i):ℝ) ≤ (U i:ℝ)*((r:ℝ)+1) := by exact_mod_cast (hx i).le
    rw [← div_eq_mul_inv,div_le_iff₀ (show (0:ℝ) < l i by exact_mod_cast hl i)]
    have h₁ := (hU i).trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))
    exact hm.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (r:ℝ)+1)).trans_eq (by ring))
  have hy' (i : Fin 2) : (a.val (y i):ℝ) * (2*η) ≤ r := by
    apply (mul_le_of_le_one_right (by positivity) (by linarith : 2*η ≤ 1)).trans
    exact_mod_cast hy i
  have hk : (k:ℝ)⁻¹ ≤ 1 := by
    by_cases hk : k=0
    · simp [hk]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hrest (i : Option (Fin (data k))) :
      (a.val (.inr i):ℝ) * (k:ℝ)⁻¹ ≤ r := by
    refine (mul_le_of_le_one_right (by positivity) hk).trans ?_
    cases i with
    | none => exact_mod_cast hθ
    | some i => exact_mod_cast hd i
  have hb := sum_le_card_nsmul univ _ _ (fun i _ => hrest i)
  rw [card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul] at hb
  have hj : 2*(data k+5)*r ≤ J := (Nat.mul_le_mul_left _ hr).trans (Nat.mul_div_le _ _)
  have hj' : (data k+4:ℝ)*r+1 ≤ J := by
    have hj'' : (data k+4)*r+1 ≤ J := by
      by_cases hh : r = 0
      · simp [hh,hJ]
      nlinarith
    exact_mod_cast hj''
  rw [Finsupp.weight_eq_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [tgt,rate,Sum.elim_inl,Sum.elim_inr,nsmul_eq_mul]
  unfold x at hx'; unfold y at hy'
  push_cast at hb
  linarith only [hx' 0,hx' 1,hy' 0,hy' 1,hb,hj']

theorem true_rect_cost (hl : ∀ i, 0 < l i) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hη : η ≤ 1/2) (hr : r ≤ sideOrder k J) (hJ : 1 ≤ J)
    {z : Vars k → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * H) (a : Rect U k r) :
    AtCost z (rectPoly a) (J*H) :=
  (AtCost.monomial a.val hz).mono
    (mul_le_mul_of_nonneg_right (rect_weight hl hU hη hr hJ a) hH)

theorem first_cost {z : Vars k → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * H) (u : Probe l η k B C₀ T) :
    AtCost z (probe₁ u) (((B:ℝ)-1/4)*T*H) := by
  rcases u with u|u
  · exact (AtCost.monomial u.val hz).mono
      (mul_le_mul_of_nonneg_right (mem_support₁.mp u.property none) hH)
  · exact AtCost.zero

theorem first_stack (hP : Probes.Plan l η k B C₀ T J) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hr : r ≤ sideOrder k J) {z : Vars k → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * H)
    (a : Corner U l η k r B C₀ T) :
    AtCost z (corners rectPoly rectPoly rectPoly probe₁ a)
      ((((B:ℝ)-1/4)*T+3*J)*H) := by
  have hv := true_rect_cost hP.hl hU hP.hη₁ hr hP.hJ hH hz
  exact ((hv a.1).mul ((hv a.2.1).mul
    ((hv a.2.2.1).mul (first_cost hH hz a.2.2.2)))).mono (by ring_nf;exact le_rfl)

theorem savings (hP : Probes.Plan l η k B C₀ T J) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδB : B*δ ≤ 1/100) :
    (((B:ℝ)-1/4)*T+3*J)*(1+δ) ≤ ((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5 := by
  have h := hP.hT
  unfold budget at h
  have ht : (((B:ℝ)+1)*J) ≤ (T:ℝ)/400 := by
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) C₀) (Nat.cast_nonneg (α:=ℝ) J)]
  have hj : (J:ℝ) ≤ (T:ℝ)/400 :=
    (le_mul_of_one_le_left (by positivity) (by simp : 1 ≤ (B:ℝ)+1)).trans ht
  have hd : (((B:ℝ)-1/4)*T+3*J)*δ ≤ T/100 := by
    calc
      _ ≤ B*T*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hδB (Nat.cast_nonneg (α:=ℝ) T)]
  have hj' : 3*J ≤ T := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) T] : 3*(J:ℝ) ≤ T)
  rw [Nat.cast_mul,Nat.cast_sub hj',Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hd,ht,Nat.cast_nonneg (α:=ℝ) T]

end Singmaster.Roots
