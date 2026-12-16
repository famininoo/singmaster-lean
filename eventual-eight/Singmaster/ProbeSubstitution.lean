import Singmaster.ProbeCoords

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

private theorem rate_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η) (r : Source) :
    0 ≤ rate l η r := by
  cases r with
  | none => norm_num [rate]
  | some r => cases r <;> simp [rate] <;> positivity

private theorem rate_le_one (l : Fin 2 → ℕ) (hl : ∀ i, 0 < l i)
    {η : ℝ} (hη : η ≤ 1/2) (r : Source) : rate l η r ≤ 1 := by
  cases r with
  | none => norm_num [rate]
  | some r =>
    cases r with
    | inl i =>
      have h : (1:ℝ) ≤ l i := by exact_mod_cast hl i
      simpa [rate] using inv_le_one_of_one_le₀ h
    | inr i => change 2*η ≤ 1; linarith

theorem tgt_le_one (l : Fin 2 → ℕ) {η : ℝ} (hl : ∀ i, 0 < l i) (hη : η ≤ 1/2)
    {k : ℕ} (hk : 0 < k) (i : Test) (r : Vars k) : tgt l η k i r ≤ 1 := by
  cases i with
  | none =>
    cases r with
    | inl r => exact rate_le_one l hl hη (some r)
    | inr r =>
      have h : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact inv_le_one_of_one_le₀ h
  | some i =>
    cases i with
    | inl a => simp only [tgt]; split <;> norm_num
    | inr a =>
      cases a
      · simp only [tgt]; split <;> norm_num
      · cases r
        · norm_num [tgt]
        · simp only [tgt, Sum.elim_inr]; split <;> norm_num

private theorem tgt_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (i : Test) (r : Vars k) : 0 ≤ tgt l η k i r := by
  cases i with
  | none =>
    cases r with
    | inl r => exact rate_nonneg l hη (some r)
    | inr r => change 0 ≤ (k:ℝ)⁻¹; positivity
  | some i =>
    cases i with
    | inl a => simp only [tgt]; split <;> norm_num
    | inr a =>
      cases a
      · simp only [tgt]; split <;> norm_num
      · cases r
        · norm_num [tgt]
        · simp only [tgt, Sum.elim_inr]; split <;> norm_num

private theorem src_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (i : Test) (r : Source) : 0 ≤ src l η k i r := by
  cases i with
  | none => exact rate_nonneg l hη r
  | some i =>
    cases i with
    | inl a => simp only [src]; split <;> norm_num
    | inr a => cases a <;> simp only [src] <;> split <;> positivity

private theorem unitCost_nonneg (l : Fin 2 → ℕ) (k : ℕ) (i : Test) :
    0 ≤ unitCost l k i := by
  cases i with
  | none => norm_num [unitCost]
  | some i =>
    cases i with
    | inl a => cases a <;> simp [unitCost]
    | inr a => cases a <;> simp [unitCost]

private theorem tgt_inl_eq_src (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) (i : Test) (r : Pair) :
    tgt l η k i (.inl r) = src l η k i (some r) := by
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | inl a => simp [tgt,src]
    | inr a => cases a <;> simp [tgt,src,theta]

private theorem digit_cost_le (l : Fin 2 → ℕ) (η : ℝ) {k : ℕ} (hk : 0 < k)
    (i : Test) (a : Fin k) :
    (a.val:ℝ)*tgt l η k i theta+tgt l η k i (digit (front a)) ≤ src l η k i sg := by
  cases i with
  | none =>
    simp only [tgt,theta,digit,Sum.elim_inr,src,sg,rate]
    rw [← add_one_mul, ← div_eq_mul_inv]
    have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    apply (div_le_iff₀ hp).mpr
    have hle : ((a.val+1:ℕ):ℝ) ≤ k := Nat.cast_le.mpr a.isLt
    norm_num at hle ⊢
    exact hle
  | some i =>
    cases i with
    | inl r => simp [tgt,src,theta,digit,sg]
    | inr r =>
      cases r
      · simpa [tgt,src,theta,digit,sg] using (Nat.cast_le.mpr a.isLt.le : (a.val:ℝ) ≤ k)
      · simp [tgt,src,theta,digit,sg]

private theorem src_size_le (l n : Fin 2 → ℕ) {η : ℝ} (hη : η ≤ 1/2)
    (hl : ∀ i, 0 < l i) (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i) (k : ℕ)
    (i : Test) (r : Source) : src l η k i r*(size n r:ℝ) ≤ 2*unitCost l k i := by
  have hnl (i : Fin 2) : (n i:ℝ) ≤ 2*l i :=
    (hn i).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  cases i with
  | none =>
    cases r with
    | none => norm_num [src,rate,size,unitCost]
    | some r =>
      cases r with
      | inl a =>
        change (l a:ℝ)⁻¹*(n a:ℝ) ≤ 2*1
        have hp : 0 < (l a:ℝ) := Nat.cast_pos.mpr (hl a)
        rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp]
        simpa using hnl a
      | inr a => simp [src,rate,size,unitCost]; linarith
  | some i =>
    cases i with
    | inl a =>
      by_cases he : r = some a
      · subst r
        cases a
        · simpa [src,size,unitCost] using hnl _
        · norm_num [src,size,unitCost]
      · simp only [src,ite_eq_right he,zero_mul]
        exact mul_nonneg (by norm_num) (unitCost_nonneg l k _)
    | inr a =>
      cases a <;> cases r <;> simp [src,size,unitCost] <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

private theorem route_upper (l n : Fin 2 → ℕ) {η : ℝ} (hη : η ≤ 1/2)
    (hl : ∀ i, 0 < l i) (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i)
    (k j c : ℕ) (i : Test) :
    (j+c:ℝ)*(∑ r, src l η k i r*(size n r:ℝ)) ≤ broad l k j c i := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => src_size_le l n hη hl hn k i r)
  have hcard : Fintype.card Source = 5 := by decide
  simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (j+c:ℝ) by positivity)
  unfold broad budget
  nlinarith [unitCost_nonneg l k i]

/-- The positional digit substitution obeys both rate budgets for the
two-block probe construction. -/
theorem substitute_wRoute (K : Type*) [Field K] (p s k j c : ℕ) [Fact p.Prime]
    [NeZero s] [CharP K p] (l n : Fin 2 → ℕ) (η : ℝ)
    (hk : 0 < k) (hj : 0 < j) (hl : ∀ i, 0 < l i) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1/2)
    (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i) :
    WRoute j c (size n) sg (rate l η) (substitute K p s k) (digits K k)
      (src l η k) (tgt l η k) (narrow l k j c) (broad l k j c) := by
  refine ⟨?_,?_,?_,?_,?_,src_nonneg l hη₀ k,tgt_nonneg l hη₀ k,?_,?_,
    route_upper l n hη₁ hl hn k j c,?_⟩
  · intro i
    cases i with
    | none => exact wDigits_energy theta prefixDigit
    | some i => exact WEnergy.wx
  · intro z i
    cases i with
    | none => exact WJetAdmissible.digitSum z Finset.univ theta Fin.val prefixDigit
    | some i => exact WJetAdmissible.wx z _
  · exact wDigits_base_pow theta prefixDigit j
  · intro i
    exact digitPoly_deg theta prefixDigit _ (digit_cost_le l η hk i)
  · intro i r
    cases r with
    | none => exact wDigits_wDeg theta prefixDigit _ (digit_cost_le l η hk i)
    | some r =>
      rw [← tgt_inl_eq_src l η k i r]
      exact WDeg.wx_scaled
  · intro i
    by_cases hi : i = none
    · subst i
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      simp only [narrow,ite_true]
      linarith
    · rw [narrow,ite_eq_right hi]
      exact mul_nonneg (by unfold budget; positivity) (unitCost_nonneg l k i)
  · intro i
    exact mul_nonneg (by unfold budget; positivity) (unitCost_nonneg l k i)
  · intro i
    by_cases hi : i = none
    · subst i
      exact Or.inl ⟨rfl,by simp [narrow]⟩
    · exact Or.inr (by simpa only [narrow,ite_eq_right hi] using route_upper l n hη₁ hl hn k j c i)

end Singmaster.Probes
