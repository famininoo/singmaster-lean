import Singmaster.ShortRaw

set_option autoImplicit false

noncomputable section
namespace Singmaster.Probes

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

private theorem theta_tgt_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (i : Test) (r : Vars k) : 0 ≤ tgt l η k i r := by
  cases i with
  | none =>
    rcases r with (r|r)|r <;>
      simp only [tgt,Sum.elim_inl,Sum.elim_inr,rate] <;> positivity
  | some i =>
    rcases i with r|b
    · simp only [tgt]; split <;> norm_num
    · cases b
      · simp only [tgt]; split <;> norm_num
      · cases r
        · norm_num [tgt]
        · simp only [tgt,Sum.elim_inr]; split <;> norm_num

/-- Remove the charge for the ordinary slot of the radix variable. -/
def discount (p s k : ℕ) [NeZero s] (l : Fin 2 → ℕ) (η : ℝ) :
    Vars k × Fin s → ℝ := fun i =>
  if i = (theta,0) then 0 else scaledWt p (tgt l η k none) i

private theorem theta_weight_split_t (p s k : ℕ) [NeZero s] (l : Fin 2 → ℕ) (η : ℝ) :
    scaledWt p (tgt l η k none) =
      discount p s k l η + Pi.single (theta,(0:Fin s)) ((k:ℝ)⁻¹) := by
  ext i
  by_cases hi : i = (theta,(0:Fin s))
  · subst i
    simp [discount,scaledWt,tgt,theta,wt]
  · simp [discount,hi]

/-- Expand by blocks of θ₀ exponents of length P, lowering the rate of
each coefficient while preserving all the separate box and energy bounds. -/
theorem theta_cut {p s k E : ℕ} [Fact p.Prime] [NeZero s]
    {l : Fin 2 → ℕ} {η : ℝ} {K : Type*} [Field K]
    {F : WP (Vars k) s K} {a : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η)
    (h : RBox p l η (E*P p s) F) (hc : Deg (discount p s k l η) a F) :
    ∃ H : Fin (E*k+1) → WP (Vars k) s K,
      (∀ i, RBox p l η (E*P p s) (H i)) ∧
      (∀ i, Deg (scaledWt p (tgt l η k none)) (a+P p s/k) (H i)) ∧
      F = ∑ i, (X (theta,(0:Fin s))^(p^(s-1)))^i.val * H i := by
  classical
  let c : Vars k × Fin s := (theta,0)
  let N := p^(s-1)
  let q (m : Vars k × Fin s →₀ ℕ) := m c / N
  let tail (m : Vars k × Fin s →₀ ℕ) := m - Finsupp.single c (N*q m)
  let H (i : ℕ) := ∑ m ∈ F.support.filter (fun m => q m = i), monomial (tail m) (F.coeff m)
  have hP : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  have hPN : (N:ℝ) = P p s := by simp [P,N]
  have hN (m : Vars k × Fin s →₀ ℕ) : N*q m ≤ m c := Nat.mul_div_le _ _
  have htail (m : Vars k × Fin s →₀ ℕ) : tail m ≤ m := tsub_le_self
  have hreconstruct (m : Vars k × Fin s →₀ ℕ) : tail m + Finsupp.single c (N*q m) = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hN m))
  have hmod (m : Vars k × Fin s →₀ ℕ) : tail m c = m c % N := by
    simp only [tail,q,Finsupp.tsub_apply,Finsupp.single_eq_same]
    have := Nat.mod_add_div (m c) N
    omega
  have hθ (i : Test) (j : Vars k × Fin s) :
      0 ≤ scaledWt p (tgt l η k i) j :=
    mul_nonneg (theta_tgt_nonneg l hη k i j.1) (wt_nonneg p j)
  have hindex {m : Vars k × Fin s →₀ ℕ} (hm : m ∈ F.support) : q m < E*k+1 := by
    have h0 := nsmul_le_weight (hθ (some (.inr false))) m c
    have h1 := h.dim (some (.inr false)) m hm
    have h0' : (m c:ℝ) ≤ Finsupp.weight (scaledWt p (tgt l η k (some (.inr false)))) m := by
      simpa [c,tgt,theta,scaledWt,wt,nsmul_eq_mul] using h0
    have h1' : Finsupp.weight (scaledWt p (tgt l η k (some (.inr false)))) m
        ≤ (E:ℝ)*P p s*(k:ℝ) := h1
    have hbound : (m c : ℝ) ≤ (N:ℝ)*((E*k : ℕ):ℝ) := by
      calc
        _ ≤ (E:ℝ)*P p s*(k:ℝ) := h0'.trans h1'
        _ = _ := by rw [hPN,Nat.cast_mul]; ring
    have hb : m c ≤ N*(E*k) := by exact_mod_cast hbound
    exact Nat.lt_succ_of_le (Nat.div_le_of_le_mul hb)
  have hB (i : ℕ) : RBox p l η (E*P p s) (H i) := by
    apply RBox.sum
    intro m hm
    have mF := (Finset.mem_filter.mp hm).1
    exact ⟨Deg.monomial ((weight_monotone (energy_nonneg p) (htail m)).trans (h.en m mF)),
      fun j => Deg.monomial ((weight_monotone (hθ j) (htail m)).trans (h.dim j m mF))⟩
  have hC (i : ℕ) : Deg (scaledWt p (tgt l η k none)) (a+P p s/k) (H i) := by
    apply Deg.sum
    intro m hm
    have mF := (Finset.mem_filter.mp hm).1
    have hed : Finsupp.weight (discount p s k l η) (tail m) =
        Finsupp.weight (discount p s k l η) m := by
      conv_rhs => rw [← hreconstruct m]
      rw [map_add,Finsupp.weight_single]
      simp [c,discount]
    have hextra : (tail m c : ℝ) * (k:ℝ)⁻¹ ≤ P p s/k := by
      rw [← hPN,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_pos.mpr hk).le)
      exact_mod_cast (hmod m ▸ (Nat.mod_lt (m c) hP).le)
    apply Deg.monomial
    rw [theta_weight_split_t,weight_add,Finsupp.weight_single_index,hed,nsmul_eq_mul]
    exact add_le_add (hc m mF) hextra
  refine ⟨fun i => H i.val, fun i => hB i.val, fun i => hC i.val, ?_⟩
  let A (m : Vars k × Fin s →₀ ℕ) := (X c^N)^(q m) *
    monomial (tail m) (F.coeff m)
  calc
    F = ∑ m ∈ F.support, A m := by
      conv_lhs => rw [F.as_sum]
      apply Finset.sum_congr rfl
      intro m hm
      conv_lhs =>
        rw [← hreconstruct m,monomial_add_single]
      dsimp only [A]
      rw [← pow_mul, mul_comm, hreconstruct]
    _ = ∑ i ∈ Finset.range (E*k+1), ∑ m ∈ F.support with q m = i, A m :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hm => Finset.mem_range.mpr (hindex hm)) A).symm
    _ = ∑ i ∈ Finset.range (E*k+1), (X c^N)^i * H i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold H
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp only [A]
      rw [(Finset.mem_filter.mp hm).2]
    _ = ∑ i : Fin (E*k+1), (X c^N)^i.val * H i.val :=
      (Fin.sum_univ_eq_sum_range (fun i => (X c^N)^i * H i) (E*k+1)).symm

/-- Outside the ordinary radix slot, charge all higher radix slots
to Witt energy and all digit slots to the joint digit bound. -/
theorem discount_le (p s k : ℕ) [NeZero s] (l : Fin 2 → ℕ) (η : ℝ)
    (i : Vars k × Fin s) :
    discount p s k l η i ≤
      scaledWt p (Sum.elim (fun j => rate l η (some j)) (fun _ => 0)) i +
      (k:ℝ)⁻¹ * (energy p i + scaledWt p (tgt l η k (some (.inr true))) i) := by
  rcases i with ⟨j,r⟩
  rcases j with j|j
  · have hz : ((Sum.inl j : Vars k),r) ≠ (theta,0) := by simp [theta]
    simp only [discount,ite_eq_right hz,tgt,scaledWt,Sum.elim_inl,zero_mul,add_zero,energy]
    exact le_add_of_nonneg_right (by positivity [wt_nonneg p ((Sum.inl j : Vars k),r)])
  rcases j with _|j
  · by_cases hr : r = 0
    · subst r
      simp [discount,theta,scaledWt,energy,tgt,wt]
    · have hz : ((Sum.inr none : Vars k),r) ≠ (theta,0) := by simpa [theta] using hr
      have hj : (1:ℝ) ≤ (r.val:ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero fun h => hr (Fin.ext h) : 1 ≤ r.val)
      simp only [discount,ite_eq_right hz,tgt,scaledWt,Sum.elim_inr,ite_true,
        zero_mul,add_zero,zero_add,energy]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hj (wt_nonneg p ((Sum.inr none : Vars k),r))
  · have hz : ((Sum.inr (some j) : Vars k),r) ≠ (theta,0) := by simp [theta]
    simp only [discount,ite_eq_right hz,tgt,scaledWt,Sum.elim_inr,Option.some_ne_none,
      ite_false,zero_mul,zero_add,one_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact le_add_of_nonneg_left (energy_nonneg p _)

theorem discount_of_box {p s k E : ℕ} [Fact p.Prime] [NeZero s]
    {l : Fin 2 → ℕ} {η : ℝ} {K : Type*} [Field K]
    {F : WP (Vars k) s K} {a : ℝ}
    (hk : 0 < k) (h : RBox p l η (E*P p s) F)
    (hc : Deg (scaledWt p (Sum.elim (fun i => rate l η (some i)) (fun _ => 0))) a F) :
    Deg (discount p s k l η) (a+2*E*P p s/k) F := by
  have hd : Deg (scaledWt p (tgt l η k (some (.inr true)))) (E*P p s) F := by
    simpa [unitCost] using h.dim (some (.inr true))
  have him := hc.add_weight ((h.en.add_weight hd).scaled (inv_nonneg.mpr (Nat.cast_pos.mpr hk).le))
  have hdeg := him.mono_weight (discount_le p s k l η)
  convert hdeg using 1
  rw [div_eq_mul_inv]
  ring

end Singmaster.Probes

