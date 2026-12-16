import Growing07.Price.Shared

/-!
# Exact selection of a signed integer weight face

The price bound is characteristic-free. We tensor the selector, classify
each local aggregate in a finite integer interval, and use ordinary local
projections, never interpolation on field elements. No individual label
is required to be nonnegative.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real
variable {K I X : Type} [Field K] [Fintype I] [Finite X]

/-- A linear loss bounded by the log of a polynomial is nonpositive. -/
private lemma sublinear_log {u w : ℝ} (C : ℕ)
    (h : ∀ n : ℕ, (n : ℝ) * u ≤ w * log (2 * (n : ℝ) * C + 1)) : u ≤ 0 := by
  by_contra! hu
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (|w| * (2 + log (2 * C + 1)) / u))
  obtain ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk3 : |w| * (2 + log (2 * C + 1)) < (k : ℝ) * u := (div_lt_iff₀ hu).mp hk2
  have h4 := h (k^2)
  push_cast at h4
  have ha : 1 ≤ 2 * (k:ℝ)^2 * C + 1 := by nlinarith [show 0 ≤ (k:ℝ)^2 * C by positivity]
  have hb : 1 ≤ 2 * (C:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx : log (2 * (k:ℝ)^2 * C + 1) ≤ k * (2 + log (2 * C + 1)) := by
    have hle : 2 * (k:ℝ)^2 * C + 1 ≤ k^2 * (2 * (C:ℝ) + 1) := by nlinarith
    refine (log_le_log (by positivity) hle).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos hk0, log_nonneg hb]
  have h5 := h4.trans (mul_le_mul (le_abs_self w) hx (log_nonneg ha) (abs_nonneg w))
  nlinarith only [h5,mul_lt_mul_of_pos_left hk3 hk0]

private lemma local_fibers (P : PlanePrice (trivAV K))
    {B : Type} [Fintype B] (s : Finset Plane) (hs : s.Nonempty)
    (L : Layout Plane X) (hL : L.supp ⊆ s) (T : X → K) (z : I → Plane)
    (key : X → I → B) (hk : ∀ i, L.At (z i) (fun x => key x i))
    (good : (I → B) → Prop) [DecidablePred good] [DecidableEq I] :
    P.val L (fun x => if good (key x) then T x else 0) ≤
      P.val L T + ↑(Flat.width s * log (Fintype.card (I → B))) := by
  classical
  let f (b : I → B) (i : I) (x : X) : K := if key x i = b i then 1 else 0
  let t (b : I → B) (x : X) := if good b then T x * ∏ i, f b i x else 0
  have eq : (fun x => if good (key x) then T x else 0) = ∑ b, t b := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (key x)]
    · simp [t,f]
    · intro b _ hb
      have hn : ¬ ∀ i, key x i = b i := fun h => hb (funext h).symm
      simp [t,f,Finset.prod_boole,hn]
    · simp
  rw [eq]
  apply P.val_sum_le hs hL
  intro b
  by_cases hb : good b
  · have h : L.Pure (fun x => ∏ i, f b i x) := by
      apply Layout.pure_prod
      intro i _
      have hf : L.At (z i) (f b i) := by
        intro x y he
        simp [f,hk i x y he]
      exact hf.pure
    have hr := P.val_le_of_res (Layout.res_mul T h)
    simpa [t,hb] using hr
  · have he : t b = 0 := by funext x; simp [t,hb]
    rw [he,P.val_zero]
    exact bot_le


/-- Taking the total-weight zero part, on the sole assumption of
nonnegative **total** weight throughout the support. -/
theorem val_zero_face (P : PlanePrice (trivAV K))
    (L : Layout Plane X) (T : X → K) (z : I → Plane) (a : I → X → ℤ)
    (ha : ∀ i, L.At (z i) (a i)) (hn : ∀ x, T x ≠ 0 → 0 ≤ ∑ i, a i x) :
    P.val L (fun x => if (∑ i, a i x) = 0 then T x else 0) ≤ P.val L T := by
  classical
  let U (x : X) : K := if (∑ i, a i x) = 0 then T x else 0
  change P.val L U ≤ P.val L T
  by_cases hu : U = 0
  · rw [hu,P.val_zero]
    exact bot_le
  have ht : T ≠ 0 := by
    intro he
    apply hu
    funext x
    simp [U,he]
  rw [P.val_eq_real L hu,P.val_eq_real L ht,WithBot.coe_le_coe,← sub_nonpos]
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun q : I × X => (a q.1 q.2).natAbs)
  have hb (i : I) (x : X) : |a i x| ≤ (C : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hC ⟨(i,x),rfl⟩)
  let s : Finset Plane := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  have hL : L.supp ⊆ s := by simp [s]
  apply sublinear_log (w := Flat.width s * Fintype.card I) C
  intro n
  let B := Finset.Icc (-((n:ℤ)*C)) (n*C : ℤ)
  have bc : Fintype.card ↥B = 2*n*C+1 := by
    rw [Fintype.card_coe,Int.card_Icc]
    rw [show 2*n*C+1 = n*C+n*C+1 by ring]
    omega
  have hx (x : Fin n → X) (i : I) : (∑ j, a i (x j)) ∈ B := by
    have hm := Finset.abs_sum_le_sum_abs (fun j => a i (x j)) Finset.univ
    have hm' : |∑ j, a i (x j)| ≤ (n:ℤ) * C := by
      refine hm.trans ?_
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => |a i (x j)|)
        (C:ℤ) (fun j _ => hb i (x j))
    exact Finset.mem_Icc.mpr (abs_le.mp hm')
  let key (x : Fin n → X) (i : I) : ↥B := ⟨_,hx x i⟩
  let good (b : I → ↥B) : Prop := (∑ i, (b i : ℤ)) = 0
  have hk (i : I) : (L.pow n).At (z i) (fun x => key x i) := by
    intro x y he
    apply Subtype.ext
    change (∑ j, a i (x j)) = ∑ j, a i (y j)
    exact Finset.sum_congr rfl (fun j _ => ha i _ _ (he j))
  have h := local_fibers P s hs (L.pow n) ((L.supp_pow n).trans hL)
    (tpow T n) z key hk good
  have eq : (fun x => if good (key x) then tpow T n x else 0) = tpow U n := by
    funext x
    change (if (∑ i, ∑ j, a i (x j)) = 0 then ∏ j, T (x j) else 0) =
      ∏ j, if (∑ i, a i (x j)) = 0 then T (x j) else 0
    rw [Finset.prod_ite_zero]
    by_cases he : (∏ j, T (x j)) = 0
    · simp [he]
    · rw [Finset.sum_comm]
      simp only [Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => hn (x j) (Finset.prod_ne_zero_iff.mp he j hj))]
      congr 1
  rw [eq,P.val_tpow,P.val_tpow,P.val_eq_real L hu,P.val_eq_real L ht,
    ← WithBot.coe_nsmul,← WithBot.coe_nsmul,← WithBot.coe_add,WithBot.coe_le_coe,
    nsmul_eq_mul,nsmul_eq_mul,Fintype.card_fun, bc, Nat.cast_pow, log_pow] at h
  push_cast at h
  linarith only [h]

end Singmaster.Growing.Price
