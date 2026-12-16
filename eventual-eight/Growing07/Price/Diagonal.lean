import Growing07.Price.Face

/-! Select equal Taylor multiindices when their total is prescribed, by
an integer dispersion identity. The as-used arity is four, but no
special role is played by four. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open scoped Classical
variable {K I X σ : Type} [Field K] [Fintype I] [Finite X] [Fintype σ]

def orderSq (q : σ →₀ ℕ) : ℤ := ∑ d, (q d : ℤ)^2

lemma dispersion (a : I → σ →₀ ℕ) (q : σ →₀ ℕ)
    (hs : ∑ i, a i = Fintype.card I • q) :
    - (Fintype.card I : ℤ) * orderSq q + ∑ i, orderSq (a i) =
      ∑ i, ∑ d, ((a i d : ℤ) - q d)^2 := by
  unfold orderSq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (i : I) d => ((a i d : ℤ) - q d)^2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have hd : (∑ i, (a i d : ℤ)) = Fintype.card I * (q d : ℤ) := by
    have h := DFunLike.congr_fun hs d
    simp [Finsupp.smul_apply] at h
    exact_mod_cast h
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ← Finset.mul_sum,hd, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

lemma dispersion_zero (a : I → σ →₀ ℕ) (q : σ →₀ ℕ) :
    (∑ i, ∑ d, ((a i d : ℤ) - q d)^2) = 0 ↔ ∀ i, a i = q := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.mem_univ,forall_true_left,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _),sq_eq_zero_iff,sub_eq_zero,Int.ofNat_inj]
  exact ⟨fun h i => Finsupp.ext (h i),fun h i d => DFunLike.congr_fun (h i) d⟩

/-- Postselection: given the fixed total `card I • q` on the support at
`M`, retain exactly those coordinates whose `I` local orders all equal `q`.
The signs in `val_zero_face` are essential at `M`. -/
theorem val_equal_orders (P : PlanePrice (trivAV K)) (L : Layout Plane X) (T : X → K)
    (M : Plane) (z : I → Plane) (q : X → σ →₀ ℕ) (a : I → X → σ →₀ ℕ)
    (hq : L.At M q) (ha : ∀ i, L.At (z i) (a i))
    (hs : ∀ x, T x ≠ 0 → ∑ i, a i x = Fintype.card I • q x) :
    P.val L (fun x => if ∀ i, a i x = q x then T x else 0) ≤ P.val L T := by
  let loc : Option I → Plane := fun j => j.elim M z
  let w (j : Option I) (x : X) : ℤ :=
    j.elim (- (Fintype.card I : ℤ) * orderSq (q x)) (fun i => orderSq (a i x))
  have hw : ∀ i, L.At (loc i) (w i) := by
    rintro (_|i) x y h
    · simp [w,hq x y h]
    · simp [w,ha i x y h]
  have he (x : X) (h : T x ≠ 0) :
      ∑ i, w i x = ∑ i, ∑ d, ((a i x d : ℤ) - q x d)^2 := by
    rw [Fintype.sum_option]
    exact dispersion (fun i => a i x) (q x) (hs x h)
  have hn (x : X) (h : T x ≠ 0) : 0 ≤ ∑ i, w i x := by
    rw [he x h]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have eq : (fun x => if ∀ i, a i x = q x then T x else 0) =
      (fun x => if (∑ i, w i x) = 0 then T x else 0) := by
    funext x
    by_cases h : T x = 0
    · simp [h]
    · simp only [he x h,dispersion_zero (fun i => a i x) (q x)]
  rw [eq]
  exact val_zero_face P L T loc w hw hn

end Singmaster.Growing.Price
