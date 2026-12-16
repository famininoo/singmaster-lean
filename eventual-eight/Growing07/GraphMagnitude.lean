import Growing07.GraphChannel

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
namespace Array
open Singmaster.Growing.Roots (Channel)

variable {m : Fin 4 → ℕ} {M s c₀ D : ℕ} {L H : ℝ}

structure Size (m : Fin 4 → ℕ) (M c₀ : ℕ) (L : ℝ) : Prop where
  three : 3 ≤ L
  c : (c₀:ℝ) ≤ L
  box : (M:ℝ) ≤ L
  slots : ∀ r, 2*(m r:ℝ)+1 ≤ L

theorem Size.one (h : Size m M c₀ L) : 1 ≤ L := by linarith [h.three]

theorem norm_abs (z : ℤ) : (z.natAbs:ℝ) = ‖z‖ := by
  rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem total_axis (P : MvPolynomial (Fin 2) ℤ) :
    P.totalDegree ≤ degreeOf 0 P + degreeOf 1 P := by
  apply Finset.sup_le_iff.mpr
  intro n hn
  change n.degree ≤ _
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]
  exact Nat.add_le_add (monomial_le_degreeOf _ hn) (monomial_le_degreeOf _ hn)

theorem Size.mag (h : Size m M c₀ L) (r : Fin 4) (j : Fin (m r)) : (j.val:ℝ) ≤ L := by
  have hj : (j.val:ℝ) < m r := by exact_mod_cast j.isLt
  linarith [h.slots r, Nat.cast_nonneg (α:=ℝ) (m r)]

theorem Size.bump_le (h : Size m M c₀ L) (i : Fin 2) (P : MvPolynomial (Fin 2) ℤ)
    (hd : degreeOf 0 P + degreeOf 1 P ≤ D) (hp : ‖P‖ ≤ H)
    (j : Node m) (b : Pair m i) :
    ‖translate (node j) (bump i P b)‖ ≤ H * L^D := by
  rw [bump,translate_rename,translate_translate]
  apply (norm_rename_le _ _).trans
  let v : Fin 2 → ℤ := ((node j : Fin 4 → ℤ) ∘ axis i) + (- (foot b : Fin 2 → ℤ))
  have hx (r : Fin 2) : ‖(C (v r) + X r : MvPolynomial (Fin 2) ℤ)‖ ≤ L := by
    refine (norm_add_le _ _).trans ?_
    dsimp only [v]
    rw [norm_C,norm_X,Pi.add_apply,Pi.neg_apply,Function.comp_apply]
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_neg,node,foot,Int.norm_natCast,Int.norm_natCast]
    have h₁ : ((j (axis i r)).val:ℝ) < m (axis i r) := by exact_mod_cast (j (axis i r)).isLt
    have h₂ : ((b r).val:ℝ) < m (axis i r) := by exact_mod_cast (b r).isLt
    linarith [h.slots (axis i r)]
  refine (norm_bind₁_le_pow (x:=fun r => C (v r) + X r) h.one hx P).trans ?_
  exact mul_le_mul hp (pow_le_pow_right₀ h.one ((total_axis _).trans hd))
    (by have := h.one; positivity) ((norm_nonneg _).trans hp)

theorem Size.terms (h : Size m M c₀ L) {P : MvPolynomial (Fin 2) ℤ}
    (hd : degreeOf 0 P + degreeOf 1 P ≤ D) (hp : ‖P‖ ≤ H)
    (a : Box m M) (j : Node m) (i : Fin 2) :
    ‖∑ b : Pair m i, C ((a (some ⟨i,b⟩)).val:ℤ) * translate (node j) (bump i P b)‖ ≤
      L^2 * (L*(H*L^D)) := by
  have := h.one
  have hH := (norm_nonneg _).trans hp
  have hc : (Fintype.card (Pair m i):ℝ) ≤ L^2 := by
    rw [pair_card,Nat.cast_mul,pow_two]
    gcongr
    · linarith [h.slots (axis i 0),Nat.cast_nonneg (α:=ℝ) (m (axis i 0))]
    · linarith [h.slots (axis i 1),Nat.cast_nonneg (α:=ℝ) (m (axis i 1))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (L*(H*L^D)) ?_).trans ?_)
  · intro b _
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (h.bump_le i P hd hp j b)
      (norm_nonneg _) (by positivity))
    rw [norm_C,Int.norm_natCast]
    exact le_trans (by exact_mod_cast Nat.le_of_lt_succ (a (some ⟨i,b⟩)).isLt) h.box
  · rw [nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem Size.translate_bound (h : Size m M c₀ L) {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ H) (he : ‖E.d0‖ ≤ H)
    (a : Box m M) (j : Node m) :
    ‖translate (node j) (poly c₀ E a)‖ ≤ H * L^(D+5) := by
  have hL := h.one
  have hH := (norm_nonneg _).trans he
  have h₀ : ‖(C ((a none).val * E.d0) : MvPolynomial (Fin 4) ℤ)‖ ≤ L * H := by
    rw [norm_C]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ he (norm_nonneg _) (by positivity))
    rw [Int.norm_natCast]
    exact le_trans (by exact_mod_cast Nat.le_of_lt_succ (a none).isLt) h.box
  rw [map_mul] at h₀
  have h₁ : L*H ≤ L^2 * (L*(H*L^D)) := by
    calc
      _ = 1 * (L*(H*1)) := by ring
      _ ≤ _ := by gcongr <;> exact one_le_pow₀ hL
  simp only [poly,form,map_mul,map_add,map_sum,translate_C]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_C,Int.norm_natCast,Fin.sum_univ_two]
  refine (mul_le_mul h.c (le_trans (norm_add_le _ _)
    (add_le_add (h₀.trans h₁) ((norm_add_le _ _).trans
      (add_le_add (h.terms (hd 0) (hp 0) a j 0) (h.terms (hd 1) (hp 1) a j 1)))))
      (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 3 * (H * L^(D+4)) := by rw [pow_add]; ring
    _ ≤ L * (H * L^(D+4)) := mul_le_mul_of_nonneg_right h.three (by positivity)
    _ = _ := by rw [show D+5 = D+4+1 from rfl,pow_succ];ring

theorem Size.entry_bound (h : Size m M c₀ L) [NeZero s] {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ H) (he : ‖E.d0‖ ≤ H) (hH : 1 ≤ H)
    (a : Box m M) (j : Node m) (r : Root (Fin 4) s) :
    ((entry (mask s c₀ E a j) r).natAbs:ℝ) ≤ H * L^(D+5) := by
  have := h.one
  rcases r with i|u
  · change (((((j i).val:ℤ)).natAbs):ℝ) ≤ _
    rw [Int.natAbs_natCast]
    exact (h.mag _ _).trans ((le_self_pow₀ h.one (by omega : D+5 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hH))
  · have hu := u.le.trans_lt (Nat.sub_one_lt (NeZero.ne s))
    change (coeff u.val (trunc s (translate (node j) (poly c₀ E a)))).natAbs.cast ≤ _
    rw [coeff_trunc,ite_eq_left hu,norm_abs]
    exact (norm_coeff_le _ _).trans (h.translate_bound hd hp he a j)

theorem Size.entry_nat (h : Size m M c₀ L) [NeZero s] {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ H) (he : ‖E.d0‖ ≤ H) (hH : 1 ≤ H)
    {T : ℕ} (hT : H*L^(D+5) ≤ T)
    (a : Box m M) (j : Node m) (r : Root (Fin 4) s) :
    (entry (mask s c₀ E a j) r).natAbs ≤ T := by
  exact_mod_cast (h.entry_bound hd hp he hH a j r).trans hT

theorem Size.entry_exp {X Y : ℝ} (h : Size m M c₀ (Real.exp X)) [NeZero s] {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ Real.exp Y) (he : ‖E.d0‖ ≤ Real.exp Y) (hY : 0 ≤ Y)
    (a : Box m M) (j : Node m) (r : Root (Fin 4) s) :
    ((entry (mask s c₀ E a j) r).natAbs:ℝ) ≤ Real.exp (Y + ((D:ℝ)+5)*X) := by
  refine (h.entry_bound hd hp he (Real.one_le_exp_iff.mpr hY) a j r).trans_eq ?_
  rw [← Real.exp_nat_mul,Real.exp_add]
  push_cast
  rfl

end Array
end Singmaster.Growing.Graph
