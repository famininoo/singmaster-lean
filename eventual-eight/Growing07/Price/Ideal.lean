import Growing07.Price.JetStack

/-! # Lower bound after restricting to the true order face

An index i records (true label, order q) with M sitting at (label,4q).
The four ordinary selectors need only keep these same small orders.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real StackBound
open scoped Classical

variable {K I A σ U : Type} [Field K] (lab : I → A) (ord : I → σ →₀ ℕ)

def compatible (i : I) (a : I × I × I × I) : Prop :=
  lab a.1 = lab i ∧ lab a.2.1 = lab i ∧ lab a.2.2.1 = lab i ∧ lab a.2.2.2 = lab i ∧
  ord a.1 + ord a.2.1 + ord a.2.2.1 + ord a.2.2.2 = 4 • ord i

def restrictedIdeal (W : I → U → K) :
    I × U × (I × I × I × I) → K :=
  fun (i,u,a) => if compatible lab ord i a then W i u else 0

def sharedEntry (W : I → U → K) (j : I) :
    I × U × (I × I × I × I) → K :=
  fun (i,u,a) => if i = j ∧ a = (j,j,j,j) then W i u else 0

def coreL (l G t : ℝ) (L : Layout Plane U) (I : Type) :=
  (Layout.atom (coords l G t .M) I).prod (L.prod (cornerL l G t I I I I))

variable (P : PlanePrice (trivAV K)) {l G t : ℝ}

lemma sharedEntry_blocks (l G t : ℝ) (L : Layout Plane U) (W : I → U → K) :
    IsBlock (rect l G t) (coreL l G t L I) (sharedEntry W) := by
  rintro s hs i j ⟨a,u,r⟩ ⟨b,v,r'⟩ h hi hj
  obtain ⟨ha,hr⟩ : a = i ∧ r = (i,i,i,i) := by
    by_contra he; simp [sharedEntry,he] at hi
  obtain ⟨hb,hr'⟩ : b = j ∧ r' = (j,j,j,j) := by
    by_contra he; simp [sharedEntry,he] at hj
  subst a b r r'
  simp only [rect,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact h.2.2.1 rfl
  · exact h.1 rfl
  · exact h.2.2.2.2.1 rfl
  · exact h.2.2.2.2.2 rfl
  · exact h.2.2.2.1 rfl

variable [Finite U] [Fintype I] [Fintype σ]

/-- Integer dispersion selects exactly the common-label direct summands. -/
theorem ideal_face (l G t : ℝ) (L : Layout Plane U) (W : I → U → K)
    (hinj : Function.Injective (fun i => (lab i,ord i))) :
    P.val (coreL l G t L I) (∑ i, sharedEntry W i) ≤
      P.val (coreL l G t L I) (restrictedIdeal lab ord W) := by
  let T := restrictedIdeal lab ord W
  let F := coreL l G t L I
  let a (j : Fin 4) (x : I × U × (I × I × I × I)) :=
    ![ord x.2.2.1,ord x.2.2.2.1,ord x.2.2.2.2.1,ord x.2.2.2.2.2] j
  let q (x : I × U × (I × I × I × I)) := ord x.1
  let z := coords l G t
  let d := ![z .L, z .L', z .T', z .T]
  have hq : F.At (z .M) q := fun x y h => congrArg ord (h.1 rfl)
  have ha (j : Fin 4) : F.At (d j) (a j) := by
    intro x y h
    fin_cases j
    · exact congrArg ord (h.2.2.1 rfl)
    · exact congrArg ord (h.2.2.2.1 rfl)
    · exact congrArg ord (h.2.2.2.2.1 rfl)
    · exact congrArg ord (h.2.2.2.2.2 rfl)
  have hs (x) (hx : T x ≠ 0) : ∑ j, a j x = Fintype.card (Fin 4) • q x := by
    have hh : compatible lab ord x.1 x.2.2 := by
      by_contra he
      exact hx (ite_eq_right he)
    simpa [Fin.sum_univ_four,q,a] using hh.2.2.2.2
  have ht := val_equal_orders P F T (z .M) d q a hq ha hs
  have eq : (∑ i, sharedEntry W i) = (fun x => if ∀ j, a j x = q x then T x else 0) := by
    funext ⟨i,u,b,c,e,f⟩
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · by_cases h : (b,c,e,f) = (i,i,i,i)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        simp [T,sharedEntry,q,a,Fin.forall_fin_succ,restrictedIdeal,compatible,
          add_assoc]
        intro hn
        exact (hn (by abel)).elim
      · have hn : (b,c,e,f) ≠ (i,i,i,i) := h
        simp only [sharedEntry,h,and_false,ite_false,T,restrictedIdeal]
        split
        · rename_i he
          split
          · rename_i hc
            have hb := hinj (Prod.ext hc.1 (he 0))
            have hc' := hinj (Prod.ext hc.2.1 (he 1))
            have he' := hinj (Prod.ext hc.2.2.1 (he 2))
            have hf := hinj (Prod.ext hc.2.2.2.1 (he 3))
            exact False.elim (hn (Prod.ext hb (Prod.ext hc' (Prod.ext he' hf))))
          · rfl
        · rfl
    · intro j _ h
      simp [sharedEntry,Ne.symm h]
    · simp
  rw [eq]
  convert ht using 2
  funext x
  congr 1


/-- From the common-label display to the geometric lower bound,
allowing arbitrary other legs away from the rectangle. -/
theorem ideal_shared [Nonempty I] (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (L : Layout Plane U) (W : I → U → K)
    (hinj : Function.Injective (fun i => (lab i,ord i))) {b : ℝ}
    (hW : ∀ i, (b : WithBot ℝ) ≤ P.val L (W i)) :
    ↑(b + (l+G+t) * log (Fintype.card I)) ≤
      P.val (coreL l G t L I) (restrictedIdeal lab ord W) := by
  rw [←width_rect hl hG ht]
  refine le_trans (shared_lower P (rect_nonempty ..)
    (sharedEntry_blocks _ _ _ L W) ?_) (ideal_face lab ord P _ _ _ L W hinj)
  intro i
  refine (hW i).trans (P.val_le_of_pull (f := fun x => (i,x,(i,i,i,i))) ?_ ?_)
  · intro _ _ _ h
    exact ⟨fun _ => rfl,h,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro x
    simp [sharedEntry]

variable {α D E δ : Type} [Finite α] [Finite D] [Fintype E] [Finite δ]
  [Nonempty α] [Nonempty D] [Nonempty δ]

theorem ideal_lower [Nonempty I] (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ t)
    {f : D → α} {g : E → δ} (B : I → Matrix E D K)
    (hinj : Function.Injective (fun i => (lab i,ord i)))
    (hf : Balanced f) (hg : Balanced g) (hc : Nat.card D = Nat.card E)
    (hr : ∀ i, HasLeftInv (B i))
    {d n X : ℝ} (hd : d - n ≤ log (Fintype.card I))
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X) :
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
        (l+G+t)*d - t^2*X - (l+G+t)*n) ≤
      P.val (coreL l G t (carry l G t α D E δ) I)
        (restrictedIdeal lab ord (fun i => maskCarrier f g (B i))) := by
  refine le_trans (WithBot.coe_le_coe.mpr ?_) (ideal_shared lab ord P hl hG.le ht
    _ _ hinj (fun i => mask_lower P hl hG t hf hg hc (hr i)))
  have h1 := mask_loss hG (log_natCast_nonneg _) (log_natCast_nonneg _) hx hy l t (log (Nat.card D))
  linarith only [h1,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ l+G+t)]

end Singmaster.Growing.Price
