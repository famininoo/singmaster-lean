import Growing07.Price.Ideal

/-! # Extracting the ideal face from the unreduced integral format -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real StackBound
open scoped Classical
variable {K R A H J I U σ α D E δ : Type} [Field K] [CommRing R]

lemma dual_rows [Finite A] [Fintype H] [Fintype J] (v : A → H → J → K)
    (hv : LinearIndependent K (fun q : A × H => v q.1 q.2)) :
    ∃ q : A → H → J → K, ∀ b i a h,
      (∑ j, v a h j * q b i j) = if b = a ∧ i = h then 1 else 0 := by
  let := Fintype.ofFinite A
  let B : Matrix J (A × H) K := fun j ah => v ah.1 ah.2 j
  have h : Function.Injective (Matrix.toLin' B) := Matrix.mulVec_injective_iff.mpr hv
  obtain ⟨Q,hQ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr h)
  have hh : Q.toMatrix' * B = 1 := by
    simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hQ
  refine ⟨fun b i j => Q.toMatrix' (b,i) j,?_⟩
  intro b i a t
  have he := congrArg (fun Z : Matrix (A × H) (A × H) K => Z (b,i) (a,t)) hh
  change (Q.toMatrix' * B) (b,i) (a,t) = (1 : Matrix (A × H) (A × H) K) (b,i) (a,t) at he
  rw [Matrix.mul_apply] at he
  simpa [Matrix.one_apply,B,mul_comm] using he

variable [Fintype H] [Fintype J]

private lemma collapse_three (v : A → H → J → K) (q : A → H → J → K)
    (hq : ∀ b i a h, (∑ j, v a h j * q b i j) = if b = a ∧ i = h then 1 else 0)
    (a b c d : A) (u w x : H) (k : H → H → H → K) :
    (∑ j : J × J × J, (∑ r : H, ∑ s : H, ∑ t : H, k r s t *
       (v a r j.1 * v a s j.2.1 * v a t j.2.2)) *
       (q b u j.1 * q c w j.2.1 * q d x j.2.2)) =
    if b = a ∧ c = a ∧ d = a then k u w x else 0 := by
  have he (j : J × J × J) :
      (∑ r : H, ∑ s : H, ∑ t : H, k r s t * (v a r j.1 * v a s j.2.1 * v a t j.2.2)) *
       (q b u j.1 * q c w j.2.1 * q d x j.2.2) =
      ∑ z : H × H × H, k z.1 z.2.1 z.2.2 *
        ((v a z.1 j.1 * q b u j.1) *
        (v a z.2.1 j.2.1 * q c w j.2.1) *
        (v a z.2.2 j.2.2 * q d x j.2.2)) := by
    simp only [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro h _
    apply Finset.sum_congr rfl; intro t _
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  have hf (z : H × H × H) :
      (∑ j : J × J × J, k z.1 z.2.1 z.2.2 *
        ((v a z.1 j.1 * q b u j.1) *
        (v a z.2.1 j.2.1 * q c w j.2.1) *
        (v a z.2.2 j.2.2 * q d x j.2.2))) =
      if (u,w,x) = z then (if b=a ∧ c=a ∧ d=a then k u w x else 0) else 0 := by
    rcases z with ⟨i,h,t⟩
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,hq,Prod.mk.injEq]
    split_ifs <;> simp_all only [mul_one,mul_zero] <;> grind
  simp_rw [hf]
  simp

/-- Formula for C⁰ in cuts.tex with the packet wire removed. -/
def idealZero (U : Type) (f : D → α) (g : E → δ) (B : A → Matrix E D R)
    (ord : H → σ →₀ ℕ) (v : A → H → J → R) :
    Tag U (A × H) × (α × D × E × δ) × (J × J × J × (A × H)) → R :=
  stack 0 (fun t x => maskCarrier f g (B t.1) x.1 *
    ∑ h₁, ∑ h₂, ∑ h₃,
      if x.2.2.2.2.1 = t.1 ∧
        ord h₁ + ord h₂ + ord h₃ + ord x.2.2.2.2.2 = ord t.2
      then v t.1 h₁ x.2.1 * v t.1 h₂ x.2.2.1 * v t.1 h₃ x.2.2.2.1 else 0)

def zeroL (l G t : ℝ) (U A H J α D E δ : Type) :=
  stackL ((carry l G t α D E δ).prod (cornerL l G t J J J (A × H)))
    (coords l G t .M) U (A × H)

variable [Finite U] [Finite A] [Finite α] [Finite D] [Finite δ]

theorem ideal_restrict [Finite E] (l G t : ℝ) (U : Type) [Finite U]
    (f : D → α) (g : E → δ) (B : A → Matrix E D K) (ord : H → σ →₀ ℕ)
    (v : A → H → J → K) (hv : LinearIndependent K (fun q : A × H => v q.1 q.2))
    (lab : I → A) (small full : I → H)
    (h4 : ∀ i, ord (full i) = 4 • ord (small i)) :
    (zeroL l G t U A H J α D E δ).Res (idealZero U f g B ord v)
      (coreL l G t (carry l G t α D E δ) I)
      (restrictedIdeal lab (ord ∘ small) (fun i => maskCarrier f g (B (lab i)))) := by
  obtain ⟨q,hq⟩ := dual_rows v hv
  let p := coords l G t
  let C := coreL l G t (carry l G t α D E δ) I
  let N := (Layout.atom (p .L) J).prod ((Layout.atom (p .L') J).prod (Layout.atom (p .T') J))
  let r (y : (I × (α × D × E × δ) × (I × I × I × I)) × (J × J × J)) :
      Tag U (A × H) × (α × D × E × δ) × (J × J × J × (A × H)) :=
    (some (.inr (lab y.1.1,full y.1.1)),y.1.2.1,
      (y.2.1,y.2.2.1,y.2.2.2,lab y.1.2.2.2.2.2,small y.1.2.2.2.2.2))
  have hr : (C.prod N).Local (zeroL l G t U A H J α D E δ) r := by
    intro s x y h
    exact ⟨fun he => congrArg (fun i => (some (.inr (lab i,full i)) : Tag U (A × H))) (h.1.1 he),h.1.2.1,
      h.2.1,h.2.2.1,h.2.2.2,fun he =>
      congrArg (fun i => (lab i,small i)) (h.1.2.2.2.2.2 he)⟩
  let φ (i : I) (j : J) := q (lab i) (small i) j
  have h₁ : (C.prod N).At (p .L) (fun u => φ u.1.2.2.1 u.2.1) :=
    fun x y h => congrArg₂ φ (h.1.2.2.1 rfl) (h.2.1 rfl)
  have h₂ : (C.prod N).At (p .L') (fun u => φ u.1.2.2.2.1 u.2.2.1) :=
    fun x y h => congrArg₂ φ (h.1.2.2.2.1 rfl) (h.2.2.1 rfl)
  have h₃ : (C.prod N).At (p .T') (fun u => φ u.1.2.2.2.2.1 u.2.2.2) :=
    fun x y h => congrArg₂ φ (h.1.2.2.2.2.1 rfl) (h.2.2.2 rfl)
  have hr' := Layout.res_pull_contract (idealZero U f g B ord v) hr
    ((h₁.pure.mul h₂.pure).mul h₃.pure)
  convert hr' using 1
  funext ⟨i,w,b,c,d,e⟩
  let k (u x y : H) : K := if lab e = lab i ∧
    ord u + ord x + ord y + ord (small e) = ord (full i) then 1 else 0
  have hc := collapse_three v q hq (lab i) (lab b) (lab c) (lab d)
    (small b) (small c) (small d) k
  calc
    _ = maskCarrier f g (B (lab i)) w *
        (if lab b = lab i ∧ lab c = lab i ∧ lab d = lab i
          then k (small b) (small c) (small d) else 0) := by
      simp [restrictedIdeal,compatible,k,h4,mul_ite,← ite_and,and_assoc]
      congr 1
    _ = _ := by
      rw [← hc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      rintro ⟨j₁,j₂,j₃⟩ _
      simp [k,idealZero,stack,φ,r,ite_mul,mul_assoc]


omit [Finite A] [Finite α] [Finite D] [Finite δ] [Fintype J] in
theorem idealZero_map {R' : Type} [CommRing R'] (u : R →+* R')
    (U : Type) (f : D → α) (g : E → δ) (B : A → Matrix E D R)
    (ord : H → σ →₀ ℕ) (v : A → H → J → R) :
    u ∘ idealZero U f g B ord v =
      idealZero U f g (fun a => (B a).map u) ord (fun a h j => u (v a h j)) := by
  funext ⟨i,x⟩
  rcases i with _ | (i|i) <;> simp [idealZero,stack,map_sum,apply_ite u]

variable [Fintype I] [Nonempty I] [Fintype σ] [Nonempty α] [Nonempty D] [Nonempty δ]

theorem idealZero_lower [Fintype E] (P : PlanePrice (trivAV K)) {l G t : ℝ}
    (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ t)
    (U : Type) [Finite U] {f : D → α} {g : E → δ} (B : A → Matrix E D K)
    (ord : H → σ →₀ ℕ) (v : A → H → J → K)
    (hv : LinearIndependent K (fun q : A × H => v q.1 q.2))
    (lab : I → A) (small full : I → H)
    (h4 : ∀ i, ord (full i) = 4 • ord (small i))
    (hinj : Function.Injective (fun i => (lab i,ord (small i))))
    (hf : Balanced f) (hg : Balanced g) (hc : Nat.card D = Nat.card E)
    (hr : ∀ a, HasLeftInv (B a))
    {d n X : ℝ} (hd : d - n ≤ log (Fintype.card I))
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X) :
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
        (l+G+t)*d - t^2*X - (l+G+t)*n) ≤
      P.val (zeroL l G t U A H J α D E δ) (idealZero U f g B ord v) :=
  (ideal_lower lab (ord ∘ small) P hl hG ht (B ∘ lab) hinj hf hg hc
    (fun i => hr (lab i)) hd hx hy).trans
    (P.val_le_of_res (ideal_restrict l G t U f g B ord v hv lab small full h4))

end Singmaster.Growing.Price
