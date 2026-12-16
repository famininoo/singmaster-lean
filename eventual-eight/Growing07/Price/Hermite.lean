import Singmaster.OrdSelector
import Singmaster.OrdSelectors
import Growing07.ProbeIndex
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open MvPolynomial
open scoped Classical

variable {σ K : Type} [Field K]

/-! # Cartesian Hermite interpolation in arbitrary characteristic

Orders are **coordinatewise**. Working with Hasse coefficients, not
derivatives, costs exactly `(r+1)·numberOfPoints` monomials per free
axis; all other axes have just `r+1` monomials.
-/

def BoxMatch (r : ℕ) (F G : MvPolynomial σ K) : Prop :=
  ∀ d : σ →₀ ℕ, (∀ i, d i ≤ r) → F.coeff d = G.coeff d

variable {r : ℕ} {F G P Q : MvPolynomial σ K}

lemma BoxMatch.mul (h : BoxMatch r F G) (h' : BoxMatch r P Q) :
    BoxMatch r (F*P) (G*Q) := by
  intro d hd
  refine (coeff_mul F P d).trans (Eq.trans ?_ (coeff_mul G Q d).symm)
  apply Finset.sum_congr rfl
  intro p hp
  have hm := Finset.mem_antidiagonal.mp hp
  have ha : ∀ i, p.1 i + p.2 i = d i := fun i => DFunLike.congr_fun hm i
  exact congrArg₂ (· * ·) (h p.1 (fun i => by have := ha i; have := hd i; omega))
    (h' p.2 (fun i => by have := ha i; have := hd i; omega))

lemma BoxMatch.mul_right (h : BoxMatch r F G) (P : MvPolynomial σ K) :
    BoxMatch r (F*P) (G*P) :=
  h.mul (fun _ _ => rfl)

lemma BoxMatch.prod {ι : Type} (s : Finset ι) (f g : ι → MvPolynomial σ K)
    (h : ∀ i, BoxMatch r (f i) (g i)) :
    BoxMatch r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fun _ _ => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

lemma BoxMatch.of_dvd (i : σ) (h : X i ^ (r+1) ∣ F - G) : BoxMatch r F G := by
  obtain ⟨Q,hQ⟩ := h
  intro d hd
  rw [← sub_eq_zero,← coeff_sub_apply,hQ,mul_comm,X_pow_eq_monomial]
  refine (coeff_mul_monomial' d (Finsupp.single i (r+1)) (1 : K) Q).trans ?_
  exact ite_eq_right (mt Finsupp.single_le_iff.mp (Nat.not_lt.mpr (hd i)))

lemma polynomial_hermite (S : Finset K) {a : K} (ha : a ∈ S) (h r : ℕ) :
    ∃ P : Polynomial K, P.natDegree < S.card * (r+1) ∧
      ∀ b ∈ S, (Polynomial.X-Polynomial.C b)^(r+1) ∣
        P - (if b=a then (Polynomial.X-Polynomial.C a)^h else 0) := by
  obtain ⟨L,_,hL⟩ := exists_polynomial_selector S a r
  let D (b : K) := (Polynomial.X-Polynomial.C b)^(r+1)
  let R := ∏ b ∈ S, D b
  have hm : R.Monic := Polynomial.monic_prod_of_monic _ _ (fun b _ =>
    (Polynomial.monic_X_sub_C b).pow _)
  have hd : R.natDegree = S.card*(r+1) := by
    rw [Polynomial.natDegree_prod_of_monic S D (fun b _ => (Polynomial.monic_X_sub_C b).pow _)]
    simp [D,Polynomial.natDegree_pow]
  have hn : R ≠ 1 := by
    intro h
    have hpos : 0 < S.card * (r+1) := Nat.mul_pos (Finset.card_pos.mpr ⟨a,ha⟩) (by omega)
    rw [h,Polynomial.natDegree_one] at hd
    omega
  let Q := (Polynomial.X-Polynomial.C a)^h
  refine ⟨L * Q %ₘ R, hd ▸ Polynomial.natDegree_modByMonic_lt _ hm hn,?_⟩
  intro b hb
  have hdv := (Finset.dvd_prod_of_mem D hb).trans (Polynomial.dvd_modByMonic_sub (L*Q) R)
  have he := dvd_mul_of_dvd_left (hL b hb) Q
  rw [sub_mul] at he
  have hh := dvd_add hdv he
  rw [sub_add_sub_cancel] at hh
  split <;> rename_i h' <;> simpa [h',Q,D] using hh

variable [Fintype σ]

lemma axis_hermite (i : σ) (S : Finset K) {a : K} (ha : a ∈ S) (h r : ℕ) :
    ∃ P : MvPolynomial σ K, degreeOf i P < S.card * (r+1) ∧
      (∀ j ≠ i, degreeOf j P = 0) ∧
      ∀ z : σ → K, z i ∈ S →
        BoxMatch r (translate z P) (if z i = a then X i ^ h else 0) := by
  obtain ⟨f,hf,hv⟩ := polynomial_hermite S ha h r
  let A : Polynomial K →ₐ[K] MvPolynomial σ K := Polynomial.aeval (X i)
  have hdeg (j : σ) : degreeOf j (A f) ≤ if i = j then f.natDegree else 0 := by
    rw [degreeOf_le_iff]
    intro m hm
    let w : σ → ℝ := fun k => if k=j then 1 else 0
    have h := deg_polynomial_aeval_X w i (by dsimp [w]; split <;> simp) f le_rfl m hm
    dsimp only at h
    rw [Finsupp.weight_eq_sum] at h
    simp [w,nsmul_eq_mul] at h
    split <;> rename_i he <;> simpa [he] using h
  refine ⟨A f,lt_of_le_of_lt (by simpa using hdeg i) hf,?_,?_⟩
  · intro j hj
    simpa [Ne.symm hj] using hdeg j
  intro z hz
  refine BoxMatch.of_dvd i ?_
  obtain ⟨R,he⟩ := hv _ hz
  have hm := congrArg (fun P => translate z (A P)) he
  have hs (b : K) : A (Polynomial.X-Polynomial.C b) = X i - C b := by
    simp [A,algebraMap_eq]
  refine ⟨translate z (A R),?_⟩
  split <;> rename_i h' <;>
    simpa [h',map_sub,map_mul,map_pow,hs,translate_X] using hm

/-- Select a prescribed Taylor monomial on a rectangular box at one
center and make the whole rectangle vanish at all other centers. S i
need only contain the target coordinate; a single separating axis
suffices for each competing center. -/
theorem box_selector {A : Type} (z : A → σ → K) (a : A) (r : ℕ) (m : σ →₀ ℕ)
    (S : σ → Finset K) (hS : ∀ i, z a i ∈ S i)
    (hsep : ∀ b, b ≠ a → ∃ i, z b i ∈ S i ∧ z b i ≠ z a i) :
    ∃ F : MvPolynomial σ K, (∀ d ∈ F.support, ∀ i, d i < (S i).card * (r+1)) ∧
      ∀ b : A, BoxMatch r (translate (z b) F) (if b=a then monomial m 1 else 0) := by
  choose f hf hn hc using fun i => axis_hermite i (S i) (hS i) (m i) r
  refine ⟨∏ i, f i,?_,?_⟩
  · intro d hd i
    have hdeg : degreeOf i (∏ j, f j) < (S i).card * (r+1) := by
      refine (degreeOf_prod_le i Finset.univ f).trans_lt ?_
      rw [Finset.sum_eq_single i (fun j _ hj => hn j i (Ne.symm hj)) (by simp)]
      exact hf i
    exact (degreeOf_lt_iff (Finset.card_pos.mpr ⟨z a i,hS i⟩ |>.trans_le
      (Nat.le_mul_of_pos_right _ (by omega)))).mp hdeg d hd
  intro b
  rw [map_prod]
  by_cases he : b = a
  · subst b
    rw [ite_eq_left rfl]
    have hmono : (monomial m 1 : MvPolynomial σ K) = ∏ i, X i ^ m i := by
      rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype m _ (by simp)]
    rw [hmono]
    exact BoxMatch.prod _ _ _ fun i => by simpa using hc i (z a) (hS i)
  · rw [ite_eq_right he]
    obtain ⟨i,hi,hne⟩ := hsep b he
    have hi' : BoxMatch r (translate (z b) (f i)) 0 := by simpa [hne] using hc i (z b) hi
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simpa only [zero_mul] using hi'.mul_right
      (∏ j ∈ Finset.univ.erase i, translate (z b) (f j))

open Probes

variable {k : ℕ} {U : Fin 2 → ℕ}

abbrev RectAdmits (U : Fin 2 → ℕ) (k r : ℕ) (T : Finset (Vars k →₀ ℕ)) : Prop :=
  ∀ a : Vars k →₀ ℕ, (∀ i, a (x i) < U i * (r+1)) → (∀ i, a (y i) ≤ r) →
    a theta ≤ r → (∀ i, a (digit i) ≤ r) → a ∈ T

theorem rect_selector (T : Finset (Vars k →₀ ℕ)) (hT : RectAdmits U k r T)
    (z : Labels U → Vars k → K) (X : ∀ i, Fin (U i) → K)
    (hinj : ∀ i, Function.Injective (X i)) (hX : ∀ a i, z a (x i) = X i (a i))
    (a : Labels U) (m : Idx k r) :
    ∃ F : MvPolynomial (Vars k) K, F.support ⊆ T ∧
      ∀ (b : Labels U) (h : Idx k r),
        (translate (z b) F).coeff (multi h) = if a=b ∧ m=h then 1 else 0 := by
  let S : Vars k → Finset K
    | .inl (.inl i) => Finset.univ.image (X i)
    | j => {z a j}
  have hx (i : Fin 2) : (S (x i)).card = U i := by
    simp [x,S,Finset.card_image_of_injective _ (hinj i)]
  have ha : ∀ i, z a i ∈ S i := by
    rintro ((i|i)|j)
    · change z a (x i) ∈ Finset.univ.image (X i)
      exact Finset.mem_image.mpr ⟨a i,Finset.mem_univ _,(hX a i).symm⟩
    all_goals simp [S]
  have hsep : ∀ b : Labels U, b ≠ a → ∃ i, z b i ∈ S i ∧ z b i ≠ z a i := by
    intro b hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    refine ⟨x i, Finset.mem_image.mpr ⟨b i,Finset.mem_univ _,(hX b i).symm⟩,?_⟩
    rw [hX,hX]
    exact (hinj i).ne hi
  obtain ⟨F,hF,hc⟩ := box_selector z a r (multi m) S ha hsep
  refine ⟨F,?_,?_⟩
  · intro d hd
    exact hT d (fun i => by simpa only [hx] using hF _ hd (x i))
      (fun i => by simpa [S,y] using hF _ hd (y i))
      (by simpa [S,theta] using hF _ hd theta)
      (fun i => by simpa [S,digit] using hF _ hd (digit i))
  intro b h
  refine (hc b _ (fun i => by simpa using (h i).isLt)).trans ?_
  by_cases he : b = a
  · subst b
    simp [coeff_monomial,multi_injective.eq_iff]
  · simp [he,Ne.symm he]

/-- Independence of the small ordinary monomial columns, over any field.
No assumption on the non-X coordinates of the labels is required. -/
theorem col_linearIndependent_of_rect (T : Finset (Vars k →₀ ℕ)) (hT : RectAdmits U k r T)
    (z : Labels U → Vars k → K) (X : ∀ i, Fin (U i) → K)
    (hinj : ∀ i, Function.Injective (X i)) (hX : ∀ a i, z a (x i) = X i (a i)) :
    LinearIndependent K (fun q : Labels U × Idx k r => fun j : T =>
      (translate (z q.1) (monomial j.val 1)).coeff (multi q.2)) := by
  apply Fintype.linearIndependent_iff.mpr
  rintro c h ⟨a,m⟩
  obtain ⟨F,hF,hc⟩ := rect_selector T hT z X hinj hX a m
  have pair (q : Labels U × Idx k r) :
      (translate (z q.1) F).coeff (multi q.2) = ∑ j : T,
        F.coeff j.val * (translate (z q.1) (monomial j.val 1)).coeff (multi q.2) := by
    have he : F = ∑ j ∈ T, monomial j (F.coeff j) :=
      F.as_sum.trans (Finset.sum_subset hF (fun i _ hi => by simp [notMem_support_iff.mp hi]))
    rw [Finset.sum_coe_sort T (fun j =>
      F.coeff j * (translate (z q.1) (monomial j 1)).coeff (multi q.2))]
    conv_lhs => rw [he,map_sum,coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← coeff_C_mul_apply,← translate_C (z q.1) (F.coeff i),← map_mul,C_mul_monomial,mul_one]
  have hz : ∑ q : Labels U × Idx k r,
      c q * (translate (z q.1) F).coeff (multi q.2) = 0 := by
    simp_rw [pair, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrFun h i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    simp_rw [mul_left_comm (c _) (F.coeff _)]
    rw [← Finset.mul_sum,hi,mul_zero]
  rw [Finset.sum_eq_single (a,m)] at hz
  · simpa [hc] using hz
  · rintro ⟨b,t⟩ _ hne
    have hn : ¬ (a=b ∧ m=t) := fun h => hne (Prod.ext h.1 h.2).symm
    simp [hc,hn]
  · simp

end Singmaster.Growing.Price
