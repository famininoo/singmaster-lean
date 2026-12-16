import Singmaster.Translation
import Singmaster.LocalLength
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.CharP.Basic

open scoped BigOperators
namespace Singmaster
open MvPolynomial

variable {K : Type*} [Field K]

noncomputable def pointIdeal (x y : K) : Ideal (MvPolynomial (Fin 2) K) :=
  RingHom.ker (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y))

noncomputable def gridFactor (K : Type*) [Field K] (i : Fin 2) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  ∏ r ∈ Finset.range m, (X i - C (r:K))

theorem mem_pointIdeal {x y : K} {P : MvPolynomial (Fin 2) K} :
    P ∈ pointIdeal x y ↔ MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P = 0 :=
  Iff.rfl

theorem eval_shift₂ (x y u v : K) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) (shift₂ u v P) =
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x+u else y+v) P := by
  let L := (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y)).comp
    (shift₂ u v).toRingEquiv.toRingHom
  have he : L = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x+u else y+v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [L]
    · intro i
      fin_cases i <;> simp [L]
  exact DFunLike.congr_fun he P

theorem shift₂_mem_pointIdeal (x y u v : K) (P : MvPolynomial (Fin 2) K) :
    shift₂ u v P ∈ pointIdeal x y ↔ P ∈ pointIdeal (x+u) (y+v) := by
  rw [mem_pointIdeal, mem_pointIdeal, eval_shift₂]

theorem comap_shift₂_pointIdeal (x y u v : K) :
    (pointIdeal x y).comap (shift₂ u v).toRingEquiv.toRingHom =
      pointIdeal (x+u) (y+v) := by
  ext P
  exact shift₂_mem_pointIdeal x y u v P

theorem pointIdeal_eq_span (x y : K) :
    pointIdeal x y = Ideal.span ({X 0 - C x, X 1 - C y} : Set (MvPolynomial (Fin 2) K)) := by
  have hz : pointIdeal (0 : K) 0 = idealOfVars (Fin 2) K := by
    ext P
    rw [mem_pointIdeal]
    simp only [ite_self, eval_zero']
    rw [← pow_one (idealOfVars (Fin 2) K), mem_pow_idealOfVars_iff']
    constructor
    · intro h s hs
      have hs0 : s = 0 := (Finsupp.degree_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hs))
      simpa [hs0, constantCoeff_eq] using h
    · intro h
      simpa [constantCoeff_eq] using h 0 (by simp)
  have hp : pointIdeal (0 : K) 0 =
      Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) := by
    rw [hz]
    have hs : Set.range (X : Fin 2 → MvPolynomial (Fin 2) K) = {X 0, X 1} := by
      ext P
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    exact congrArg Ideal.span hs
  have hm : (pointIdeal (0 : K) 0).map (shift₂ (-x) (-y)).toRingEquiv.toRingHom =
      pointIdeal x y := by
    ext P
    rw [Ideal.mem_map_iff_of_surjective (shift₂ (-x) (-y)).toRingEquiv.toRingHom (shift₂ (-x) (-y)).surjective]
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      simpa using (shift₂_mem_pointIdeal x y (-x) (-y) Q).mpr (by simpa using hQ)
    · intro hP
      refine ⟨shift₂ x y P, ?_, ?_⟩
      · exact (shift₂_mem_pointIdeal 0 0 x y P).mpr (by simpa using hP)
      · simp [shift₂_add]
  rw [← hm, hp, Ideal.map_span]
  simp [Set.image_insert_eq, Set.image_singleton, sub_eq_add_neg]

private noncomputable def axisIdeal (i : Fin 2) (x : K) :=
  Ideal.span ({X i - C x} : Set (MvPolynomial (Fin 2) K))

private theorem axisIdeal_sup_eq_top (i : Fin 2) {x y : K} (h : x ≠ y) :
    axisIdeal i x ⊔ axisIdeal i y = ⊤ := by
  let J := axisIdeal i x ⊔ axisIdeal i y
  have hx : X i - C x ∈ J := (show axisIdeal i x ≤ J from le_sup_left) (Ideal.subset_span (by simp))
  have hy : X i - C y ∈ J := (show axisIdeal i y ≤ J from le_sup_right) (Ideal.subset_span (by simp))
  have hz := J.sub_mem hy hx
  have he : (X i - C y) - (X i - C x) = C (x-y) := by rw [map_sub]; abel
  rw [he] at hz
  exact Ideal.eq_top_of_isUnit_mem J hz ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map C)

private theorem pointIdeal_eq_sup (x y : K) :
    pointIdeal x y = axisIdeal 0 x ⊔ axisIdeal 1 y := by
  rw [pointIdeal_eq_span, axisIdeal, axisIdeal, ← Ideal.span_union]
  simpa using (Ideal.span_pair_comm (x := X 0 - C x) (y := X 1 - C y))

private theorem fin_val_cast_injective (p m : ℕ) [CharP K p] (hm : m ≤ p) :
    Function.Injective (fun i : Fin m => (i.val : K)) := by
  intro i j hij
  apply Fin.ext
  exact CharP.natCast_injOn_Iio K p (i.isLt.trans_le hm) (j.isLt.trans_le hm) hij

theorem grid_pointIdeals_pairwise (p m n : ℕ) [CharP K p] (hm : m ≤ p) (hn : n ≤ p) :
    Pairwise (fun a b : Fin m × Fin n =>
      pointIdeal (a.1.val : K) (a.2.val : K) ⊔ pointIdeal (b.1.val : K) (b.2.val : K) = ⊤) := by
  intro a b hab
  rw [pointIdeal_eq_sup, pointIdeal_eq_sup]
  apply top_unique
  by_cases he : a.1 = b.1
  · have hne : a.2 ≠ b.2 := fun h => hab (Prod.ext he h)
    have ht := axisIdeal_sup_eq_top (K := K) 1
      (fun h => hne (fin_val_cast_injective (K := K) p n hn h))
    rw [← ht]
    exact sup_le_sup le_sup_right le_sup_right
  · have ht := axisIdeal_sup_eq_top (K := K) 0
      (fun h => he (fin_val_cast_injective (K := K) p m hm h))
    rw [← ht]
    exact sup_le_sup le_sup_left le_sup_left

private theorem axisIdeal_iInf {p m : ℕ} [CharP K p] (hm : m ≤ p) (i : Fin 2) :
    (⨅ a : Fin m, axisIdeal i (a.val : K)) = Ideal.span ({gridFactor K i m} : Set _) := by
  rw [gridFactor, ← Ideal.prod_span_singleton]
  have hp : (∏ a : Fin m, axisIdeal i (a.val : K)) = ⨅ a : Fin m, axisIdeal i (a.val : K) := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun a : Fin m => axisIdeal i (a.val : K))
      (fun a _ b _ hab => Ideal.isCoprime_iff_sup_eq.mpr
        (axisIdeal_sup_eq_top i (fun h => hab (fin_val_cast_injective p m hm h)))))
  rw [← hp, Fin.prod_univ_eq_prod_range (fun a : ℕ => axisIdeal i (a : K))]
  rfl

private theorem sup_iInf_of_pairwise {A ι : Type*} [CommRing A] [Fintype ι]
    (J : Ideal A) (V : ι → Ideal A) (hV : Pairwise (fun i j => V i ⊔ V j = ⊤)) :
    (⨅ i, J ⊔ V i) = J ⊔ ⨅ i, V i := by
  apply le_antisymm
  · intro f hf
    simpa using crt_truncated_membership V hV J 1
      (fun i => by simpa using Ideal.mem_iInf.mp hf i)
  · refine le_iInf ?_
    intro i
    exact sup_le_sup_left (iInf_le V i) J

/-- The rectangular-grid ideal is generated by the two axis products. -/
theorem grid_pointIdeal_iInf (p m n : ℕ) [CharP K p] (hm : m ≤ p) (hn : n ≤ p) :
    (⨅ a : Fin m × Fin n, pointIdeal (a.1.val : K) (a.2.val : K)) =
      Ideal.span ({gridFactor K 0 m, gridFactor K 1 n} : Set _) := by
  rw [iInf_prod]
  simp only [pointIdeal_eq_sup]
  simp_rw [sup_iInf_of_pairwise _ (fun b : Fin n => axisIdeal 1 (b.val : K))
    (fun a b hab => axisIdeal_sup_eq_top 1 (fun he => hab (fin_val_cast_injective p n hn he)))]
  rw [axisIdeal_iInf hn]
  simp_rw [sup_comm (axisIdeal 0 _)]
  rw [sup_iInf_of_pairwise _ (fun a : Fin m => axisIdeal 0 (a.val : K))
    (fun a b hab => axisIdeal_sup_eq_top 0 (fun he => hab (fin_val_cast_injective p m hm he))),
    axisIdeal_iInf hm, sup_comm, ← Ideal.span_union]
  simpa using (Ideal.span_pair_comm (x := gridFactor K 1 n) (y := gridFactor K 0 m))

end Singmaster
