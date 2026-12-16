import Singmaster.GridIdeal

namespace Singmaster
open MvPolynomial
open scoped BigOperators Pointwise

variable {K : Type*} [Field K]

noncomputable def gridShifts (m n : ℕ) (B : MvPolynomial (Fin 2) K) :
    Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K :=
  fun h => shift₂ (h.1.val:K) (h.2.val:K) B

theorem pointIdeal_isMaximal (x y : K) : (pointIdeal x y).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨C a, eval_C _⟩

theorem gridFactor_mem_pointIdeal {m : ℕ} (r : Fin m) (y : K) :
    gridFactor K 0 m ∈ pointIdeal (r.val:K) y := by
  rw [mem_pointIdeal, gridFactor, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr r.isLt)
  simp

/-- Transport the truncated residual ideal from the chosen test point to a
grid point, with its weighted denominator lying in the full shift ideal. -/
theorem exists_shifted_residual_ideal {m n c M : ℕ}
    {B D : MvPolynomial (Fin 2) K} {G : Fin m × Fin n → MvPolynomial (Fin 2) K}
    (hG : ∀ i, shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B) = D * G i)
    (z r : Fin m × Fin n)
    (hJ : (pointIdeal (z.1.val:K) (z.2.val:K))^c ≤
      Ideal.span (Set.range G) ⊔ (pointIdeal (z.1.val:K) (z.2.val:K))^M) :
    let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
    ∃ J : Ideal (MvPolynomial (Fin 2) K),
      (pointIdeal (r.1.val:K) (r.2.val:K))^c ≤
        J ⊔ (pointIdeal (r.1.val:K) (r.2.val:K))^M ∧
      Ideal.span ({Q D} : Set _) * J ≤ Ideal.span (Set.range (gridShifts m n B)) := by
  dsimp only
  let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
  let f := Q.toRingEquiv.toRingHom
  let I := pointIdeal (r.1.val:K) (r.2.val:K)
  let I' := pointIdeal (z.1.val:K) (z.2.val:K)
  let J := (Ideal.span (Set.range G)).map f
  have hI : I.comap f = I' := by
    dsimp only [I,I',f,Q]
    rw [comap_shift₂_pointIdeal]
    congr 1 <;> ring_nf
  have hm : I'.map f = I := by
    rw [← hI]
    exact Ideal.map_comap_of_surjective f Q.surjective I
  refine ⟨J, ?_, ?_⟩
  · have hh := Ideal.map_mono (f := f) hJ
    change (I'^c).map f ≤ ((Ideal.span (Set.range G)) ⊔ I'^M).map f at hh
    rwa [Ideal.map_sup, Ideal.map_pow, Ideal.map_pow, hm] at hh
  · change Ideal.span ({Q D} : Set _) * (Ideal.span (Set.range G)).map f ≤ _
    rw [Ideal.map_span, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hy
    have he : Q D * f (G i) = Q (D * G i) := (map_mul Q D (G i)).symm
    change Q D * f (G i) ∈ Ideal.span (Set.range (gridShifts m n B))
    rw [he, ← hG i]
    apply Ideal.subset_span
    refine ⟨(⟨z.1.val+i.1.val+m-r.1.val, by have := z.1.isLt; have := i.1.isLt; omega⟩,
      ⟨z.2.val+i.2.val+n-r.2.val, by have := z.2.isLt; have := i.2.isLt; omega⟩), ?_⟩
    have h₀ : r.1.val ≤ z.1.val+i.1.val+m := by have := r.1.isLt; omega
    have h₁ : r.2.val ≤ z.2.val+i.2.val+n := by have := r.2.isLt; omega
    dsimp [gridShifts,Q]
    rw [shift₂_add, shift₂_add, Nat.cast_sub h₀, Nat.cast_sub h₁]
    push_cast
    congr 1 <;> ring_nf

end Singmaster
