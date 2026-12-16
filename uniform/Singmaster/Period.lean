import Singmaster.Translation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Singmaster
open MvPolynomial
variable {K : Type*} [Field K]

private def pair (x y : K) (i : Fin 2) : K := if i = 0 then x else y

private noncomputable def lineHom (u v x y : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i => Polynomial.C (pair x y i) +
    Polynomial.C (pair u v i) * Polynomial.X)

private theorem line_degree (u v x y : K) (P : MvPolynomial (Fin 2) K) :
    (lineHom u v x y P).natDegree ≤ P.totalDegree := by
  classical
  have hh : lineHom u v x y P =
      ∑ s ∈ P.support, lineHom u v x y (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hh]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [lineHom, monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
    Finsupp.prod, map_prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans (le_totalDegree hs)
  intro j _
  rw [map_pow, MvPolynomial.aeval_X]
  refine Polynomial.natDegree_pow_le.trans ?_
  have hd : (Polynomial.C (pair x y j) + Polynomial.C (pair u v j) *
      Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  simpa using Nat.mul_le_mul_left (s j) hd

private theorem line_zero (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v x y : K) (P : MvPolynomial (Fin 2) K)
    (hD : P.totalDegree < p) (hT : shift₂ u v P = P)
    (hZ : MvPolynomial.eval (pair x y) P = 0) : lineHom u v x y P = 0 := by
  have hiter (n : ℕ) : shift₂ (n • u) (n • v) P = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, ← shift₂_add, hT, ih]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (ι := Fin p) (f := fun n => (n.val : K))
  · intro i j hij
    apply Fin.ext
    have h := (CharP.cast_eq_iff_mod_eq K p).mp hij
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h
  · intro n
    have hh : (Polynomial.aeval (n.val : K)).comp (lineHom u v x y) =
        (MvPolynomial.aeval (pair x y)).comp (shift₂ (n.val • u) (n.val • v)).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        (simp [lineHom, pair, nsmul_eq_mul]; ring)
    have he := DFunLike.congr_fun hh P
    change Polynomial.eval (n.val : K) (lineHom u v x y P) =
      MvPolynomial.eval (pair x y) (shift₂ (n.val • u) (n.val • v) P) at he
    rw [he, hiter, hZ]
  · simpa using (line_degree u v x y P).trans_lt hD

private theorem dvd_aeval_sub {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : Type*} (L : A) (f g : s → A) (hfg : ∀ i, L ∣ f i - g i)
    (P : MvPolynomial s R) :
    L ∣ MvPolynomial.aeval f P - MvPolynomial.aeval g P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have h := dvd_add (dvd_mul_of_dvd_right (hfg i) (MvPolynomial.aeval f P))
      (dvd_mul_of_dvd_left hP (g i))
    convert h using 1; ring

/-- An invariant polynomial of degree below the characteristic contains
the line through each of its zeros in the translation direction. -/
theorem period_line_dvd (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v x y : K) (hn : u ≠ 0 ∨ v ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hD : P.totalDegree < p) (hT : shift₂ u v P = P)
    (hZ : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P = 0) :
    C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y) ∣ P := by
  obtain ⟨a,b,hab⟩ : ∃ a b : K, a*u+b*v = 1 := by
    rcases hn with hu | hv
    · exact ⟨u⁻¹, 0, by simp [hu]⟩
    · exact ⟨0, v⁻¹, by simp [hv]⟩
  let L : MvPolynomial (Fin 2) K := C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y)
  let t : MvPolynomial (Fin 2) K := C a * (X 0 - C x) + C b * (X 1 - C y)
  let f : Fin 2 → MvPolynomial (Fin 2) K := fun i => C (pair x y i) + C (pair u v i) * t
  have hf : (Polynomial.aeval t).comp (lineHom u v x y) = MvPolynomial.aeval f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineHom, f, algebraMap_eq]
  have hz : MvPolynomial.aeval f P = 0 := by
    rw [← DFunLike.congr_fun hf P]
    change Polynomial.aeval t (lineHom u v x y P) = 0
    rw [line_zero p u v x y P hD hT hZ, map_zero]
  have hd : ∀ i : Fin 2, L ∣ f i - X i := by
    have hC := congrArg (C (σ := Fin 2)) hab
    simp only [map_add, map_mul, map_one] at hC
    intro i
    fin_cases i
    · refine ⟨-C b, ?_⟩
      change C x + C u * t - (X (0 : Fin 2)) = L * -C b
      simp only [t, L, map_add, map_mul, map_neg]
      linear_combination (X (0 : Fin 2) - C x) * hC
    · refine ⟨C a, ?_⟩
      change C y + C v * t - (X (1 : Fin 2)) = L * C a
      simp only [t, L, map_add, map_mul, map_neg]
      linear_combination (X (1 : Fin 2) - C y) * hC
  have hh := dvd_aeval_sub L f X hd P
  rw [hz, MvPolynomial.aeval_X_left_apply, zero_sub, dvd_neg] at hh
  exact hh

theorem period_line_associated (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v x y : K) (hn : u ≠ 0 ∨ v ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hD : P.totalDegree < p) (hT : shift₂ u v P = P)
    (hZ : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P = 0)
    (hirr : Irreducible P) :
    Associated P (C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y)) := by
  let L : MvPolynomial (Fin 2) K := C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y)
  have hnU : ¬ IsUnit L := by
    intro h
    have h' := h.map (MvPolynomial.eval (pair x y))
    have hL : MvPolynomial.eval (pair x y) L = 0 := by simp [L, pair]
    rw [hL] at h'
    simp at h'
  obtain ⟨Q,hQ⟩ : L ∣ P := period_line_dvd p u v x y hn P hD hT hZ
  have hQU : IsUnit Q := (hirr.isUnit_or_isUnit hQ).resolve_left hnU
  obtain ⟨U,hU⟩ := hQU
  exact (show Associated L P from ⟨U, hU ▸ hQ.symm⟩).symm

end Singmaster
