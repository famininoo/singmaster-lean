import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Singmaster.Pair
open Polynomial Finset Set

def col (d : ℕ) : ℚ[X] :=
  C (d.factorial:ℚ)⁻¹ * (∏ i ∈ Finset.range d, (X - C (i:ℚ)))

theorem col_deg (d : ℕ) : (col d).natDegree = d := by
  rw [col, natDegree_C_mul (inv_ne_zero (by positivity)),
    natDegree_prod_of_monic (Finset.range d) (fun i => X - C (i:ℚ)) (fun i _ => monic_X_sub_C (i:ℚ))]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one]

theorem col_eval {d x : ℕ} (h : d ≤ x) : (col d).eval (x:ℚ) = (x.choose d : ℚ) := by
  have hf : (∏ i ∈ Finset.range d, ((x:ℚ) - (i:ℚ))) = (x.descFactorial d : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans h)]
  simp only [col, eval_mul, eval_C, eval_prod, eval_sub, eval_X, hf]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (d.factorial:ℚ) ≠ 0), one_mul]

theorem col_value {R : Type} [Field R] [CharZero R] (d : ℕ) (x : R) :
    aeval x (col d) = (d.factorial:R)⁻¹ * (∏ i ∈ Finset.range d, (x - (i:R))) := by
  simp [col, map_prod]

theorem col_root {R : Type} [Field R] [CharZero R] {d i : ℕ} (hi : i < d) :
    aeval (i:R) (col d) = 0 := by
  rw [col_value, Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self (i:R)), mul_zero]

theorem col_recur_right (j : ℕ) (y : ℝ) :
    aeval y (col (j+1)) = aeval y (col j) * (y-j) / (j+1) := by
  rw [col_value, col_value, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem col_recur_left (j : ℕ) (y : ℝ) :
    aeval y (col (j+1)) = aeval (y-1) (col j) * y / (j+1) := by
  have hp : (∏ i ∈ Finset.range (j+1), (y-(i:ℝ))) =
      (∏ i ∈ Finset.range j, ((y-1)-(i:ℝ))) * y := by
    rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_succ]
    ring
  rw [col_value, col_value, hp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem envelope_step {j : ℕ} {C : ℝ} (hj : 2 ≤ j) (hC : 0 < C)
    (hold : ∀ y ∈ Set.Icc (0:ℝ) ((j:ℝ)-1), |aeval y (col j)| ≤ C)
    (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (j:ℝ)) : |aeval y (col (j+1))| < C := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  by_cases h : y ≤ (j:ℝ)-1
  · have hn : y-(j:ℝ) ≤ 0 := by linarith
    rw [col_recur_right, abs_div, abs_mul, abs_of_nonpos hn,
      abs_of_pos (by positivity : (0:ℝ)<(j:ℝ)+1), div_lt_iff₀ (by positivity)]
    have hf : -(y-(j:ℝ)) < (j:ℝ)+1 := by linarith [hy.1]
    exact ((mul_le_mul_of_nonneg_right (hold y ⟨hy.1,h⟩) (by linarith)).trans_lt
      (mul_lt_mul_of_pos_left hf hC))
  · rw [col_recur_left, abs_div, abs_mul, abs_of_nonneg hy.1,
      abs_of_pos (by positivity : (0:ℝ)<(j:ℝ)+1), div_lt_iff₀ (by positivity)]
    have hy' : y-1 ∈ Set.Icc (0:ℝ) ((j:ℝ)-1) :=
      ⟨by linarith, by linarith [hy.2]⟩
    have hf : y < (j:ℝ)+1 := by linarith [hy.2]
    exact ((mul_le_mul_of_nonneg_right (hold _ hy') hy.1).trans_lt
      (mul_lt_mul_of_pos_left hf hC))

theorem envelope {d e : ℕ} {C : ℝ} (hd : 2 ≤ d) (he : d < e) (hC : 0 < C)
    (hold : ∀ y ∈ Set.Icc (0:ℝ) ((d:ℝ)-1), |aeval y (col d)| ≤ C)
    (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) ((e:ℝ)-1)) : |aeval y (col e)| < C := by
  have hN (j : ℕ) (hj : d ≤ j) :
      ∀ w ∈ Set.Icc (0:ℝ) ((j:ℝ)-1), |aeval w (col j)| ≤ C := by
    induction j, hj using Nat.le_induction with
    | base => exact hold
    | succ j hj ih =>
      intro w hw
      have hw' : w ∈ Set.Icc (0:ℝ) (j:ℝ) := by simpa using hw
      exact (envelope_step (hd.trans hj) hC ih w hw').le
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, e = j+1 := ⟨e-1, by omega⟩
  exact envelope_step (by omega) hC (hN j (by omega)) y (by simpa using hy)

theorem deriv_col (d : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => aeval y (col d)) x = aeval x (derivative (col d)) := by
  simp_rw [aeval_def, eval₂_eq_eval_map]
  rw [Polynomial.deriv, derivative_map]

theorem continuous_col (d : ℕ) : Continuous (fun y : ℝ => aeval y (col d)) := by
  simp_rw [aeval_def, eval₂_eq_eval_map]
  exact Polynomial.continuous _

theorem aeval_ofReal_col (p : ℚ[X]) (x : ℝ) :
    aeval (x:ℂ) p = ((aeval x p : ℝ):ℂ) := by
  simp only [aeval_def, eval₂_eq_eval_map]
  have hm : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  conv_lhs => rw [← hm, ← Polynomial.map_map]
  exact Polynomial.eval_map_apply Complex.ofRealHom _

theorem exists_critical_max {d : ℕ} (hd : 2 ≤ d) :
    ∃ u:ℝ, aeval u (derivative (col d)) = 0 ∧
      0 < |aeval u (col d)| ∧
      ∀ y ∈ Set.Icc (0:ℝ) ((d:ℝ)-1), |aeval y (col d)| ≤ |aeval u (col d)| := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hh : (1/2:ℝ) ∈ Set.Icc (0:ℝ) ((d:ℝ)-1) := ⟨by norm_num,by linarith⟩
  have hhalf : aeval (1/2:ℝ) (col d) ≠ 0 := by
    rw [col_value]
    refine mul_ne_zero (inv_ne_zero (by positivity)) (Finset.prod_ne_zero_iff.mpr ?_)
    intro i _
    apply sub_ne_zero.mpr
    by_cases hi : i=0
    · simp [hi]
    · have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      linarith
  have hc : Continuous (fun y : ℝ => |aeval y (col d)|) := (continuous_col d).abs
  obtain ⟨u, hu, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨_, hh⟩ hc.continuousOn
  have hmax' (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) ((d:ℝ)-1)) :
      |aeval y (col d)| ≤ |aeval u (col d)| := hmax hy
  have hab : 0 < |aeval u (col d)| := (abs_pos.mpr hhalf).trans_le (hmax' _ hh)
  have huL : 0 < u := by
    by_contra! h
    have hu0 := le_antisymm h hu.1
    have hz : aeval (0:ℝ) (col d) = 0 := by exact_mod_cast (col_root (R:=ℝ) (i:=0) (by omega))
    rw [hu0,hz,abs_zero] at hab
    exact (lt_irrefl 0) hab
  have huR : u < (d:ℝ)-1 := by
    by_contra! h
    have hu0 := le_antisymm hu.2 h
    have hz := col_root (R:=ℝ) (d:=d) (i:=d-1) (by omega)
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one] at hz
    rw [hu0,hz,abs_zero] at hab
    exact (lt_irrefl 0) hab
  refine ⟨u, ?_,hab,hmax'⟩
  have huN := Icc_mem_nhds huL huR
  have huv : aeval u (col d) ≠ 0 := abs_pos.mp hab
  rcases lt_or_gt_of_ne huv with hn|hp
  · have hm : IsMinOn (fun y : ℝ => aeval y (col d)) (Set.Icc 0 ((d:ℝ)-1)) u := by
      intro y hy
      have hv := hmax' y hy
      rw [abs_of_neg hn] at hv
      exact neg_le_neg_iff.mp ((neg_le_abs (aeval y (col d) : ℝ)).trans hv)
    rw [← deriv_col]
    exact (hm.isLocalMin huN).deriv_eq_zero
  · have hm : IsMaxOn (fun y : ℝ => aeval y (col d)) (Set.Icc 0 ((d:ℝ)-1)) u := by
      intro y hy
      have hv := hmax' y hy
      rw [abs_of_pos hp] at hv
      exact (le_abs_self _).trans hv
    rw [← deriv_col]
    exact (hm.isLocalMax huN).deriv_eq_zero

open scoped Classical in
theorem derivative_real_roots {e : ℕ} (he : 2 ≤ e) {v : ℂ}
    (hv : aeval v (derivative (col e)) = 0) :
    ∃ y:ℝ, v = (y:ℂ) ∧ y ∈ Set.Icc (0:ℝ) ((e:ℝ)-1) := by
  let P := derivative (col e)
  have hP : P ≠ 0 := Polynomial.derivative_ne_zero.mpr (by rw [col_deg]; omega)
  have hx (i : Fin (e-1)) :
      ∃ y ∈ Set.Ioo (i.val:ℝ) (i.val+1),
        aeval y (derivative (col e)) = 0 := by
    have h₂ : i.val+1 < e := by have := i.isLt; omega
    have h₁ : i.val < e := Nat.lt_of_succ_lt h₂
    have hlt : (i.val:ℝ) < (i.val:ℝ)+1 := by linarith
    have hr₁ := col_root (R:=ℝ) h₁
    have hr₂ := col_root (R:=ℝ) h₂
    rw [Nat.cast_add,Nat.cast_one] at hr₂
    obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero hlt (continuous_col e).continuousOn
      (hr₁.trans hr₂.symm)
    exact ⟨y,hy,(deriv_col e y).symm.trans hdy⟩
  choose y hy hdy using hx
  have hi : Function.Injective (fun i : Fin (e-1) => (y i:ℂ)) := by
    intro i j hij
    have heq := Complex.ofReal_inj.mp hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
      linarith [(hy i).2,(hy j).1]
    · exact Fin.ext h
    · have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
      linarith [(hy i).1,(hy j).2]
  let E : Fin (e-1) ↪ ℂ := ⟨fun i => (y i:ℂ),hi⟩
  let S := Finset.univ.map E
  let T := (P.aroots ℂ).toFinset
  have hS : S ⊆ T := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    have hi' : E i ∈ P.rootSet ℂ := by
      rw [mem_rootSet_of_ne hP]
      change aeval (y i:ℂ) (derivative (col e)) = 0
      rw [aeval_ofReal_col,hdy,Complex.ofReal_zero]
    rw [rootSet_def] at hi'
    exact hi'
  have hcS : S.card = e-1 := by simp [S]
  have hcT : T.card ≤ e-1 := by
    have h := ncard_rootSet_le P ℂ
    rw [rootSet_def,Set.ncard_coe_finset] at h
    exact h.trans (by simpa only [P,col_deg] using Polynomial.natDegree_derivative_le (col e))
  have hST : S = T := Finset.eq_of_subset_of_card_le hS (by rw [hcS]; exact hcT)
  have hvT : v ∈ T := by
    have h := (mem_rootSet_of_ne hP).mpr hv
    rw [rootSet_def] at h
    exact h
  obtain ⟨i,_,hi'⟩ := Finset.mem_map.mp (hST.symm ▸ hvT)
  refine ⟨y i,hi'.symm,⟨?_,?_⟩⟩
  · exact (Nat.cast_nonneg i.val).trans (hy i).1.le
  · have hen : i.val+1+1 ≤ e := by have := i.isLt; omega
    have her : (i.val:ℝ)+1+1 ≤ e := by exact_mod_cast hen
    linarith [(hy i).2]

theorem critical {d e : ℕ} (hd:2≤d) (he:d<e) :
    ∃ u:ℝ, aeval u (derivative (col d))=0 ∧
      ∀ v:ℂ, aeval v (derivative (col e))=0 →
        aeval v (col e) ≠ ((aeval u (col d):ℝ):ℂ) := by
  obtain ⟨u,hu,hC,hmax⟩ := exists_critical_max hd
  refine ⟨u,hu,?_⟩
  intro v hv
  obtain ⟨y,rfl,hy⟩ := derivative_real_roots (by omega) hv
  have h := envelope hd he hC hmax y hy
  rw [aeval_ofReal_col]
  intro heq
  rw [Complex.ofReal_inj.mp heq] at h
  exact (lt_irrefl _) h

theorem critical_alg {d e : ℕ} (hd : 2 ≤ d) (he : d < e) :
    ∃ u : algebraicClosure ℚ ℂ, aeval u (derivative (col d)) = 0 ∧
      ∀ v : algebraicClosure ℚ ℂ, aeval v (derivative (col e)) = 0 →
        aeval v (col e) ≠ aeval u (col d) := by
  obtain ⟨u, hu, hs⟩ := critical hd he
  have huc : aeval (u:ℂ) (derivative (col d)) = 0 := by
    rw [aeval_ofReal_col,hu,Complex.ofReal_zero]
  have hp : derivative (col d) ≠ 0 := Polynomial.derivative_ne_zero.mpr (by rw [col_deg]; omega)
  let K := algebraicClosure ℚ ℂ
  let x : K := ⟨(u:ℂ),mem_algebraicClosure_iff.mpr ⟨_,hp,huc⟩⟩
  refine ⟨x,?_,?_⟩
  · apply K.val.injective
    change K.val (aeval x (derivative (col d))) = K.val 0
    rw [← Polynomial.aeval_algHom_apply K.val x, map_zero]
    exact huc
  · intro v hv h
    have hvc : aeval (K.val v) (derivative (col e)) = 0 := by
      rw [Polynomial.aeval_algHom_apply,hv,map_zero]
    apply hs (K.val v) hvc
    rw [Polynomial.aeval_algHom_apply,h]
    exact (Polynomial.aeval_algHom_apply K.val x (col d)).symm.trans
      (aeval_ofReal_col (col d) u)

theorem critical_minpoly {d e : ℕ} (hd : 2 ≤ d) (he : d < e) :
    ∃ u : algebraicClosure ℚ ℂ, aeval u (derivative (col d)) = 0 ∧
      ∀ v : algebraicClosure ℚ ℂ, aeval v (derivative (col e)) = 0 →
        aeval (aeval v (col e)) (minpoly ℚ (aeval u (col d))) ≠ 0 := by
  obtain ⟨u, hu, hs⟩ := critical_alg hd he
  refine ⟨u,hu,?_⟩
  intro v hv heq
  have hint : IsIntegral ℚ (aeval u (col d)) :=
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) _).isIntegral
  obtain ⟨σ,hσ⟩ := (isConjRoot_of_aeval_eq_zero hint heq).exists_algEquiv
  have hvs : aeval (σ v) (derivative (col e)) = 0 := by
    rw [Polynomial.aeval_algHom_apply,hv,map_zero]
  exact hs (σ v) hvs (by rw [Polynomial.aeval_algHom_apply, hσ])

end Singmaster.Pair
