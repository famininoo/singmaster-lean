import Singmaster.Roots.Budget

/-! Explicit bounds for the true tables and the integer excluding bad
primes.  Choosing B to dominate (8+a+3U)^(3U) costs only O(U log(a+U))
in its logarithm; no factorial appears in that exponent. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {s a U : ℕ} {B : ℝ}

def nodeSize (a U : ℕ) : ℝ := 8 + (a:ℝ) + 3*U

theorem nodeSize_big (a U : ℕ) : 3 ≤ nodeSize a U := by
  unfold nodeSize
  linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U]

theorem true_node_bound {u : ℕ} (hu : u < U) :
    1 + |(node a u:ℝ)| ≤ nodeSize a U := by
  unfold nodeSize
  linarith [node_bound a hu,Nat.cast_nonneg (α:=ℝ) U]

theorem true_grid_bound (ha : nodeSize a U ^ (3*U) ≤ B) :
    (1+(a:ℝ)+U)^U ≤ B := by
  have hle : 1+(a:ℝ)+U ≤ nodeSize a U := by
    unfold nodeSize
    linarith [Nat.cast_nonneg (α:=ℝ) U]
  exact ((pow_le_pow_left₀ (by positivity) hle _).trans
    (pow_le_pow_right₀ (by linarith [nodeSize_big a U]) (by omega : U ≤ 3*U))).trans ha

namespace Star
variable (S : Star a U)

theorem bound_quotient (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) :
    UL B 5 (grid 0 (3*U) /ₘ grid a U) := by
  have hn : 0 < (grid a U).natDegree := by rwa [natDegree_grid]
  let R := nodeSize a U
  have hR : 3 ≤ R := nodeSize_big a U
  have hr : 1 + U*((a:ℝ)+U) ≤ R^2 := by
    unfold R nodeSize
    nlinarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) U)]
  have hrev : Rev (grid a U) (grid a U).natDegree (R^2) := by
    rw [natDegree_grid]
    exact (rev_grid _ _).mono (by positivity) hr
  have hD := division_bound (monic_grid a U) hn hrev (by nlinarith) (natDegree_grid 0 (3*U)).le
  have hg : ul1 (grid 0 (3*U)) ≤ B := by
    apply (grid_bound _ _).trans
    apply le_trans _ ha
    apply pow_le_pow_left₀ (by positivity)
    unfold nodeSize
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hr₂ : (R^2)^(3*U) ≤ B^2 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by unfold nodeSize; positivity) ha _
  have hl := hb.hdeg (by omega : 3*U ≤ 8*U)
  have ht : (3:ℝ)^(3*U) ≤ B := (pow_le_pow_left₀ (by norm_num) hR _).trans ha
  have hb' := zero_le_one.trans hb.one
  exact ((le_add_of_nonneg_right (ul1_nonneg _)).trans hD).trans
    ((show ul1 (grid 0 (3*U)) * (R^2)^(3*U) * ((↑(3*U:ℕ):ℝ)+1) * 3^(3*U) ≤
      B * B^2 * B * B by gcongr).trans_eq (by ring))

theorem bound_V (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) : UL B 6 S.V := by
  rw [S.defn]
  apply (bound_quotient hU hb ha).add _ hb.two
  apply UL.raise (n:=1) _ hb.one (by decide)
  apply UL.given
  rw [ul1_C,Int.cast_natCast,Nat.abs_cast]
  have h := hb.hdeg (by have := S.small; omega : S.t ≤ 8*U)
  linarith

theorem bound_F (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) : UL B 7 S.F :=
  (UL.given ((grid_bound a U).trans (true_grid_bound ha))).mul (S.bound_V hU hb ha)

theorem bound_bad (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) : (S.bad:ℝ) ≤ B^(10*U) := by
  have h := (S.bound_F hU hb ha).deriv (hb.hdeg (by rw [S.degree_F hU];omega))
  have hd : (derivative S.F).natDegree ≤ 3*U :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans_eq (S.degree_F hU))
  have ht (u : ℕ) (hu : u ∈ range U) :
      (((derivative S.F).eval (node a u)).natAbs:ℝ) ≤ B^10 := by
    have he := norm_eval_le (derivative S.F)
      (le_add_of_nonneg_right (norm_nonneg (node a u:ℂ)))
      (le_add_of_nonneg_left zero_le_one) hd
    rw [show (node a u:ℂ) = Int.castRingHom ℂ (node a u) from rfl,eval_map_apply] at he
    simp only [Int.coe_castRingHom,Complex.norm_intCast] at he
    have ht' := (pow_le_pow_left₀ (by positivity) (true_node_bound (a:=a) (mem_range.mp hu)) _).trans ha
    rw [show (10:ℕ) = 9+1 by decide,pow_succ,← Int.cast_natCast (R:=ℝ),
      Int.natCast_natAbs, Int.cast_abs]
    exact he.trans (mul_le_mul h ht' (by positivity) ((ul1_nonneg _).trans h))
  rw [bad,Nat.cast_prod,pow_mul]
  exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ht).trans_eq (by simp)

end Star

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (i : Fin 2)
variable (A : Probes.Vars k → ℤ)

structure TrueSize (i : Fin 2) (s : ℕ) (B : ℝ) : Prop where
  scale : Newton.Scale s (D.U i) B
  nodes : nodeSize (D.a i) (D.U i)^(3*D.U i) ≤ B
  denom : |(D.c:ℝ)| ≤ B
  y : ∀ u < D.U i, (trueY (D.a i) (D.l i) (D.U i) u:ℝ) ≤ B

def Signs (A : Probes.Vars k → ℤ) : Prop := ∀ z, |(A z:ℝ)| ≤ 1

theorem bound_trueH (hA : Signs A) (h : D.TrueSize i s B) :
    UL B 5 (D.trueH A i) := by
  have hg := true_grid_bound h.nodes
  apply interpolate_bound h.scale h.denom _ hg
  apply val_bound h.scale (hA _) (hA _) _ (D.hU i) hg
  intro u hu
  rw [Int.cast_natCast,Nat.abs_cast]
  exact h.y u hu

theorem base_body (hA : Signs A) (h : D.TrueSize i s B) :
    Body (D.U i) B (D.baseChart A i) := by
  have hv := (D.S i).bound_V (D.hU i) h.scale h.nodes
  refine ⟨((D.S i).degree_F (D.hU i)).le, ((D.S i).degree_V (D.hU i)).le, ?_,
    (D.S i).bound_F (D.hU i) h.scale h.nodes,hv,hv.mul (D.bound_trueH i A hA h)⟩
  change ((D.S i).V * D.trueH A i).natDegree ≤ _
  apply natDegree_mul_le.trans
  rw [(D.S i).degree_V (D.hU i)]
  have hd : (D.trueH A i).natDegree ≤ D.U i-1 := degree_interpolate _ _ _ _
  omega

theorem base_bounds (hA : Signs A) (h : D.TrueSize i s B) :
    MvPolynomial.degreeOf 0 ((D.baseChannel A s).R i) ≤ Newton.cost s * D.U i ∧
    MvPolynomial.degreeOf 1 ((D.baseChannel A s).R i) ≤ Newton.cost s ∧
    ‖(D.baseChannel A s).R i‖ ≤ B^(20 * Newton.cost s) :=
  (D.base_body i A hA h).flat_bounds h.scale

theorem trueDen_bound (h : D.TrueSize i s B) (u : Probes.Labels D.U) :
    |(D.trueDen u i:ℝ)| ≤ B^17 := by
  have h0 : Signs (fun _ : Probes.Vars k => 0) := fun _ => by simp
  let x := node (D.a i) (u i).val
  have hx : (1 + ‖Int.castRingHom ℂ x‖)^(3 * D.U i) ≤ B := by
    rw [Int.coe_castRingHom, Complex.norm_intCast]
    exact (pow_le_pow_left₀ (by positivity) (true_node_bound (u i).isLt) _).trans h.nodes
  have he := (D.base_body i _ h0 h).den_eval h.scale (Int.castRingHom ℂ x) hx
  rw [eval_map_apply,Int.coe_castRingHom,Complex.norm_intCast] at he
  exact he

theorem bad_bound (h : D.TrueSize i s B) : ((D.S i).bad:ℝ) ≤ B^(10*D.U i) :=
  (D.S i).bound_bad (D.hU i) h.scale h.nodes

theorem offset_bound {R : ℝ} (hA : Signs A)
    {t : ℕ} {d : Fin (Probes.data k) → ℕ} (ht : (t:ℝ) ≤ R) (hd : ∀ j, (d j:ℝ) ≤ R) :
    |(D.offset A t d:ℝ)| ≤ |(D.c:ℝ)| * ((1+(Probes.data k:ℝ))*R) := by
  rw [offset, Int.cast_mul,abs_mul,Int.cast_add,Int.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have help (n : ℕ) (z : Probes.Vars k) (hn : (n:ℝ) ≤ R) :
      |((A z * n:ℤ):ℝ)| ≤ R := by
    rw [Int.cast_mul,abs_mul,Int.cast_natCast,Nat.abs_cast]
    exact (mul_le_of_le_one_left (by positivity) (hA _)).trans hn
  have hs := sum_le_card_nsmul univ (fun j : Fin (Probes.data k) => |((A (Probes.digit j) * d j:ℤ):ℝ)|) R
    (fun j _ => help _ _ (hd j))
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (help _ _ ht) ((abs_sum_le_sum_abs _ _).trans hs))

end Plan

end Singmaster.Roots
