-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Few integer values of a function with a small nonzero derivative

Lemma 2.2 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture in the interior of
Pascal's triangle* (it is implicit in Kane's work): if `0 < |f⁽ᵏ⁾(x) / k!| < |I|^(-k(k+1)/2)` on
an interval `I`, then `f` takes integer values at no more than `k` integers of `I`.

The proof interpolates `f` at `k + 1` integer points by a polynomial `P` of degree at most `k`
(`exists_iteratedDeriv_eq_zero` is the generalized Rolle theorem used to compare `f⁽ᵏ⁾` with
`P⁽ᵏ⁾`). The leading coefficient of `P` is computed by Cramer's rule from the Vandermonde system,
so it is an integer divided by the Vandermonde determinant.
-/

namespace Singmaster

open Set Polynomial Matrix

/-- **Generalized Rolle theorem**: `n + 1` increasing zeros of a `Cⁿ` function force a zero of
its `n`-th derivative between the first and the last one. -/
theorem exists_iteratedDeriv_eq_zero : ∀ (n : ℕ) {f : ℝ → ℝ} {U : Set ℝ} (x : Fin (n + 1) → ℝ),
    IsOpen U → ContDiffOn ℝ n f U → StrictMono x → Icc (x 0) (x (Fin.last n)) ⊆ U →
    (∀ i, f (x i) = 0) → ∃ ξ ∈ Icc (x 0) (x (Fin.last n)), iteratedDeriv n f ξ = 0
  | 0, f, U, x, _, _, _, _, hz => ⟨x 0, ⟨le_rfl, le_rfl⟩, by simpa using hz 0⟩
  | n + 1, f, U, x, hU, hf, hx, hsub, hz => by
    have key : ∀ i : Fin (n + 1), ∃ c ∈ Ioo (x i.castSucc) (x i.succ), deriv f c = 0 := by
      intro i
      refine exists_deriv_eq_zero (hx Fin.castSucc_lt_succ) (hf.continuousOn.mono ?_)
        (by rw [hz, hz])
      exact (Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))).trans
        hsub
    choose ξ hξ hξ0 using key
    have hξmono : StrictMono ξ := by
      intro i j hij
      calc ξ i < x i.succ := (hξ i).2
        _ ≤ x j.castSucc := hx.monotone (by
            rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.1 hij)
        _ < ξ j := (hξ j).1
    have hsub' : Icc (ξ 0) (ξ (Fin.last n)) ⊆ Icc (x 0) (x (Fin.last (n + 1))) := by
      apply Icc_subset_Icc
      · simpa using (hξ 0).1.le
      · simpa using (hξ (Fin.last n)).2.le
    have hf' : ContDiffOn ℝ n (deriv f) U := hf.deriv_of_isOpen hU (by norm_cast)
    obtain ⟨c, hc, hc0⟩ := exists_iteratedDeriv_eq_zero n ξ hU hf' hξmono (hsub'.trans hsub) hξ0
    exact ⟨c, hsub' hc, by rw [iteratedDeriv_succ']; exact hc0⟩

/-- Iterated derivatives of a polynomial function. -/
theorem iteratedDeriv_eval (p : ℝ[X]) (j : ℕ) :
    iteratedDeriv j (fun x => p.eval x) = fun x => (derivative^[j] p).eval x := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => p.eval x) = fun x => p.derivative.eval x from
      funext fun x => p.deriv, ih, Function.iterate_succ_apply]

/-- The `k`-th derivative of `∑_{r ≤ k} c_r X^r` is the constant `k! c_k`. -/
theorem iterate_derivative_sum_fin (k : ℕ) (c : Fin (k + 1) → ℝ) (x : ℝ) :
    (derivative^[k] (∑ r : Fin (k + 1), C (c r) * X ^ (r : ℕ))).eval x =
      k.factorial * c (Fin.last k) := by
  rw [iterate_derivative_sum, eval_finsetSum, Fin.sum_univ_castSucc, Finset.sum_eq_zero]
  · rw [zero_add, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul]
    simp only [Fin.val_last, Nat.descFactorial_self, Nat.sub_self, pow_zero, eval_mul, eval_C,
      eval_smul, eval_one, smul_eq_mul, mul_one]
    ring
  · intro r _
    simp [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
      Nat.descFactorial_eq_zero_iff_lt.2 r.isLt]

/-- `∑_{i < k+1} #{j : i < j} = k(k+1)/2`: the number of pairs `i < j` in `Fin (k+1)`. -/
theorem sum_card_Ioi_fin (k : ℕ) :
    ∑ i : Fin (k + 1), (Finset.Ioi i).card = k * (k + 1) / 2 := by
  have h1 : ∑ i : Fin (k + 1), (Finset.Ioi i).card = ∑ i ∈ Finset.range (k + 1), (k - i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => k - i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.card_Ioi]
    omega
  have h2 := Finset.sum_range_reflect (fun i => i) (k + 1)
  have h3 := Finset.sum_range_id_mul_two (k + 1)
  simp only [Nat.add_sub_cancel] at h2 h3
  rw [h1, h2, Nat.mul_comm k]
  omega

open scoped Classical in
/-- **Small nonzero derivative implies few integer values** (MRSTT, Lemma 2.2). Let `f` be `Cᵏ`
on an open set containing `[a, b]`, with `0 < |f⁽ᵏ⁾(x)|` and `|f⁽ᵏ⁾(x)| / k! < (b-a)^(-k(k+1)/2)`
on `[a, b]`. Then at most `k` integers `m ∈ [a, b]` have `f m ∈ ℤ`. -/
theorem card_integer_values_le {k : ℕ} {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hU : IsOpen U)
    (haU : Icc a b ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hpos : ∀ y ∈ Icc a b, 0 < |iteratedDeriv k f y|)
    (hsmall : ∀ y ∈ Icc a b,
      |iteratedDeriv k f y| / k.factorial * (b - a) ^ (k * (k + 1) / 2) < 1) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ z : ℤ, f m = z).card ≤ k := by
  set S := (Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ z : ℤ, f m = z
  by_contra hcon
  push Not at hcon
  -- `k + 1` integer points of `S`, in increasing order.
  set m : Fin (k + 1) → ℤ := fun i => S.orderEmbOfFin rfl (Fin.castLE hcon i) with hm_def
  have hm_mono : StrictMono m := fun i j hij =>
    (S.orderEmbOfFin rfl).strictMono ((Fin.castLE_lt_castLE_iff hcon).2 hij)
  have hmS : ∀ i, m i ∈ S := fun i => S.orderEmbOfFin_mem rfl _
  have hmab : ∀ i, (m i : ℝ) ∈ Icc a b := by
    intro i
    have h := (Finset.mem_filter.1 (hmS i)).1
    rw [Finset.mem_Icc] at h
    exact ⟨Int.ceil_le.1 h.1, Int.le_floor.1 h.2⟩
  have hz : ∀ i, ∃ z : ℤ, f (m i) = z := fun i => (Finset.mem_filter.1 (hmS i)).2
  choose z hz using hz
  set v : Fin (k + 1) → ℝ := fun i => (m i : ℝ) with hv_def
  have hv_mono : StrictMono v := fun i j hij => Int.cast_lt.2 (hm_mono hij)
  -- The Vandermonde system and its solution by Cramer's rule.
  set V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := vandermonde v with hV_def
  set Vz : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := vandermonde m with hVz_def
  have hVmap : V = Vz.map (Int.castRingHom ℝ) := by
    ext i j
    simp [hV_def, hVz_def, vandermonde_apply, hv_def]
  set y : Fin (k + 1) → ℝ := fun i => (z i : ℝ) with hy_def
  have hdet_pos : 0 < V.det := by
    rw [hV_def, det_vandermonde]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      sub_pos.2 (hv_mono (Finset.mem_Ioi.1 hj))
  set c : Fin (k + 1) → ℝ := (V.det)⁻¹ • (V.adjugate *ᵥ y) with hc_def
  have hVc : V *ᵥ c = y := by
    rw [hc_def, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ hdet_pos.ne', one_smul]
  have hdc : V.det * c (Fin.last k) = (V.adjugate *ᵥ y) (Fin.last k) := by
    rw [hc_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
  -- `det V * c_k` is an integer.
  obtain ⟨w, hw⟩ : ∃ w : ℤ, V.det * c (Fin.last k) = w := by
    refine ⟨(Vz.adjugate *ᵥ z) (Fin.last k), ?_⟩
    have hadj : (Vz.map (Int.castRingHom ℝ)).adjugate = Vz.adjugate.map (Int.castRingHom ℝ) := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_adjugate (Int.castRingHom ℝ) Vz).symm
    rw [hdc, hVmap, hadj]
    simp [mulVec, dotProduct, hy_def]
  -- The interpolating polynomial.
  set P : ℝ[X] := ∑ r : Fin (k + 1), C (c r) * X ^ (r : ℕ) with hP_def
  have hPv : ∀ i, P.eval (v i) = f (v i) := by
    intro i
    have h := congrFun hVc i
    simp only [mulVec, dotProduct, hV_def, vandermonde_apply, hy_def] at h
    rw [hP_def, eval_finsetSum, hz i]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hPdiff : ContDiff ℝ k fun x => P.eval x := by
    have := Polynomial.contDiff_aeval (𝕜 := ℝ) P k
    simpa [Polynomial.coe_aeval_eq_eval] using this
  -- Generalized Rolle for `f - P`.
  have hsubU : Icc (v 0) (v (Fin.last k)) ⊆ U :=
    (Icc_subset_Icc (hmab 0).1 (hmab _).2).trans haU
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDeriv_eq_zero k (f := fun x => f x - P.eval x) v hU
    (hf.sub hPdiff.contDiffOn) hv_mono hsubU (fun i => by simp [hPv i])
  have hξab : ξ ∈ Icc a b := Icc_subset_Icc (hmab 0).1 (hmab _).2 hξ
  have hfξ : ContDiffAt ℝ k f ξ := hf.contDiffAt (hU.mem_nhds (haU hξab))
  have hderiv : iteratedDeriv k f ξ = k.factorial * c (Fin.last k) := by
    have h := iteratedDeriv_fun_sub (n := k) hfξ hPdiff.contDiffAt (x := ξ)
    rw [hξ0, iteratedDeriv_eval] at h
    simp only [hP_def, iterate_derivative_sum_fin] at h
    linarith
  -- Size of the Vandermonde determinant.
  have hL : 0 ≤ b - a := sub_nonneg.2 ((hmab 0).1.trans (hmab 0).2)
  have hdet_le : V.det ≤ (b - a) ^ (k * (k + 1) / 2) := by
    rw [hV_def, det_vandermonde, ← sum_card_Ioi_fin, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j hj =>
      (sub_pos.2 (hv_mono (Finset.mem_Ioi.1 hj))).le) fun i _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun j hj => (sub_pos.2 (hv_mono (Finset.mem_Ioi.1 hj))).le)
      fun j _ => ?_
    exact sub_le_sub (hmab j).2 (hmab i).1
  -- Conclusion: `|w| ≥ 1` but `|w| = det V * |c_k| < 1`.
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hc_ne : c (Fin.last k) ≠ 0 := by
    intro h0
    have := hpos ξ hξab
    rw [hderiv, h0, mul_zero, abs_zero] at this
    exact lt_irrefl _ this
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hw
    exact hc_ne ((mul_eq_zero.1 hw).resolve_left hdet_pos.ne')
  have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hw_ne
  have hsm := hsmall ξ hξab
  rw [hderiv, abs_mul, abs_of_pos hfact, mul_div_cancel_left₀ _ hfact.ne'] at hsm
  have : |(w : ℝ)| < 1 := by
    rw [← hw, abs_mul, abs_of_pos hdet_pos]
    calc V.det * |c (Fin.last k)| ≤ (b - a) ^ (k * (k + 1) / 2) * |c (Fin.last k)| :=
          mul_le_mul_of_nonneg_right hdet_le (abs_nonneg _)
      _ = |c (Fin.last k)| * (b - a) ^ (k * (k + 1) / 2) := mul_comm _ _
      _ < 1 := hsm
  linarith

end Singmaster
