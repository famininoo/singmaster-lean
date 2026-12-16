-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.CardIntervalMod
import Singmaster.MRSTT.Vinogradov.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.NumberTheory.Multiplicity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic

/-!
# Vinogradov's estimate: the `p`-adic count (IK Corollary 8.23)

We prove `vino_padic : VinoPadic`.  The argument follows Iwaniec–Kowalski, Lemma 8.22 and
Corollary 8.23, organized by induction on the number of `p`-adic digits:

* `level k p lam h` is the set of residues `x` modulo `p ^ h` (integers in `[0, p ^ h)`), pairwise
  distinct modulo `p`, with `∑ x_r ^ m ≡ lam m (mod p ^ min m h)` for `1 ≤ m ≤ k`;
* `level_one_card_le`: `|level 1| ≤ k!` (Newton's identities over `ZMod p`);
* `level_succ_card_le`: `|level (h + 1)| ≤ p ^ h |level h|` for `1 ≤ h ≤ k` (a Vandermonde system
  modulo `p` determines `k - h` of the new digits);
* `card_padicSet_le`: fibre count over the last `k` coordinates.
-/

namespace Singmaster
namespace VinoPadic

open Finset

section Newton

variable {F : Type*} [Field F] {k : ℕ}

/-- The `n`-th elementary symmetric function of the entries of `x`. -/
noncomputable def esy (x : Fin k → F) (n : ℕ) : F :=
  MvPolynomial.aeval x (MvPolynomial.esymm (Fin k) F n)

lemma esy_eq (x : Fin k → F) (n : ℕ) : esy x n = (univ.val.map x).esymm n :=
  MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin k) F n x

lemma newton_eval (x : Fin k → F) (n : ℕ) :
    (n : F) * esy x n = (-1) ^ (n + 1) *
      ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy x a.1 * ∑ r, x r ^ a.2 := by
  have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin k) F n)
  simpa [esy, MvPolynomial.psum, map_sum] using this

lemma esy_eq_of_psum {x y : Fin k → F} (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (h : ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = ∑ r, y r ^ m) :
    ∀ n, n ≤ k → esy x n = esy y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [esy]
    · have hm := hk n (by rw [mem_Icc]; omega)
      have hx := newton_eval x n
      have hy := newton_eval y n
      have hsum : ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy x a.1 * ∑ r, x r ^ a.2 =
          ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy y a.1 * ∑ r, y r ^ a.2 := by
        refine sum_congr rfl fun a ha => ?_
        rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
        have h1 : a.2 ∈ Icc 1 k := by rw [mem_Icc]; omega
        rw [ih a.1 ha.2 (by omega), h a.2 h1]
      have : (n : F) * esy x n = (n : F) * esy y n := by rw [hx, hy, hsum]
      exact mul_left_cancel₀ hm this

lemma multiset_eq_of_psum {x y : Fin k → F} (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (h : ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = ∑ r, y r ^ m) :
    univ.val.map x = univ.val.map y := by
  have hpoly : ((univ.val.map x).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((univ.val.map y).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine sum_congr rfl fun j hj => ?_
    rw [← esy_eq, ← esy_eq, esy_eq_of_psum hk h j (by rw [mem_range] at hj; omega)]
  have := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

omit [Field F] in
lemma exists_perm_of_multiset_eq {F : Type*} {x y : Fin k → F}
    (hx : Function.Injective x) (h : univ.val.map x = univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin k), x = y ∘ σ := by
  classical
  have hmem : ∀ i, ∃ j, y j = x i := by
    intro i
    have : x i ∈ univ.val.map y := by rw [← h]; exact Multiset.mem_map_of_mem _ (mem_univ i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun a b hab => hx (by rw [← hg a, ← hg b, hab])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj),
    funext fun i => (hg i).symm⟩

/-- Distinct tuples over a field of characteristic `> k` with prescribed power sums
`1..k` number at most `k!`. -/
lemma card_injective_psum_le (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (c : ℕ → F) (S : Finset (Fin k → F))
    (hS : ∀ x ∈ S, Function.Injective x ∧ ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = c m) :
    S.card ≤ k.factorial := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine le_trans (card_le_card (t := univ.image fun σ : Equiv.Perm (Fin k) => x₀ ∘ σ) ?_) ?_
    · intro x hx
      obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq (hS x hx).1
        (multiset_eq_of_psum (x := x) (y := x₀) hk fun m hm => by
          rw [(hS x hx).2 m hm, (hS x₀ hx₀).2 m hm])
      exact mem_image.2 ⟨σ, mem_univ _, hσ.symm⟩
    · refine (card_image_le).trans ?_
      simp [Fintype.card_perm]

end Newton

section Levels

variable {k : ℕ}

open scoped Classical in
/-- The level-`h` solution set: residues modulo `p ^ h` (as integers in `[0, p ^ h)`), pairwise
distinct modulo `p`, with `∑ x_r ^ m ≡ lam m (mod p ^ min m h)` for `1 ≤ m ≤ k`. -/
noncomputable def level (k p : ℕ) (lam : ℕ → ℤ) (h : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => Ico (0 : ℤ) ((p : ℤ) ^ h)).filter fun x =>
    (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s) ∧
    ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m

lemma mem_level {p : ℕ} {lam : ℕ → ℤ} {h : ℕ} {x : Fin k → ℤ} :
    x ∈ level k p lam h ↔ (∀ r, 0 ≤ x r ∧ x r < (p : ℤ) ^ h) ∧
      (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s) ∧
      ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m := by
  simp [level, Fintype.mem_piFinset]

lemma intCast_eq_of_dvd {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ a - b) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

lemma dvd_of_intCast_eq {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    (p : ℤ) ∣ a - b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]

lemma eq_of_intCast_eq {p : ℕ} {a b : ℤ} (ha0 : 0 ≤ a) (ha : a < p) (hb0 : 0 ≤ b) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have h1 := dvd_of_intCast_eq h
  obtain ⟨c, hc⟩ := h1
  have hp : (0 : ℤ) < p := by omega
  have : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · nlinarith
    · nlinarith
  rw [this] at hc
  linarith

lemma level_one_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (lam : ℕ → ℤ) :
    (level k p lam 1).card ≤ k.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (Fin k → ℤ) → (Fin k → ZMod p) := fun x r => (x r : ZMod p)
  have hf : Set.InjOn f (level k p lam 1 : Set (Fin k → ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_level] at hx hy
    funext r
    exact eq_of_intCast_eq (hx.1 r).1 (by simpa using (hx.1 r).2) (hy.1 r).1
      (by simpa using (hy.1 r).2) (congrFun hxy r)
  rw [← card_image_of_injOn hf]
  refine card_injective_psum_le (c := fun m => (lam m : ZMod p)) ?_ _ ?_
  · intro m hm hm0
    rw [mem_Icc] at hm
    rw [ZMod.natCast_eq_zero_iff] at hm0
    have := Nat.le_of_dvd (by omega) hm0
    omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_level] at hx
    refine ⟨fun r s hrs => ?_, fun m hm => ?_⟩
    · by_contra hne
      exact hx.2.1 r s (fun h => hne (by rw [h]))
        (by simpa using dvd_of_intCast_eq (p := p) hrs)
    · have := hx.2.2 m hm
      have hmin : min m 1 = 1 := by rw [mem_Icc] at hm; omega
      rw [hmin, pow_one] at this
      have := intCast_eq_of_dvd this
      push_cast at this
      exact this

end Levels

section Linear

variable {k : ℕ}

/-- A Vandermonde system with distinct nodes has only the trivial solution. -/
lemma eq_zero_of_vandermonde {F : Type*} [Field F] {ι : Type*} (J : Finset ι)
    (v : ι → F) (hv : Set.InjOn v J) (w : ι → F)
    (hw : ∀ i < J.card, ∑ r ∈ J, w r * v r ^ i = 0) : ∀ r ∈ J, w r = 0 := by
  classical
  intro r hr
  set q := Lagrange.basis J v r with hq
  have hdeg : q.natDegree < J.card := by
    rw [hq, Lagrange.natDegree_basis hv hr]
    have := card_pos.2 ⟨r, hr⟩
    omega
  have h1 : ∑ s ∈ J, w s * q.eval (v s) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    calc ∑ s ∈ J, w s * (q.coeff i * v s ^ i) = q.coeff i * ∑ s ∈ J, w s * v s ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [hw i (mem_range.1 hi), mul_zero]
  rw [sum_eq_single r] at h1
  · simpa [hq, Lagrange.eval_basis_self hv hr] using h1
  · intro s hs hsr
    rw [hq, Lagrange.eval_basis_of_ne hsr.symm hs, mul_zero]
  · intro h; exact absurd hr h

lemma sq_dvd_pow_error (p h : ℕ) (m : ℕ) (a u : ℤ) :
    (p : ℤ) ^ (2 * h) ∣ (a + p ^ h * u) ^ m - a ^ (m - 1) * (p ^ h * u) * m - a ^ m := by
  have := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ h * u) a m
  refine dvd_trans ?_ this
  rw [mul_pow, ← pow_mul, mul_comm h 2]
  exact dvd_mul_right _ _

lemma key_dvd {k : ℕ} (p h : ℕ) (hp : 0 < p) (h1 : 1 ≤ h) (m : ℕ) (y t t' : Fin k → ℤ)
    (hdiv : (p : ℤ) ^ (h + 1) ∣
      ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m - ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m) :
    (p : ℤ) ∣ m * ∑ r, y r ^ (m - 1) * (t r - t' r) := by
  set g : ℤ → Fin k → ℤ := fun u r =>
    (y r + (p : ℤ) ^ h * u) ^ m - y r ^ (m - 1) * ((p : ℤ) ^ h * u) * m - y r ^ m with hg
  have hD : (p : ℤ) ^ (h + 1) ∣ ∑ r, (g (t r) r - g (t' r) r) := by
    refine dvd_sum fun r _ => ?_
    refine dvd_sub ?_ ?_ <;>
    exact dvd_trans (pow_dvd_pow _ (by omega)) (sq_dvd_pow_error p h m _ _)
  have heq : ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m - ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m =
      (p : ℤ) ^ h * (m * ∑ r, y r ^ (m - 1) * (t r - t' r)) + ∑ r, (g (t r) r - g (t' r) r) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [hg]
    ring
  rw [heq] at hdiv
  have h2 : (p : ℤ) ^ (h + 1) ∣ (p : ℤ) ^ h * (m * ∑ r, y r ^ (m - 1) * (t r - t' r)) := by
    have := dvd_sub hdiv hD
    simpa using this
  rw [pow_succ] at h2
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne'))).1 h2

lemma fiber_inj {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ}
    {y : Fin k → ℤ} (hy : y ∈ level k p lam h) (J : Finset (Fin k))
    (hJ : ∀ r ∈ J, ¬ (p : ℤ) ∣ y r) (hJk : h + J.card ≤ k) {x x' : Fin k → ℤ}
    (hx : x ∈ level k p lam (h + 1)) (hx' : x' ∈ level k p lam (h + 1))
    (hxy : ∀ r, x r % (p : ℤ) ^ h = y r) (hxy' : ∀ r, x' r % (p : ℤ) ^ h = y r)
    (hI : ∀ r, r ∉ J → x r / (p : ℤ) ^ h = x' r / (p : ℤ) ^ h) : x = x' := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos hp0 h
  rw [mem_level] at hx hx' hy
  have hxr : ∀ z : Fin k → ℤ, (∀ r, z r % (p : ℤ) ^ h = y r) →
      ∀ r, z r = y r + (p : ℤ) ^ h * (z r / (p : ℤ) ^ h) := by
    intro z hz r
    have := Int.emod_add_mul_ediv (z r) ((p : ℤ) ^ h)
    rw [hz r] at this
    exact this.symm
  have htb : ∀ z : Fin k → ℤ, (∀ r, 0 ≤ z r ∧ z r < (p : ℤ) ^ (h + 1)) →
      ∀ r, 0 ≤ z r / (p : ℤ) ^ h ∧ z r / (p : ℤ) ^ h < p := by
    intro z hz r
    refine ⟨Int.ediv_nonneg (hz r).1 hq.le, Int.ediv_lt_of_lt_mul hq ?_⟩
    have := (hz r).2
    rw [pow_succ] at this
    linarith
  set t : Fin k → ℤ := fun r => x r / (p : ℤ) ^ h with ht
  set t' : Fin k → ℤ := fun r => x' r / (p : ℤ) ^ h with ht'
  set δ : Fin k → ZMod p := fun r => (t r : ZMod p) - (t' r : ZMod p) with hδ
  have hδ0 : ∀ r, r ∉ J → δ r = 0 := fun r hr => by simp [hδ, ht, ht', hI r hr]
  have hmain : ∀ m ∈ Icc (h + 1) k, ∑ r, ((y r : ℤ) : ZMod p) ^ (m - 1) * δ r = 0 := by
    intro m hm
    rw [mem_Icc] at hm
    have hm1 : m ∈ Icc 1 k := by rw [mem_Icc]; omega
    have hdx := hx.2.2 m hm1
    have hdx' := hx'.2.2 m hm1
    rw [min_eq_right (by omega)] at hdx hdx'
    have hdiv : (p : ℤ) ^ (h + 1) ∣ ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m -
        ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m := by
      have e1 : ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m = ∑ r, x r ^ m :=
        sum_congr rfl fun r _ => by rw [← hxr x hxy r]
      have e2 : ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m = ∑ r, x' r ^ m :=
        sum_congr rfl fun r _ => by rw [← hxr x' hxy' r]
      rw [e1, e2]
      have := dvd_sub hdx hdx'
      simpa using this
    have hk := key_dvd p h hp.pos h1 m y t t' hdiv
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hk
    push_cast at hcast
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    exact (mul_eq_zero.1 hcast).resolve_left hm0
  have hw : ∀ i < J.card,
      ∑ r ∈ J, (((y r : ℤ) : ZMod p) ^ h * δ r) * ((y r : ℤ) : ZMod p) ^ i = 0 := by
    intro i hi
    have := hmain (h + 1 + i) (by rw [mem_Icc]; omega)
    rw [← sum_subset (subset_univ J) (fun r _ hr => by rw [hδ0 r hr, mul_zero])] at this
    rw [← this]
    refine sum_congr rfl fun r _ => ?_
    rw [show h + 1 + i - 1 = h + i by omega, pow_add]
    ring
  have hinj : Set.InjOn (fun r : Fin k => ((y r : ℤ) : ZMod p)) J := by
    intro r hr s hs hrs
    by_contra hne
    exact hy.2.1 r s hne (dvd_of_intCast_eq hrs)
  have hzero := eq_zero_of_vandermonde J _ hinj _ hw
  funext r
  by_cases hr : r ∈ J
  · have hyr : ((y r : ℤ) : ZMod p) ≠ 0 := fun h0 =>
      hJ r hr (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
    have := hzero r hr
    have hd : δ r = 0 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hyr)
    have htr := htb x hx.1 r
    have htr' := htb x' hx'.1 r
    have : t r = t' r := eq_of_intCast_eq htr.1 (by simpa using htr.2) htr'.1
      (by simpa using htr'.2) (sub_eq_zero.1 hd)
    rw [hxr x hxy r, hxr x' hxy' r]
    change y r + (p : ℤ) ^ h * t r = y r + (p : ℤ) ^ h * t' r
    rw [this]
  · rw [hxr x hxy r, hxr x' hxy' r]
    change y r + (p : ℤ) ^ h * t r = y r + (p : ℤ) ^ h * t' r
    rw [show t r = t' r from hI r hr]

end Linear

section Step

variable {k : ℕ}

lemma sum_pow_emod_dvd {d q lam : ℤ} (hd : d ∣ q) (x : Fin k → ℤ) (m : ℕ)
    (h : d ∣ ∑ r, x r ^ m - lam) : d ∣ ∑ r, (x r % q) ^ m - lam := by
  have h1 : d ∣ ∑ r, (x r ^ m - (x r % q) ^ m) := by
    refine dvd_sum fun r _ => dvd_trans hd ?_
    exact ((Int.mod_modEq (x r) q).pow m).dvd
  have := dvd_sub h h1
  rw [sum_sub_distrib] at this
  convert this using 1
  ring

lemma emod_mem_level' {p : ℕ} (hp : 0 < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ} {x : Fin k → ℤ}
    (hd : ∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s)
    (hc : ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m) :
    (fun r => x r % (p : ℤ) ^ h) ∈ level k p lam h := by
  rw [mem_level]
  have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by exact_mod_cast hp) h
  have hpq : (p : ℤ) ∣ (p : ℤ) ^ h := dvd_pow_self _ (by omega)
  refine ⟨fun r => ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩, fun r s hrs hdd => ?_,
    fun m hm => ?_⟩
  · refine hd r s hrs ?_
    have h1 : (p : ℤ) ∣ x r - x r % (p : ℤ) ^ h :=
      hpq.trans ⟨x r / (p : ℤ) ^ h, by have := Int.emod_add_mul_ediv (x r) ((p : ℤ) ^ h); linarith⟩
    have h2 : (p : ℤ) ∣ x s - x s % (p : ℤ) ^ h :=
      hpq.trans ⟨x s / (p : ℤ) ^ h, by have := Int.emod_add_mul_ediv (x s) ((p : ℤ) ^ h); linarith⟩
    have := dvd_add (dvd_sub h1 h2) hdd
    convert this using 1
    ring
  · exact sum_pow_emod_dvd (q := (p : ℤ) ^ h) (pow_dvd_pow _ (min_le_right _ _)) x m (hc m hm)

lemma emod_mem_level {p : ℕ} (hp : 0 < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ} {x : Fin k → ℤ}
    (hx : x ∈ level k p lam (h + 1)) : (fun r => x r % (p : ℤ) ^ h) ∈ level k p lam h := by
  rw [mem_level] at hx
  exact emod_mem_level' hp h1 hx.2.1 fun m hm =>
    dvd_trans (pow_dvd_pow _ (min_le_min_left _ (Nat.le_succ h))) (hx.2.2 m hm)

lemma exists_free_set {p : ℕ} {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k) {lam : ℕ → ℤ}
    {y : Fin k → ℤ} (hy : y ∈ level k p lam h) :
    ∃ J : Finset (Fin k), (∀ r ∈ J, ¬ (p : ℤ) ∣ y r) ∧ J.card = k - h := by
  classical
  rw [mem_level] at hy
  set Z := univ.filter fun r : Fin k => (p : ℤ) ∣ y r with hZ
  have hZ1 : Z.card ≤ 1 := by
    refine card_le_one.2 fun r hr s hs => ?_
    rw [hZ, mem_filter] at hr hs
    by_contra hne
    exact hy.2.1 r s hne (dvd_sub hr.2 hs.2)
  have hN : (univ.filter fun r : Fin k => ¬ (p : ℤ) ∣ y r).card + Z.card = k := by
    rw [hZ, add_comm, Finset.card_filter_add_card_filter_not]
    simp
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := univ.filter fun r : Fin k =>
    ¬ (p : ℤ) ∣ y r) (n := k - h) (by omega)
  exact ⟨J, fun r hr => (mem_filter.1 (hJ hr)).2, hJc⟩

open scoped Classical in
lemma fiber_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k)
    {lam : ℕ → ℤ} {y : Fin k → ℤ} (hy : y ∈ level k p lam h) :
    ((level k p lam (h + 1)).filter fun x => (fun r => x r % (p : ℤ) ^ h) = y).card ≤ p ^ h := by
  obtain ⟨J, hJ, hJc⟩ := exists_free_set h1 hhk hy
  let φ : (Fin k → ℤ) → (Fin k → ℤ) := fun x r => if r ∈ J then 0 else x r / (p : ℤ) ^ h
  let T : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun r => if r ∈ J then {0} else Ico (0 : ℤ) p
  have hT : T.card = p ^ h := by
    rw [Fintype.card_piFinset]
    have : ∀ r : Fin k, (if r ∈ J then ({0} : Finset ℤ) else Ico (0 : ℤ) p).card =
        if r ∈ J then 1 else p := by
      intro r
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite]
    simp only [prod_const_one, one_mul, prod_const]
    rw [filter_not, card_sdiff_of_subset (subset_univ _), filter_mem_eq_inter, univ_inter]
    simp [hJc]
    congr 1
    omega
  rw [← hT]
  refine card_le_card_of_injOn φ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_filter] at hx
    have hx1 := hx.1
    rw [mem_level] at hx1
    have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by exact_mod_cast hp.pos) h
    simp only [T, φ, Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    split_ifs with hr
    · simp
    · have h0 := (hx1.1 r)
      rw [mem_Ico]
      refine ⟨Int.ediv_nonneg h0.1 hq.le, Int.ediv_lt_of_lt_mul hq ?_⟩
      have := h0.2
      rw [pow_succ] at this
      linarith
  · intro x hx x' hx' hφ
    rw [Finset.mem_coe, mem_filter] at hx hx'
    refine fiber_inj hp hkp h1 hy J hJ (by omega) hx.1 hx'.1 (fun r => ?_) (fun r => ?_)
      (fun r hr => ?_)
    · exact congrFun hx.2 r
    · exact congrFun hx'.2 r
    · have := congrFun hφ r
      simpa [φ, hr] using this

lemma level_succ_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k)
    (lam : ℕ → ℤ) :
    (level k p lam (h + 1)).card ≤ p ^ h * (level k p lam h).card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := fun x r => x r % (p : ℤ) ^ h) ?_ _ ?_
  · intro x hx
    exact emod_mem_level hp.pos h1 hx
  · intro y hy
    convert fiber_card_le hp hkp h1 hhk hy

end Step

section Final

variable {k : ℕ}

lemma level_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (lam : ℕ → ℤ) {h : ℕ} (h1 : 1 ≤ h)
    (hhk : h ≤ k) : (level k p lam h).card ≤ k.factorial * p ^ (∑ i ∈ range h, i) := by
  induction h, h1 using Nat.le_induction with
  | base => simpa using level_one_card_le hp hkp lam
  | succ h h1 ih =>
    have := level_succ_card_le hp hkp h1 (by omega) lam
    have ih' := ih (by omega)
    calc (level k p lam (h + 1)).card ≤ p ^ h * (level k p lam h).card := this
      _ ≤ p ^ h * (k.factorial * p ^ (∑ i ∈ range h, i)) := Nat.mul_le_mul_left _ ih'
      _ = k.factorial * p ^ (∑ i ∈ range (h + 1), i) := by
        rw [sum_range_succ, pow_add]; ring

lemma card_le_card_mul_real {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) {n : ℝ}
    (hn : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ n) :
    (s.card : ℝ) ≤ t.card * n := by
  rw [card_eq_sum_card_fiberwise hf]
  push_cast
  calc ∑ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ ∑ _b ∈ t, n := sum_le_sum hn
    _ = t.card * n := by simp

lemma card_filter_modEq_le (X : ℤ) (P : ℕ) {q : ℤ} (hq : 0 < q) (v : ℤ) :
    (((Ioc X (X + P)).filter fun u => u ≡ v [ZMOD q]).card : ℝ) ≤ (P : ℝ) / q + 1 := by
  have h := Int.Ioc_filter_modEq_card (a := X) (b := X + P) hq v
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have h1 := Int.floor_le (((X + P : ℤ) - v : ℚ) / q)
  have h2 := Int.lt_floor_add_one (((X : ℤ) - v : ℚ) / q)
  have h3 : ((X + P : ℤ) - v : ℚ) / q = ((X : ℤ) - v : ℚ) / q + (P : ℚ) / q := by
    push_cast; ring
  have h4 : ((max (⌊(((X + P : ℤ) : ℚ) - v) / (q : ℚ)⌋ -
      ⌊(((X : ℤ) : ℚ) - v) / (q : ℚ)⌋) 0 : ℤ) : ℚ) ≤ (P : ℚ) / q + 1 := by
    rcases max_cases (⌊(((X + P : ℤ) : ℚ) - v) / (q : ℚ)⌋ -
      ⌊(((X : ℤ) : ℚ) - v) / (q : ℚ)⌋) 0 with ⟨h5, _⟩ | ⟨h5, _⟩
    · rw [h5]; push_cast; push_cast at h1 h3; linarith
    · rw [h5]; push_cast; positivity
  rw [← h] at h4
  have h6 : (((Ioc X (X + P)).filter fun u => u ≡ v [ZMOD q]).card : ℚ) ≤ (P : ℚ) / q + 1 := by
    exact_mod_cast h4
  have h7 := (Rat.cast_le (K := ℝ)).2 h6
  push_cast at h7
  exact h7

end Final

section Main

variable {k : ℕ}

lemma card_padicSet_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (hk1 : 1 ≤ k) (P : ℕ) (X : ℤ) :
    ((vinoPadicSet k p P X).card : ℝ) ≤ (P : ℝ) ^ k *
      ((k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) := by
  classical
  have hq : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  let B : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Ioc X (X + P)
  let ψ1 : (Fin (k + k) → ℤ) → (Fin k → ℤ) := fun x r => x (Fin.castAdd k r)
  let ψ2 : (Fin (k + k) → ℤ) → (Fin k → ℤ) := fun x r => x (Fin.natAdd k r)
  have hmemS : ∀ x ∈ vinoPadicSet k p P X, (∀ i, x i ∈ Ioc X (X + P)) ∧
      (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ ψ1 x r - ψ1 x s) ∧
      ∀ m ∈ Icc 1 k, (p : ℤ) ^ m ∣ ∑ r, ψ1 x r ^ m - ∑ r, ψ2 x r ^ m := by
    intro x hx
    simp only [vinoPadicSet, mem_filter, Fintype.mem_piFinset] at hx
    refine ⟨hx.1, hx.2.1, fun m hm => ?_⟩
    have := hx.2.2 m hm
    rwa [sum_sub_distrib] at this
  have hB : B.card = P ^ k := by simp [B, Fintype.card_piFinset]
  have hbound : ((k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) *
      ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) ≥ 0 := by positivity
  have h1 : ((vinoPadicSet k p P X).card : ℝ) ≤ B.card * ((k.factorial : ℝ) *
      (p : ℝ) ^ (∑ i ∈ range k, i) * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) := by
    refine card_le_card_mul_real (f := ψ2) (t := B) ?_ ?_
    · intro x hx
      simp only [B, Fintype.mem_piFinset]
      intro r
      exact (hmemS x hx).1 _
    · intro v hv
      have hlev : ((((vinoPadicSet k p P X).filter fun x => ψ2 x = v).card : ℕ) : ℝ) ≤
          (level k p (fun m => ∑ r, v r ^ m) k).card * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by
        refine card_le_card_mul_real (f := fun x r => ψ1 x r % (p : ℤ) ^ k)
          (t := level k p (fun m => ∑ r, v r ^ m) k) ?_ ?_
        · intro x hx
          rw [mem_filter] at hx
          have hm := hmemS x hx.1
          refine emod_mem_level' hp.pos (by omega) hm.2.1 fun m hm' => ?_
          have := hm.2.2 m hm'
          have hv' : ψ2 x = v := hx.2
          rw [hv'] at this
          rw [mem_Icc] at hm'
          rwa [min_eq_left hm'.2]
        · intro c hc
          have hinj : ((((vinoPadicSet k p P X).filter fun x => ψ2 x = v).filter
              fun x => (fun r => ψ1 x r % (p : ℤ) ^ k) = c).card : ℕ) ≤
              (Fintype.piFinset fun r : Fin k =>
                (Ioc X (X + P)).filter fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card := by
            refine card_le_card_of_injOn ψ1 ?_ ?_
            · intro x hx
              rw [Finset.mem_coe, mem_filter, mem_filter] at hx
              rw [Finset.mem_coe, Fintype.mem_piFinset]
              intro r
              rw [mem_filter]
              refine ⟨(hmemS x hx.1.1).1 _, ?_⟩
              have := congrFun hx.2 r
              rw [← this]
              exact (Int.mod_modEq _ _).symm
            · intro x hx y hy hxy
              rw [Finset.mem_coe, mem_filter, mem_filter] at hx hy
              have hx2 : ψ2 x = ψ2 y := hx.1.2.trans hy.1.2.symm
              funext i
              induction i using Fin.addCases with
              | left r => exact congrFun hxy r
              | right r => exact congrFun hx2 r
          have hprod : ((Fintype.piFinset fun r : Fin k =>
              (Ioc X (X + P)).filter fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card : ℝ) ≤
              ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by
            rw [Fintype.card_piFinset]
            push_cast
            calc ∏ r : Fin k, (((Ioc X (X + P)).filter
                  fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card : ℝ)
                ≤ ∏ _r : Fin k, ((P : ℝ) / (p : ℝ) ^ k + 1) := by
                  refine prod_le_prod₀ (fun _ _ => by positivity) fun r _ => ?_
                  have := card_filter_modEq_le X P hq (c r)
                  push_cast at this
                  exact this
              _ = ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by simp
          exact (Nat.cast_le.2 hinj).trans hprod
      have hlc : ((level k p (fun m => ∑ r, v r ^ m) k).card : ℝ) ≤
          (k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) := by
        exact_mod_cast level_card_le hp hkp _ hk1 le_rfl
      calc _ ≤ _ := hlev
        _ ≤ _ := mul_le_mul_of_nonneg_right hlc (by positivity)
  rw [hB] at h1
  simpa using h1

lemma exponent_identity {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ i ∈ range k, i) + k * (k + 1) / 2 = k * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := Finset.sum_range_id_mul_two (j + 1)
  have h2 : (j + 1) * (j + 1 + 1) / 2 = ∑ i ∈ range (j + 1), i + (j + 1) := by
    rw [Finset.sum_range_id]
    have : (j + 1) * (j + 1 - 1) = (j + 1) * j := rfl
    rw [this]
    have h3 : (j + 1) * (j + 1 + 1) = (j + 1) * j + 2 * (j + 1) := by ring
    rw [h3, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  rw [h2]
  simp only [Nat.add_sub_cancel] at h1
  nlinarith

end Main
end VinoPadic

/-- **IK Corollary 8.23**: the `p`-adic count `U_{k,p}(P) ≤ k! (p^k + P)^k P^k p^{-k(k+1)/2}`. -/
theorem vino_padic : VinoPadic := by
  intro k p P X hp hkp
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : (vinoPadicSet 0 p P X).card ≤ 1 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      simp
    have h' : ((vinoPadicSet 0 p P X).card : ℝ) ≤ 1 := by exact_mod_cast this
    simpa using h'
  · refine (VinoPadic.card_padicSet_le hp hkp hk1 P X).trans (le_of_eq ?_)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hident := VinoPadic.exponent_identity hk1
    have hpow : (p : ℝ) ^ (k * k) =
        (p : ℝ) ^ (∑ i ∈ Finset.range k, i) * (p : ℝ) ^ (k * (k + 1) / 2) := by
      rw [← hident, pow_add]
    have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
    have h4 : ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k = ((p : ℝ) ^ k + P) ^ k / (p : ℝ) ^ (k * k) := by
      rw [pow_mul, ← div_pow, div_add_one hpk.ne', add_comm]
    rw [h4, hpow]
    field_simp

end Singmaster
