import Singmaster.Roots.Field
import Singmaster.Roots.DigitArithmetic
import Singmaster.ProbeTruth

/-! Single collection of auxiliary centers for both axes, paper/assembly.tex
"Root labels and the three additional factors".  The base and digits are
reduced independently before evaluation.  The number field is chosen once,
not anew for each center or matching place. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField OAI.NumberTheory.Transcendence.Arith

structure Plan (ι : Type*) (k : ℕ) where
  a : Fin 2 → ℕ
  l : Fin 2 → ℕ
  U : Fin 2 → ℕ
  S : ∀ i, Star (a i) (U i)
  N : ℕ
  r : ℕ
  θ : ℕ
  d : Fin (Probes.data k) → ℕ
  tail : ℕ → ℕ → ℕ → Fin (Probes.data k) → ℕ
  ℓ : ι → ℕ
  hr : 0 < r
  hU : ∀ i, 0 < U i
  hm : ∀ i, 3 * U i ≤ l i + U i
  ha : ∀ i, l i + U i ≤ a i
  hchoose : ∀ i, (a i).choose (l i) = N
  hd : ∑ i : Fin k, θ^i.val * d (Probes.front i) = N
  tail_front : ∀ M B G (i : Fin k), tail M B G (Probes.front i) = d (Probes.front i) % M
  tail_congr : ∀ M B G, 1 < M → 0 < G → M.Coprime G →
    B ≡ θ [MOD M] → G ≡ N [MOD M] → ∀ i, tail M B G i ≡ d i [MOD M]
  tail_bound : ∀ M B G, 1 < M → B < M → 0 < G → M.Coprime G →
    G ≤ k*M^k → ∀ i, tail M B G i+1 ≤ M^(Probes.data k)
  hp : ∀ j, (ℓ j).Prime
  hN : ∀ j, ¬ ℓ j ∣ N
  hbad : ∀ j i, ¬ ℓ j ∣ (S i).bad

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2)

def M : ℕ := (D.ℓ j)^D.r
def radix : ℕ := D.θ % D.M j
def G : ℕ :=
  ∑ b : Fin k, (D.radix j)^b.val * (D.d (Probes.front b) % D.M j)
def digit (b : Fin (Probes.data k)) : ℕ :=
  D.tail (D.M j) (D.radix j) (D.G j) b

theorem M_gt : 1 < D.M j :=
  one_lt_pow₀ (D.hp j).one_lt D.hr.ne'

theorem M_pos : 0 < D.M j := (Nat.zero_lt_one.trans (D.M_gt j))

theorem radix_lt : D.radix j < D.M j := Nat.mod_lt _ (D.M_pos j)

@[simp] theorem digit_front (b : Fin k) :
    D.digit j (Probes.front b) = D.d (Probes.front b) % D.M j :=
  D.tail_front _ _ _ b

theorem G_le : D.G j ≤ k * D.M j ^ k :=
  DigitArithmetic.value_le (D.M_pos j) (D.radix_lt j).le
    (fun b => (Nat.mod_lt _ (D.M_pos j)).le)

theorem G_congr : (D.N : ZMod (D.M j)) = D.G j := by
  conv_lhs => rw [← D.hd]
  simp only [G,radix,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,ZMod.natCast_mod]

theorem coprime : (D.G j).Coprime (D.M j) := by
  rw [← ZMod.isUnit_iff_coprime, ← D.G_congr j,ZMod.isUnit_iff_coprime]
  exact (((D.hp j).coprime_iff_not_dvd.mpr (D.hN j)).symm).pow_right D.r

theorem G_pos : 0 < D.G j := by
  have h := D.coprime j
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,Nat.coprime_zero_left] at h
  exact (D.M_gt j).ne' h

theorem digit_congr (b : Fin (Probes.data k)) :
    D.digit j b ≡ D.d b [MOD D.M j] :=
  D.tail_congr _ _ _ (D.M_gt j) (D.G_pos j) (D.coprime j).symm
    (Nat.mod_modEq _ _) ((ZMod.natCast_eq_natCast_iff _ _ _).mp (D.G_congr j).symm) b

theorem digit_bound (b : Fin (Probes.data k)) :
    D.digit j b+1 ≤ (D.M j)^(Probes.data k) :=
  D.tail_bound _ _ _ (D.M_gt j) (D.radix_lt j) (D.G_pos j) (D.coprime j).symm (D.G_le j) b

theorem good : (D.S i).Good (D.M j) :=
  (D.S i).good_power (D.hp j) (D.hbad j i) D.r

theorem true_eq (u : Fin (D.U i)) :
    (grid 0 (D.l i + D.U i)).eval (node (D.a i) u.val) =
      (D.N : ℤ) * (trueY (D.a i) (D.l i) (D.U i) u.val:ℤ) := by
  have h := map_falling_eval (RingHom.id ℤ) (node (D.a i) u.val) (D.l i + D.U i)
  rw [Polynomial.map_id] at h
  rw [h]
  exact Probes.cast_true_falling_eq u.isLt.le (D.ha i) (D.hchoose i)

open scoped Classical in
def active (K : Type*) [Field K] [NumberField K] (j : ι) (i : Fin 2) : Finset (𝓞 K) :=
  (D.S i).active (D.coprime j) (𝓞 K)

abbrev Fiber (K : Type*) [Field K] [NumberField K] (j : ι) :=
  (i : Fin 2) → ↥(D.active K j i)
abbrev Label (K : Type*) [Field K] [NumberField K] := Σ j : ι, D.Fiber K j
def Splits (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ j i, (((D.S i).sim (D.coprime j)).map (Int.castRingHom (𝓞 K))).Splits

theorem exists_field [Fintype ι] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Normal ℚ K ∧ (∃ ι₀ : 𝓞 K, ι₀^2 = -1) ∧ D.Splits K := by
  obtain ⟨K,hK,hN,hn,hi,hs⟩ := simultaneous_field
    (fun x : ι × Fin 2 => (D.S x.2).sim (D.coprime x.1))
    (fun x => (D.S x.2).monic_sim (D.coprime x.1) (D.hU x.2))
  exact ⟨K,hK,hN,hn,hi,fun j i => hs (j,i)⟩

variable {K : Type*} [Field K] [NumberField K]

theorem fiber_card_le (K : Type*) [Field K] [NumberField K] (j : ι) :
    Fintype.card (D.Fiber K j) ≤ 9 * (D.U 0 * D.U 1) := by
  rw [Fintype.card_pi,Fin.prod_univ_two,Fintype.card_coe,Fintype.card_coe]
  exact (Nat.mul_le_mul ((D.S 0).active_card (D.coprime j) (D.hU 0))
    ((D.S 1).active_card (D.coprime j) (D.hU 1))).trans_eq (by ring)

theorem card_le [Fintype ι] (K : Type*) [Field K] [NumberField K] :
    Fintype.card (D.Label K) ≤ Fintype.card ι * (9 * (D.U 0 * D.U 1)) := by
  rw [Fintype.card_sigma]
  simpa only [card_univ, smul_eq_mul] using
    sum_le_card_nsmul univ (fun j => Fintype.card (D.Fiber K j))
      (9 * (D.U 0 * D.U 1)) (fun j _ => D.fiber_card_le K j)

local notation "φ" => Int.castRingHom (𝓞 K)

def P := (D.S i).P (D.coprime j) (D.hU i) (D.hm i)

def xi (w : D.Label K) (i : Fin 2) : 𝓞 K := (w.2 i).val
def yi (w : D.Label K) (i : Fin 2) : 𝓞 K :=
  ((D.P w.1 i).map φ).eval (D.xi w i)
def point (w : D.Label K) : Probes.Vars k → 𝓞 K :=
  Probes.point (D.xi w) (D.yi w) (D.radix w.1) (fun b => (D.digit w.1 b:𝓞 K))

theorem eval_zero (w : D.Label K) (i : Fin 2) :
    (((D.S i).sim (D.coprime w.1)).map φ).eval (D.xi w i) = 0 :=
  ((D.S i).active_mem (D.coprime w.1) (w.2 i).property).1

theorem denom_ne (w : D.Label K) (i : Fin 2) (H H' : ℤ[X]) :
    (((D.S i).aux (D.coprime w.1) H H').D₁.map φ).eval (D.xi w i) ≠ 0 :=
  ((D.S i).active_mem (D.coprime w.1) (w.2 i).property).2 H H'

theorem equation (w : D.Label K) (i : Fin 2) :
    (∏ b : Fin (D.l i + D.U i), (D.xi w i - (b.val:𝓞 K))) =
      (D.G w.1:𝓞 K) * D.yi w i :=
  (D.S i).eval_P (D.coprime w.1) φ (D.hU i) (D.hm i) (D.eval_zero w i)

theorem digit_eq (w : D.Label K) :
    (∑ b : Fin k, (D.radix w.1:𝓞 K)^b.val * (D.digit w.1 (Probes.front b):𝓞 K)) = (D.G w.1:𝓞 K) := by
  simp only [G,digit_front,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem equation_map {R : Type*} [CommRing R] (f : 𝓞 K →+* R)
    (w : D.Label K) (i : Fin 2) :
    (∏ b : Fin (D.l i + D.U i), (f (D.xi w i) - (b.val:R))) =
      (∑ b : Fin k, (D.radix w.1:R)^b.val * (D.digit w.1 (Probes.front b):R)) * f (D.yi w i) := by
  simpa only [← D.digit_eq w,map_sum,map_mul,map_pow,map_natCast] using
    Probes.map_falling_eq_mul f _ _ _ _ (D.equation w i)

variable (hs : D.Splits K) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
variable (u : Probes.Labels D.U)
local notation "I" => (v.asIdeal ^ v.e)^D.r

include hs hv in
theorem findAt :
    ∃ w : D.Fiber K j, ∀ i, (w i).val - (node (D.a i) (u i).val : 𝓞 K) ∈ I := by
  have h : ∀ i, ∃ t : ↥(D.active K j i),
      t.val - (node (D.a i) (u i).val : 𝓞 K) ∈ I := by
    intro i
    obtain ⟨t,ht,hx,_⟩ := (D.S i).atPlace v (D.coprime j) hv D.hr (D.hbad j i)
      (u i).isLt (hs j i)
    exact ⟨⟨t,ht⟩,hx⟩
  exact Classical.axiomOfChoice h

def matchAt (hs : D.Splits K) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
    (u : Probes.Labels D.U) : D.Label K :=
  ⟨j,(D.findAt j hs v hv u).choose⟩

@[simp] theorem matchAt_fst : (D.matchAt j hs v hv u).1 = j := rfl

theorem match_x :
    D.xi (D.matchAt j hs v hv u) i - (node (D.a i) (u i).val : 𝓞 K) ∈ I :=
  (D.findAt j hs v hv u).choose_spec i

include hv in
theorem mem_M : (D.M j : 𝓞 K) ∈ I := by
  rw [←pow_mul]
  exact prime_power_mem v hv D.r

theorem match_y :
    D.yi (D.matchAt j hs v hv u) i -
      (trueY (D.a i) (D.l i) (D.U i) (u i).val : 𝓞 K) ∈ I := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  have hN : red (D.M j) (D.N : ℤ) = ↑(D.G j) := by
    rw [map_natCast]; exact D.G_congr j
  have h := (D.S i).match_P I (D.coprime j) (u i).isLt (D.hU i) (D.hm i)
    hN (D.true_eq i (u i)) (D.mem_M j v hv) (D.match_x j i hs v hv u)
  rw [Int.cast_natCast] at h
  exact h

include hv in
theorem match_mod (n : ℕ) :
    ((n % D.M j : ℕ) : 𝓞 K) - (n:𝓞 K) ∈ I := by
  obtain ⟨ψ,_⟩ := int_to_residue I (D.mem_M j v hv)
  rw [← Ideal.Quotient.eq, map_natCast, map_natCast]
  simpa only [map_natCast] using congrArg ψ (ZMod.natCast_mod n (D.M j))

include hv in
theorem match_nat {m n : ℕ} (h : m ≡ n [MOD D.M j]) :
    (m : 𝓞 K) - (n : 𝓞 K) ∈ I := by
  obtain ⟨ψ,_⟩ := int_to_residue I (D.mem_M j v hv)
  rw [← Ideal.Quotient.eq, map_natCast, map_natCast]
  simpa only [map_natCast] using congrArg ψ ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h)

theorem match_point (b : Probes.Vars k) :
    D.point (D.matchAt j hs v hv u) b -
      Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u b ∈ I := by
  rcases b with (i | i) | (_ | b)
  · have h := D.match_x j i hs v hv u
    rw [node,Int.cast_add,Int.cast_natCast,Int.cast_natCast] at h
    exact h
  · exact D.match_y j i hs v hv u
  · exact D.match_mod j v hv D.θ
  · exact D.match_nat j v hv (D.digit_congr j b)

theorem match_abv (b : Probes.Vars k) :
    v.abv ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u b : K)
      - (D.point (D.matchAt j hs v hv u) b : K)) ≤
       Real.exp (-(D.r * Real.log (D.ℓ j))) := by
  rw [← Price.mem_ramified_sub_iff v hv]
  rw [← neg_sub]
  exact (I).neg_mem (D.match_point j hs v hv u b)

theorem match_D (H H' : ℤ[X]) :
    (((D.S i).aux (D.coprime j) H H').D₁.map φ).eval
      (D.xi (D.matchAt j hs v hv u) i) -
      ((((D.S i).base H).D₁.eval (node (D.a i) (u i).val) : ℤ) : 𝓞 K) ∈ I := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  exact (D.S i).match_D I (D.coprime j) H H' (D.mem_M j v hv) (D.match_x j i hs v hv u)

theorem match_unit (H H' : ℤ[X]) :
    (((D.S i).aux (D.coprime j) H H').D₁.map φ).eval
      (D.xi (D.matchAt j hs v hv u) i) ∉ v.asIdeal := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  have hle : I ≤ v.asIdeal :=
    (Ideal.pow_le_self D.hr.ne').trans (Ideal.pow_le_self v.e_pos.ne')
  exact (D.S i).match_unit v.asIdeal (D.coprime j) H H' (D.good j i) (u i).isLt
    (hle (D.mem_M j v hv)) (hle (D.match_x j i hs v hv u))

end Plan

end Singmaster.Roots
