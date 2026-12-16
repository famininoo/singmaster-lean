import Singmaster.ProbePoint
import Singmaster.ProbeIndex
import Singmaster.TrueGrid

set_option autoImplicit false

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

/-- The probe point associated to the integer translates and digit data. -/
def truePoint (R : Type*) [CommRing R] (a l U : Fin 2 → ℕ) (θ : ℕ)
    {k : ℕ} (d : Fin (data k) → ℕ) (u : Labels U) : Vars k → R :=
  point (fun i => (a i:R)+(u i).val)
    (fun i => (trueY (a i) (l i) (U i) (u i).val:R)) θ (fun i => (d i:R))

theorem truePoint_map {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (F : R →+* S) (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin (data k) → ℕ) (u : Labels U) :
    F ∘ truePoint R a l U θ d u = truePoint S a l U θ d u := by
  unfold truePoint
  rw [point_map]
  simp only [Function.comp_def,map_add,map_natCast]

theorem eval_truePoint_digits {K : Type*} [Field K] {k : ℕ}
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin (data k) → ℕ) (u : Labels U)
    {N : ℕ} (hN : ∑ i : Fin k, θ^i.val*d (front i) = N) :
    eval (truePoint K a l U θ d u) (digits K k) = (N:K) := by
  rw [truePoint,eval_point_digits]
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : K)) hN

/-- A translated descending factorial becomes the center equation in
every commutative target ring. -/
theorem cast_true_falling_eq {R : Type*} [CommRing R] {a l U u N : ℕ}
    (hu : u ≤ U) (ha : l+U ≤ a) (hN : a.choose l = N) :
    (∏ j : Fin (l+U), (((a:R)+u) - (j.val:R))) =
      (N:R) * (trueY a l U u:R) := by
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ((a:R)+u) - (j:R)),
    ← Nat.cast_add, ← Nat.cast_mul, ← trueGrid_factorization hu hN,
    Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Nat.cast_sub (show j ≤ a+u by have := Finset.mem_range.mp hj; omega)]

variable {K : Type*} [Field K] {p s k : ℕ} [Fact p.Prime]

theorem wThrough_truePoint_mem_wCenters (a l U : Fin 2 → ℕ) (θ : ℕ)
    (d : Fin (data k) → ℕ) (u : Labels U) {N : ℕ}
    (hchoose : ∀ i, (a i).choose (l i) = N) (ha : ∀ i, l i + U i ≤ a i)
    (hN : ∑ i : Fin k, θ^i.val*d (front i) = N) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) ∈
      wCenters p s K sx sg sy (fun i => l i+U i) := by
  rw [truePoint,wThrough_point_mem_wCenters_iff]
  have hN' : ∑ i : Fin k, (θ:W p s K)^i.val*(d (front i) : W p s K) = (N:W p s K) := by
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : W p s K)) hN
  rw [hN']
  intro i
  exact cast_true_falling_eq (u i).isLt.le (ha i) (hchoose i)

@[simp] theorem wThrough_truePoint_sx
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin (data k) → ℕ) (u : Labels U) (i : Fin 2) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) (sx i) =
      (a i : W p s K) + (u i).val := by simp [truePoint]

@[simp] theorem wThrough_truePoint_sy
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin (data k) → ℕ) (u : Labels U) (i : Fin 2) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) (sy i) =
      (trueY (a i) (l i) (U i) (u i).val : W p s K) := by simp [truePoint]

theorem wThrough_truePoint_sg
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin (data k) → ℕ) (u : Labels U) {N : ℕ}
    (hN : ∑ i : Fin k, θ^i.val*d (front i) = N) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) sg = (N : W p s K) := by
  rw [truePoint,wThrough_point_sg]
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : W p s K)) hN

theorem center_truePoint [CharP K p] [NeZero s]
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin (data k) → ℕ) (u : Labels U) :
    Split.center (truePoint (W p s K) a l U θ d u) = truePoint K a l U θ d u := by
  have hz : ∀ i, ∃ z : ℤ, truePoint (W p s K) a l U θ d u i = (z:W p s K) := by
    intro i
    refine ⟨truePoint ℤ a l U θ d u i, ?_⟩
    exact (congrFun (truePoint_map (Int.castRingHom (W p s K)) a l U θ d u) i).symm
  rw [center_eq_base_of_intCast _ hz]
  exact truePoint_map W.base a l U θ d u

end Singmaster.Probes
