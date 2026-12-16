import Singmaster.ProbeCoords
import OAI.NumberTheory.ABC.Split.Displacement
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

/-- The ordinary coordinate point with two (X) and (Y) coordinates,
the radix, and the digit coordinates. -/
def point {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R) : Vars k → R
  | .inl (.inl i) => X i
  | .inl (.inr i) => Y i
  | .inr none => θ
  | .inr (some i) => d i

@[simp] theorem point_x {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R)
    (i : Fin 2) : point X Y θ d (x i) = X i := rfl
@[simp] theorem point_y {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R)
    (i : Fin 2) : point X Y θ d (y i) = Y i := rfl
@[simp] theorem point_theta {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R) :
    point X Y θ d theta = θ := rfl
@[simp] theorem point_digit {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R)
    (i : Fin (data k)) : point X Y θ d (digit i) = d i := rfl

theorem point_map {R S : Type*} {k : ℕ} (f : R → S)
    (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R) :
    f ∘ point X Y θ d = point (f ∘ X) (f ∘ Y) (f θ) (f ∘ d) := by
  funext i
  rcases i with (i|i)|(i|_)
    <;> rfl

theorem eval_point_digitPoly {R : Type*} [CommRing R] {k : ℕ}
    (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R) :
    eval (point X Y θ d) (digitPoly (σ:=Vars k) R theta prefixDigit) =
      ∑ i : Fin k, θ^i.val * d (front i) := by
  simp only [digitPoly,prefixDigit,map_sum,map_mul,map_pow,eval_X,point_theta,point_digit]

theorem eval_point_digits {R : Type*} [Field R] {k : ℕ}
    (X Y : Fin 2 → R) (θ : R) (d : Fin (data k) → R) :
    eval (point X Y θ d) (digits R k) = ∑ i : Fin k, θ^i.val * d (front i) :=
  eval_point_digitPoly X Y θ d

variable {K : Type*} [Field K] {p s k : ℕ} [Fact p.Prime]

@[simp] theorem wThrough_point_sx (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin (data k) → W p s K)
    (i : Fin 2) : wThrough (substitute K p s k) (point X Y θ d) (sx i) = X i := by
  exact map_waeval_wx (point X Y θ d) (x i)

@[simp] theorem wThrough_point_sy (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin (data k) → W p s K)
    (i : Fin 2) : wThrough (substitute K p s k) (point X Y θ d) (sy i) = Y i := by
  exact map_waeval_wx (point X Y θ d) (y i)

@[simp] theorem wThrough_point_sg (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin (data k) → W p s K) :
    wThrough (substitute K p s k) (point X Y θ d) sg = ∑ i : Fin k, θ^i.val * d (front i) := by
  simpa only [wThrough,sg,substitute,prefixDigit,point_theta,point_digit] using
    (map_waeval_wDigits (K:=K) (point X Y θ d) theta prefixDigit)

theorem wThrough_point_mem_wCenters_iff (n : Fin 2 → ℕ)
    (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin (data k) → W p s K) :
    wThrough (substitute K p s k) (point X Y θ d) ∈ wCenters p s K sx sg sy n ↔
      ∀ i : Fin 2, (∏ j : Fin (n i), (X i - (j.val : W p s K))) =
        (∑ j : Fin k, θ^j.val * d (front j)) * Y i := by
  change (∀ i : Fin 2, _) ↔ _
  simp only [wThrough_point_sx,wThrough_point_sy,wThrough_point_sg]

/-- The product equation commutes with every homomorphism of commutative rings. -/
theorem map_falling_eq_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (X G Y : R) (n : ℕ)
    (h : (∏ j : Fin n, (X - (j.val:R))) = G*Y) :
    (∏ j : Fin n, (f X - (j.val:S))) = f G*f Y := by
  simpa only [map_prod,map_sub,map_natCast,map_mul] using congrArg f h

theorem wThrough_point_mem_wCenters_of_map {R : Type*} [CommRing R]
    (F : R →+* W p s K) (n : Fin 2 → ℕ)
    (X Y : Fin 2 → R) (θ G : R) (d : Fin (data k) → R)
    (hG : (∑ j : Fin k, θ^j.val * d (front j)) = G)
    (h : ∀ i : Fin 2, (∏ j : Fin (n i), (X i - (j.val:R))) = G*Y i) :
    wThrough (substitute K p s k) (point (F ∘ X) (F ∘ Y) (F θ) (F ∘ d)) ∈
      wCenters p s K sx sg sy n := by
  rw [wThrough_point_mem_wCenters_iff]
  intro i
  have hG' := congrArg F hG
  simp only [map_sum,map_mul,map_pow] at hG'
  simpa only [Function.comp_apply,hG'] using map_falling_eq_mul F (X i) G (Y i) (n i) (h i)

omit [Field K] in
theorem center_eq_base_of_fixed {R : Type*} [CommRing R] [NeZero s] {σ : Type*}
    (ζ : σ → W p s R) (h : ∀ i, (W.base (ζ i))^p = W.base (ζ i)) :
    Split.center ζ = fun i => W.base (ζ i) := by
  funext i
  have aux (n : ℕ) : (W.base (ζ i))^(p^n) = W.base (ζ i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,h i]
  exact aux (s-1)

omit [Field K] in
theorem center_eq_base_of_base_intCast {R : Type*} [CommRing R] [CharP R p] [NeZero s]
    {σ : Type*} (ζ : σ → W p s R) (h : ∀ i, ∃ z : ℤ, W.base (ζ i) = (z:R)) :
    Split.center ζ = fun i => W.base (ζ i) := by
  apply center_eq_base_of_fixed
  intro i
  obtain ⟨z,hz⟩ := h i
  rw [hz]
  simpa only [iterateFrobenius_def,pow_one] using map_intCast (iterateFrobenius R p 1) z

omit [Field K] in
theorem center_eq_base_of_intCast {R : Type*} [CommRing R] [CharP R p] [NeZero s]
    {σ : Type*} (ζ : σ → W p s R) (h : ∀ i, ∃ z : ℤ, ζ i = (z:W p s R)) :
    Split.center ζ = fun i => W.base (ζ i) := by
  apply center_eq_base_of_base_intCast
  intro i
  obtain ⟨z,hz⟩ := h i
  exact ⟨z,by simp only [hz,map_intCast]⟩

omit [Field K] in
theorem center_zmod_eq_base [NeZero s] {σ : Type*} (ζ : σ → W p s (ZMod p)) :
    Split.center ζ = fun i => W.base (ζ i) :=
  center_eq_base_of_base_intCast ζ (fun i => by
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective (W.base (ζ i))
    exact ⟨z,hz.symm⟩)

end Singmaster.Probes
