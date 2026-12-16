import Singmaster.Roots.Dimension
/-! Low-order jets of the second block still have the common divisor
N^(B(T−3J)). The proof works in every commutative ring; no appeal to
divisibility in a field, and no clearing of factorials. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin (data k) → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d

open OAI.NumberTheory.ABC

theorem true_digitPoly (hN : ∑ i : Fin k, θ^i.val*d (front i) = N) (u : Labels U) :
    eval (Z u) (digitPoly R theta prefixDigit) = (N:R) := by
  rw [truePoint,eval_point_digitPoly]
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : R)) hN

theorem probe₂_divisible (hN : ∑ i : Fin k, θ^i.val*d (front i) = N)
    (u : Labels U) (v : Probe l η k B C₀ T) (h : Vars k →₀ ℕ)
    (hh : h.degree ≤ J) (P : MvPolynomial (Vars k) R) :
    (N:R) ^ (B*(T-2*J)-J) ∣
      (translate (Z u) (P * probe₂ J v)).coeff h := by
  rcases v with i|i
  · simp [probe₂]
  · let δ := digitPoly R (σ:=Vars k) theta prefixDigit
    let Q := monomial i.val (1:R)
    have hd := Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit)
      (fun _ => translate (Z u) δ) (fun _ => B*(T-2*J)) (translate (Z u) (P*Q)) h hh
    simp only [prod_singleton,constantCoeff_translate,δ,true_digitPoly hN] at hd
    change _ ∣ (translate (Z u) (P * (δ^(B*(T-2*J))*Q))).coeff h
    rw [mul_left_comm, map_mul, map_pow]
    exact hd

theorem corner_divisible (hN : ∑ i : Fin k, θ^i.val*d (front i) = N)
    (u : Labels U) (v : Corner U l η k r B C₀ T) (h : Vars k →₀ ℕ)
    (hh : h.degree ≤ J) :
    (N:R) ^ (B*(T-3*J)) ∣
      (translate (Z u) (corners rectPoly rectPoly rectPoly (probe₂ J) v)).coeff h := by
  by_cases hB : B = 0
  · simp [hB]
  have he : B*(T-3*J) ≤ B*(T-2*J)-J := by
    rw [show T-3*J = (T-2*J)-J by omega,Nat.mul_sub _ _ J]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ (by omega : 0 < B)) _
  rw [corners,← mul_assoc,← mul_assoc]
  exact (pow_dvd_pow _ he).trans (probe₂_divisible hN u _ _ hh _)

theorem multi_degree (k J r : ℕ) (hr : r ≤ sideOrder k J) (b : Idx k r) :
    (multi b).degree ≤ J :=
  (multi_degree_le b).trans ((Nat.mul_le_mul_left _ hr).trans (sideOrder_le _ _))

theorem jet_divisible {α D E δ : Type} (hN : ∑ i : Fin k, θ^i.val*d (front i) = N)
    (hr : r ≤ sideOrder k J) (f : D → α) (g : E → δ) (M : Labels U → Matrix E D R)
    (i : Dir U k r) (x : (α × D × E × δ) × Corner U l η k r B C₀ T) :
    ((N^(B*(T-3*J)):ℕ):R) ∣ maskJet Z multi f g M
      (corners rectPoly rectPoly rectPoly (probe₂ J)) i x := by
  rw [Nat.cast_pow]
  exact dvd_mul_of_dvd_right (corner_divisible hN i.1 x.2 _ (multi_degree k J r hr i.2)) _

end Singmaster.Roots
