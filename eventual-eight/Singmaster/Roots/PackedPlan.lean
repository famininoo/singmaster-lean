import Singmaster.Roots.PackedSize

/-! Packaging the fixed-column auxiliary digit correction as a single
function, independently of the finite set of subsequently chosen primes. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Packed
open Singmaster.Probes

variable {d k E h : ℕ} (D : Layout d k E h)

def Layout.shadow (z : Fin (data k) → ℕ) (M B G : ℕ) (co : M.Coprime G) : Shadow D :=
  ⟨M,B,G,z,co⟩

def Layout.tailMap (z : Fin (data k) → ℕ) (hh : 0 < h*k) (M B G : ℕ) :
    Fin (data k) → ℕ :=
  if co : M.Coprime G then (D.shadow z M B G co).digits hh else fun j => z j % M

theorem Layout.tailMap_apply (z : Fin (data k) → ℕ) (hh : 0 < h*k) {M B G : ℕ}
    (co : M.Coprime G) :
    D.tailMap z hh M B G = (D.shadow z M B G co).digits hh :=
  dif_pos co

theorem Layout.tailMap_front (z : Fin (data k) → ℕ) (hh : 0 < h*k)
    (M B G : ℕ) (j : Fin k) : D.tailMap z hh M B G (front j) = z (front j) % M := by
  unfold Layout.tailMap
  split
  · rw [Shadow.digits_front]
    rfl
  · rfl

/-- A fixed small row fits in the promised radix block once the radix
dominates the fixed constant (2d)^d. -/
theorem row_fits {a B N : ℕ} (hd : 0 < d) (hrow : 2*d ≤ a) (hchoose : a.choose d = N)
    (hB : 0 < B) (hsize : (2*d)^d ≤ B) (hN : N < B^k) :
    a < B^(k/d+2) := by
  have hm : k < d*(k/d+2) := by
    have ha := Nat.mod_add_div k d
    have hb := Nat.mod_lt k hd
    rw [Nat.mul_add,Nat.mul_two]
    omega
  have hs : k+1 ≤ (k/d+2)*d := by rw [mul_comm]; exact hm
  have hp : a^d < (B^(k/d+2))^d := by
    calc
      _ ≤ (2+a)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*d)^d*N := row_power hrow hchoose
      _ ≤ B*N := Nat.mul_le_mul_right _ hsize
      _ < B*B^k := Nat.mul_lt_mul_of_pos_left hN hB
      _ = B^(k+1) := (pow_succ' ..).symm
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right hB hs
  exact lt_of_not_ge (fun h => hp.not_ge (Nat.pow_le_pow_left h _))

end Singmaster.Roots.Packed

