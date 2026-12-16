import Singmaster.Roots.PackedLayout
import Singmaster.Roots.DigitArithmetic
import Mathlib.Tactic.Positivity

/-! Exact radix data at a true fixed-column label. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Packed
open Singmaster.Probes DigitArithmetic

variable {d k E h : ℕ}

def products (B N : ℕ) (e i : ℕ) : ℕ := N^e*B^i
def rest (B N h : ℕ) (e i : ℕ) : ℕ := products B N e i % N^h
def quot (B N h : ℕ) (e i : ℕ) : ℕ := products B N e i / N^h

def trueGroup (B N a : ℕ) : Tag d k E h → ℕ
  | .inl i => digits B a (k/d+2) i
  | .inr (.inl _) => d.factorial
  | .inr (.inr ((e,i),.inl j)) => digits B (rest B N h e.val i.val) (h*k) j
  | .inr (.inr ((_ ,_),.inr (.inl _))) => 0
  | .inr (.inr ((e,i),.inr (.inr j))) => digits B (quot B N h e.val i.val) (2*E*k+2) j

namespace Layout
variable (D : Layout d k E h)

def truth (B N a : ℕ) : Fin (data k) → ℕ :=
  D.pack (digits B N k) (trueGroup B N a)

@[simp] theorem truth_front (B N a : ℕ) (i : Fin k) :
    D.truth B N a (front i) = digits B N k i :=
  D.pack_front _ _ i

theorem truth_head {B N a : ℕ} (hN : N < B^k) :
    (∑ i : Fin k, B^i.val * D.truth B N a (front i)) = N := by
  simpa only [truth_front,DigitArithmetic.value] using value_digits hN

theorem truth_lt {B N a : ℕ} (hB : 0 < B) (hy : d.factorial < B)
    (x : Fin (data k)) : D.truth B N a x < B := by
  have hl (i : Fin k) := (digits_lt (x:=N) hB i).le
  have hr (i : Tag d k E h) : trueGroup B N a i ≤ B-1 := by
    rcases i with (i|(_|⟨⟨e,j⟩,(i|(_|i))⟩))
    · exact Nat.le_sub_one_of_lt (digits_lt hB i)
    · exact Nat.le_sub_one_of_lt hy
    · exact Nat.le_sub_one_of_lt (digits_lt hB i)
    · exact Nat.zero_le _
    · exact Nat.le_sub_one_of_lt (digits_lt hB i)
  exact lt_of_le_of_lt (D.pack_le (fun i => Nat.le_sub_one_of_lt (digits_lt hB i)) hr x)
    (by omega)

theorem rest_lt {B N : ℕ} (hN0 : 0 < N) (hN : N < B^k) (e i : ℕ) :
    rest B N h e i < B^(h*k) := by
  unfold rest
  have h₁ : N^h ≤ (B^k)^h := Nat.pow_le_pow_left hN.le _
  rw [← pow_mul,mul_comm k h] at h₁
  exact (Nat.mod_lt _ (Nat.pow_pos hN0)).trans_le h₁

theorem quot_lt {B N : ℕ} (hB : 1 < B) (hN : N < B^k)
    (e : Fin (E+1)) (i : Fin (E*k+1)) :
    quot B N h e.val i.val < B^(2*E*k+2) := by
  have he : e.val ≤ E := by have := e.isLt;omega
  have hi : i.val ≤ E*k := by have := i.isLt;omega
  have hh : k*e.val+i.val ≤ 2*E*k := by
    have hl := Nat.mul_le_mul_left k he
    rw [mul_comm k E] at hl
    rw [Nat.mul_assoc 2 E k,two_mul]
    omega
  unfold quot products
  calc
    _ ≤ N^e.val * B^i.val := Nat.div_le_self _ _
    _ ≤ (B^k)^e.val * B^i.val :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN.le _)
    _ = B^(k*e.val+i.val) := by rw [pow_add,pow_mul]
    _ < _ := Nat.pow_lt_pow_right hB (by omega)

theorem truth_ready {B N a : ℕ} (hB : 1 < B) (hN0 : 0 < N) (hN : N < B^k)
    (ha : a < B^(k/d+2)) (hd : d ≤ a) (hc : a.choose d = N) :
    D.extra.Ready B N (D.truth B N a) := by
  unfold Extra.Ready
  have hA : (∑ i, B^i.val * D.truth B N a (D.extra.a i)) = a := by
    simpa only [truth,extra,pack_tail,trueGroup,DigitArithmetic.value] using
      (value_digits ha : value B (digits B a (k/d+2)) = a)
  rw [hA]
  refine ⟨hd,?_,?_⟩
  · simp only [truth,extra,pack_tail,trueGroup]
    rw [Nat.descFactorial_eq_factorial_mul_choose,hc,mul_comm]
  · intro e i
    have hv : (∑ j, B^j.val * D.truth B N a (D.extra.v e i j)) =
        rest B N h e.val i.val := by
      simpa only [truth,extra,pack_tail,trueGroup,DigitArithmetic.value] using
        (value_digits (rest_lt (k:=k) (h:=h) hN0 hN e.val i.val))
    have hw : (∑ j, B^j.val * D.truth B N a (D.extra.w e i j)) =
        quot B N h e.val i.val := by
      simpa only [truth,extra,pack_tail,trueGroup,DigitArithmetic.value] using
        (value_digits (quot_lt (h:=h) hB hN e i))
    rw [hv,hw]
    simp only [truth,extra,pack_tail,trueGroup,add_zero]
    exact (Nat.mod_add_div (products B N e.val i.val) (N^h)).symm

end Layout
end Singmaster.Roots.Packed

