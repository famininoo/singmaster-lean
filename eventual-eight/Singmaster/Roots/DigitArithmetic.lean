import Singmaster.Roots.Radix
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

/-! Values of radix strings, independent Euclidean data, and a nonnegative
local repair of a signed remainder.  These are the scalar arithmetic
lemmas used by the fixed-column auxiliary points. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.DigitArithmetic

open Finset

def value {u : ℕ} (B : ℕ) (d : Fin u → ℕ) : ℕ :=
  ∑ i, B^i.val * d i

def digits (B x u : ℕ) (i : Fin u) : ℕ :=
  x / B^i.val % B

theorem digits_lt {B x u : ℕ} (hB : 0 < B) (i : Fin u) :
    digits B x u i < B :=
  Nat.mod_lt _ hB

theorem value_digits {B x u : ℕ} (h : x < B^u) :
    value B (digits B x u) = x := by
  have H := Expansion.sum_quot x B u
  rw [Nat.div_eq_of_lt h,mul_zero,add_zero] at H
  unfold value digits
  exact (Fin.sum_univ_eq_sum_range (fun i => B^i * (x / B^i % B)) u).trans H

theorem value_le {B M u : ℕ} {d : Fin u → ℕ}
    (hM : 0 < M) (hB : B ≤ M) (hd : ∀ i, d i ≤ M) :
    value B d ≤ u * M^u := by
  unfold value
  have h (i : Fin u) : B^i.val * d i ≤ M^u := by
    calc
      _ ≤ M^i.val * M := Nat.mul_le_mul (Nat.pow_le_pow_left hB _) (hd i)
      _ = M^(i.val+1) := (pow_succ M i.val).symm
      _ ≤ _ := Nat.pow_le_pow_right hM i.isLt
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ (fun i : Fin u => B^i.val*d i) (M^u) (fun i _ => h i)

theorem value_modEq {B B' M u : ℕ} {d d' : Fin u → ℕ}
    (hB : B ≡ B' [MOD M]) (hd : ∀ i, d i ≡ d' i [MOD M]) :
    value B d ≡ value B' d' [MOD M] := by
  let φ : ℕ →+* ZMod M := Nat.castRingHom _
  have hB' : φ B = φ B' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB
  have hd' (i : Fin u) : φ (d i) = φ (d' i) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hd i)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change φ (value B d) = φ (value B' d')
  simp only [value,map_sum,map_mul,map_pow,hB',hd']

def raise0 {u : ℕ} (h : 0 < u) (d : Fin u → ℕ) (A : ℕ) : Fin u → ℕ :=
  Function.update d ⟨0,h⟩ (d ⟨0,h⟩+A)

theorem value_raise0 {B u : ℕ} (h : 0 < u) (d : Fin u → ℕ) (A : ℕ) :
    value B (raise0 h d A) = value B d + A := by
  cases u with
  | zero => omega
  | succ n =>
    rw [value, Fin.sum_univ_succ, value, Fin.sum_univ_succ]
    have hz : (⟨0,h⟩ : Fin (n+1)) = 0 := rfl
    simp only [raise0,hz,Fin.val_zero,pow_zero,one_mul,Function.update_self]
    have hs : (∑ i : Fin n, B^i.succ.val * (Function.update d 0 (d 0+A)) i.succ) =
        ∑ i : Fin n, B^i.succ.val * d i.succ := by
      apply sum_congr rfl
      intro i _
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    rw [hs]
    omega

theorem raise0_modEq {M u : ℕ} (h : 0 < u) {d : Fin u → ℕ} {A : ℕ} (hA : M ∣ A)
    (i : Fin u) : raise0 h d A i ≡ d i [MOD M] := by
  by_cases hi : i = ⟨0,h⟩
  · subst i
    simpa only [raise0,Function.update_self,add_zero] using
      (Nat.ModEq.refl (d ⟨0,h⟩)).add ((Nat.modEq_zero_iff_dvd).mpr hA)
  · simpa [raise0,hi] using (Nat.ModEq.refl (d i) : d i ≡ d i [MOD M])

theorem raise0_le {u : ℕ} (h : 0 < u) (d : Fin u → ℕ) (A : ℕ) (i : Fin u) :
    raise0 h d A i ≤ d i + A := by
  by_cases hi : i = ⟨0,h⟩
  · subst i
    simp [raise0]
  · simp [raise0,hi]

/-- Pad a CRT representative to permit a nonnegative addition to the
least-significant digit and to keep the falling factorial nontruncated. -/
def repairRow {M G : ℕ} (co : M.Coprime G) (x d : ℕ) : ℕ :=
  (Nat.chineseRemainder co x 0).val + (M*G)*(x+d+1)

theorem repairRow_dvd {M G : ℕ} (co : M.Coprime G) (x d : ℕ) :
    G ∣ repairRow co x d := by
  apply Nat.dvd_add
  · exact Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder co x 0).property.2
  · exact dvd_mul_of_dvd_left (dvd_mul_left G M) _

theorem repairRow_modEq {M G : ℕ} (co : M.Coprime G) (x d : ℕ) :
    repairRow co x d ≡ x [MOD M] := by
  unfold repairRow
  simpa only [add_zero] using (Nat.chineseRemainder co x 0).property.1.add
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right M G) _))

theorem repairRow_ge {M G : ℕ} (co : M.Coprime G) (hM : 0 < M) (hG : 0 < G)
    (x d : ℕ) : x+d+1 ≤ repairRow co x d := by
  have hh : 1 ≤ M*G := Nat.succ_le_of_lt (Nat.mul_pos hM hG)
  have hp := Nat.mul_le_mul_right (x+d+1) hh
  unfold repairRow
  omega

theorem repairRow_le {M G : ℕ} (co : M.Coprime G) (hM : 0 < M) (hG : 0 < G)
    (x d : ℕ) : repairRow co x d ≤ M*G*(x+d+2) := by
  unfold repairRow
  calc
    _ ≤ (M*G)+(M*G)*(x+d+1) :=
      Nat.add_le_add_right (Nat.chineseRemainder_lt_mul co x 0 hM.ne' hG.ne').le _
    _ = (M*G)*(x+d+2) := by ring

def plus (a b : ℕ) := a-b
def minus (a b : ℕ) := b-a

theorem balance (a b : ℕ) : a+minus a b = b+plus a b := by
  unfold plus minus
  omega

theorem plus_dvd {M a b : ℕ} (h : a ≡ b [MOD M]) : M ∣ plus a b := h.symm.dvd'
theorem minus_dvd {M a b : ℕ} (h : a ≡ b [MOD M]) : M ∣ minus a b := h.dvd'
theorem plus_le (a b : ℕ) : plus a b ≤ a := Nat.sub_le ..
theorem minus_le (a b : ℕ) : minus a b ≤ b := Nat.sub_le ..

theorem div_modEq {M G P Q Y : ℕ} (co : G.Coprime M)
    (h : P ≡ Q [MOD M]) (hP : P = G*Y) {Z : ℕ}
    (hQ : Q ≡ G*Z [MOD M]) : Y ≡ Z [MOD M] := by
  rw [hP] at h
  exact Nat.ModEq.cancel_left_of_coprime co.symm (h.trans hQ)

theorem descFactorial_modEq {M a b : ℕ} (h : a ≡ b [MOD M]) (d : ℕ)
    (ha : d ≤ a) (hb : d ≤ b) : a.descFactorial d ≡ b.descFactorial d [MOD M] := by
  induction d with
  | zero => exact Nat.ModEq.refl 1
  | succ n ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    have hh : a-n ≡ b-n [MOD M] := by
      apply Nat.ModEq.add_right_cancel' n
      simpa only [Nat.sub_add_cancel (le_trans (Nat.le_succ _) ha),
        Nat.sub_add_cancel (le_trans (Nat.le_succ _) hb)] using h
    exact hh.mul (ih (by omega) (by omega))

end Singmaster.Roots.DigitArithmetic

