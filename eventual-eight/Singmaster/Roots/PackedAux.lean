import Singmaster.Roots.PackedTruth

/-! Auxiliary fixed-column digits: change only the units digit of each
affected block by a multiple of the local modulus. No division by the
radix is needed, so a zero auxiliary radix causes no difficulty. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Packed
open Singmaster.Probes DigitArithmetic

variable {d k E h : ℕ}

structure Shadow (D : Layout d k E h) where
  M : ℕ
  B : ℕ
  G : ℕ
  source : Fin (data k) → ℕ
  coprime : M.Coprime G

namespace Shadow
variable {D : Layout d k E h} (S : Shadow D)

def res (j : Fin (data k)) := S.source j % S.M
def rowPre : ℕ := value S.B (fun j => S.res (D.extra.a j))
def row : ℕ := repairRow S.coprime S.rowPre d
def fixedY : ℕ := S.row.descFactorial d / S.G
def remPre (e : Fin (E+1)) (i : Fin (E*k+1)) : ℕ :=
  value S.B (fun j => S.res (D.extra.v e i j))
def quoPre (e : Fin (E+1)) (i : Fin (E*k+1)) : ℕ :=
  value S.B (fun j => S.res (D.extra.w e i j))
def target (e : Fin (E+1)) (i : Fin (E*k+1)) : ℕ :=
  S.G^e.val*S.B^i.val+S.res (D.extra.neg e i)
def other (e : Fin (E+1)) (i : Fin (E*k+1)) : ℕ :=
  S.remPre e i+S.G^h*S.quoPre e i

def group (hh : 0 < h*k) : Tag d k E h → ℕ
  | .inl i => raise0 (Nat.zero_lt_succ _) (fun j => S.res (D.extra.a j)) (S.row-S.rowPre) i
  | .inr (.inl _) => S.fixedY
  | .inr (.inr ((e,i),.inl j)) =>
      raise0 hh (fun j => S.res (D.extra.v e i j)) (plus (S.target e i) (S.other e i)) j
  | .inr (.inr ((e,i),.inr (.inl _))) =>
      S.res (D.extra.neg e i) + minus (S.target e i) (S.other e i)
  | .inr (.inr ((e,i),.inr (.inr j))) => S.res (D.extra.w e i j)

def digits (hh : 0 < h*k) : Fin (data k) → ℕ :=
  Function.extend D.merge (Sum.elim (fun j => S.res (front j)) (S.group hh)) S.res

@[simp] theorem digits_front (hh : 0 < h*k) (j : Fin k) :
    S.digits hh (front j) = S.res (front j) :=
  D.merge_injective.extend_apply _ _ (.inl j)

@[simp] theorem digits_tail (hh : 0 < h*k) (j : Tag d k E h) :
    S.digits hh (D.index j) = S.group hh j :=
  D.merge_injective.extend_apply _ _ (.inr j)

theorem all_le (hh : 0 < h*k) {L : ℕ}
    (hr : ∀ j, S.res j ≤ L) (hg : ∀ j, S.group hh j ≤ L) (j : Fin (data k)) :
    S.digits hh j ≤ L := by
  by_cases hj : ∃ z, D.merge z = j
  · obtain ⟨z,rfl⟩ := hj
    rw [digits,D.merge_injective.extend_apply]
    cases z with
    | inl z => exact hr _
    | inr z => exact hg _
  · unfold digits
    rw [Function.extend_apply' _ _ _ hj]
    exact hr _

theorem row_ge (hM : 0 < S.M) (hG : 0 < S.G) : S.rowPre+d+1 ≤ S.row :=
  repairRow_ge S.coprime hM hG _ _

theorem row_value (hh : 0 < h*k) (hM : 0 < S.M) (hG : 0 < S.G) :
    value S.B (fun j => S.digits hh (D.extra.a j)) = S.row := by
  simp only [Layout.extra,digits_tail,group,value_raise0]
  change S.rowPre+(S.row-S.rowPre) = S.row
  have h := S.row_ge hM hG
  omega

theorem rem_value (hh : 0 < h*k) (e : Fin (E+1)) (i : Fin (E*k+1)) :
    value S.B (fun j => S.digits hh (D.extra.v e i j)) =
      S.remPre e i + plus (S.target e i) (S.other e i) := by
  simp only [Layout.extra,digits_tail,group,value_raise0]
  rfl

theorem quo_value (hh : 0 < h*k) (e : Fin (E+1)) (i : Fin (E*k+1)) :
    value S.B (fun j => S.digits hh (D.extra.w e i j)) = S.quoPre e i := by
  simp only [Layout.extra,digits_tail,group]
  rfl

theorem row_mul (hd : 0 < d) : S.row.descFactorial d = S.G*S.fixedY := by
  unfold fixedY
  apply (Nat.mul_div_cancel' _).symm
  cases d with
  | zero => omega
  | succ d =>
    have hh := repairRow_dvd S.coprime S.rowPre (d+1)
    change S.G ∣ S.row at hh
    generalize he : S.row = a at hh ⊢
    cases a with
    | zero => simp [Nat.zero_descFactorial_succ]
    | succ a =>
      rw [Nat.succ_descFactorial_succ]
      exact dvd_mul_of_dvd_left hh _

theorem ready (hd : 0 < d) (hh : 0 < h*k) (hM : 0 < S.M) (hG : 0 < S.G) :
    D.extra.Ready S.B S.G (S.digits hh) := by
  change d ≤ value S.B _ ∧
    (value S.B _).descFactorial d = S.G * S.digits hh D.extra.y ∧ _
  rw [S.row_value hh hM hG]
  refine ⟨(by have := S.row_ge hM hG; omega), ?_, ?_⟩
  · simpa only [Layout.extra,digits_tail,group] using S.row_mul hd
  · intro e i
    change S.G^e.val*S.B^i.val + S.digits hh (D.extra.neg e i) =
      value S.B (fun j => S.digits hh (D.extra.v e i j)) +
      S.G^h * value S.B (fun j => S.digits hh (D.extra.w e i j))
    rw [S.rem_value hh,S.quo_value hh]
    simp only [Layout.extra,digits_tail,group]
    rw [← Nat.add_assoc,Nat.add_right_comm (S.remPre e i)]
    exact balance (S.target e i) (S.other e i)

theorem res_modEq (j : Fin (data k)) : S.res j ≡ S.source j [MOD S.M] :=
  Nat.mod_modEq _ _

variable {θ N : ℕ} (hB : S.B ≡ θ [MOD S.M]) (hN : S.G ≡ N [MOD S.M])
  (hsrc : D.extra.Ready θ N S.source)

include hB hN hsrc in
theorem target_modEq (e : Fin (E+1)) (i : Fin (E*k+1)) :
    S.target e i ≡ S.other e i [MOD S.M] := by
  have hta := ((hN.pow e.val).mul (hB.pow i.val)).add (S.res_modEq (D.extra.neg e i))
  have hv := value_modEq hB (fun j => S.res_modEq (D.extra.v e i j))
  have hw := value_modEq hB (fun j => S.res_modEq (D.extra.w e i j))
  have ho := hv.add ((hN.pow h).mul hw)
  change S.target e i ≡ _ [MOD S.M] at hta
  change S.other e i ≡ _ [MOD S.M] at ho
  rw [hsrc.2.2 e i] at hta
  exact hta.trans ho.symm

include hB hN hsrc in
theorem fixedY_modEq (hd : 0 < d) (hM : 0 < S.M) (hG : 0 < S.G) :
    S.fixedY ≡ S.source D.extra.y [MOD S.M] := by
  have hr := (repairRow_modEq S.coprime S.rowPre d).trans
    (value_modEq hB (fun j => S.res_modEq (D.extra.a j)))
  change S.row ≡ _ [MOD S.M] at hr
  have hp := descFactorial_modEq hr d (by have := S.row_ge hM hG; omega) hsrc.1
  apply div_modEq S.coprime.symm hp (S.row_mul hd)
  rw [value,hsrc.2.1]
  exact hN.symm.mul (Nat.ModEq.refl _)

include hB hN hsrc in
theorem group_modEq (hd : 0 < d) (hh : 0 < h*k) (hM : 0 < S.M) (hG : 0 < S.G)
    (z : Tag d k E h) : S.group hh z ≡ S.source (D.index z) [MOD S.M] := by
  rcases z with (j|(_|⟨⟨e,i⟩,(j|(_|j))⟩))
  · have hm : S.M ∣ S.row-S.rowPre :=
      (repairRow_modEq S.coprime S.rowPre d).symm.dvd'
    exact (raise0_modEq _ hm j).trans (S.res_modEq _)
  · exact S.fixedY_modEq hB hN hsrc hd hM hG
  · exact (raise0_modEq _ (plus_dvd (S.target_modEq hB hN hsrc e i)) j).trans
      (S.res_modEq _)
  · rename_i u
    cases u
    simpa only [group,add_zero,Layout.extra] using (S.res_modEq (D.extra.neg e i)).add
      (Nat.modEq_zero_iff_dvd.mpr (minus_dvd (S.target_modEq hB hN hsrc e i)))
  · exact S.res_modEq _

include hB hN hsrc in
theorem modEq (hd : 0 < d) (hh : 0 < h*k) (hM : 0 < S.M) (hG : 0 < S.G)
    (j : Fin (data k)) : S.digits hh j ≡ S.source j [MOD S.M] := by
  by_cases hj : ∃ z, D.merge z = j
  · obtain ⟨z,rfl⟩ := hj
    rw [digits,D.merge_injective.extend_apply]
    cases z with
    | inl z => exact S.res_modEq _
    | inr z => exact S.group_modEq hB hN hsrc hd hh hM hG z
  · unfold digits
    rw [Function.extend_apply' _ _ _ hj]
    exact S.res_modEq _

end Shadow
end Singmaster.Roots.Packed

