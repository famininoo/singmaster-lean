import Singmaster.Roots.PackedAux

/-! A polynomial-in-the-radix-exponent height bound for every corrected
auxiliary digit.  Its exponent is dominated by the common packed length. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Packed
open Singmaster.Probes DigitArithmetic

theorem add_pow_le {B x y m : ℕ} (hB : 1 < B) (hx : x ≤ B^m) (hy : y ≤ B^m) :
    x+y ≤ B^(m+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hB)

theorem mul_pow_le {B x y a b : ℕ} (hx : x ≤ B^a) (hy : y ≤ B^b) :
    x*y ≤ B^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem value_pow_le {B M n : ℕ} {a : Fin n → ℕ} (hM : 1 < M) (hB : B ≤ M)
    (ha : ∀ i, a i ≤ M) : value B a ≤ M^(2*n) := by
  have hL : n ≤ M^n :=
    n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hM _)
  rw [two_mul]
  exact (value_le (by omega) hB ha).trans (mul_pow_le hL (le_refl _))

namespace Shadow
variable {d k E h : ℕ} {D : Layout d k E h} (S : Shadow D)

set_option maxHeartbeats 400000 in
theorem digit_size (hk : 12 ≤ k) (hd : d ≤ k) (hE : E ≤ k) (hhk : h ≤ k)
    (hh : 0 < h*k) (hM : 1 < S.M) (hB : S.B < S.M) (hG : 0 < S.G)
    (hGl : S.G ≤ k*S.M^k) (p : Fin (data k)) :
    S.digits hh p+1 ≤ S.M^(data k) := by
  let L := S.M^k
  have hk0 : 0 < k := by omega
  have hM0 : 0 < S.M := by omega
  have hL : 1 < L := one_lt_pow₀ hM hk0.ne'
  have hL0 : 0 < L := by omega
  have hML : S.M ≤ L := by
    simpa only [pow_one,L] using (Nat.pow_le_pow_right hM0 (show 1 ≤ k by omega))
  have hKL : k ≤ L :=
    k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hM _)
  have hr (j : Fin (data k)) : S.res j ≤ S.M := (Nat.mod_lt _ hM0).le
  have hLgrow {x u v : ℕ} (hx : x ≤ L^u) (hu : u ≤ v) : x ≤ L^v :=
    hx.trans (Nat.pow_le_pow_right hL0 hu)
  have hLift {x u v : ℕ} (hx : x ≤ S.M^u) (hu : u ≤ k*v) : x ≤ L^v := by
    simpa only [L,pow_mul] using hx.trans (Nat.pow_le_pow_right hM0 hu)
  have hGL : S.G ≤ L^2 := hGl.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hKL)
  have hpre : S.rowPre ≤ L^4 := by
    apply hLift (value_pow_le hM hB.le (fun _ => hr _))
    have hdiv := Nat.div_le_self k d
    rw [Nat.mul_comm k 4]
    omega
  have hpad : d+2 ≤ L^2 := by
    rw [show (2:ℕ) = 1+1 by omega]
    exact add_pow_le hL (by simpa using hd.trans hKL) (by have : 2 ≤ L := hL; simpa using this)
  have hpre_pad : S.rowPre+d+2 ≤ L^5 := by
    rw [Nat.add_assoc]
    exact add_pow_le hL hpre (hLgrow hpad (by omega))
  have hrow : S.row ≤ L^8 := by
    exact (repairRow_le S.coprime hM0 hG _ _).trans
      (mul_pow_le (mul_pow_le (by simpa using hML) hGL) hpre_pad)
  have hy : S.fixedY ≤ L^(8*k) := by
    calc
      _ ≤ S.row.descFactorial d := Nat.div_le_self _ _
      _ ≤ S.row^d := Nat.descFactorial_le_pow _ _
      _ ≤ (L^8)^d := Nat.pow_le_pow_left hrow d
      _ = L^(8*d) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hL0 (Nat.mul_le_mul_left 8 hd)
  have hv (e : Fin (E+1)) (i : Fin (E*k+1)) : S.remPre e i ≤ L^(2*h) := by
    apply hLift (value_pow_le hM hB.le (fun _ => hr _))
    exact le_of_eq (by ring)
  have hw (e : Fin (E+1)) (i : Fin (E*k+1)) : S.quoPre e i ≤ L^(4*E+4) := by
    apply hLift (value_pow_le hM hB.le (fun _ => hr _))
    rw [show k*(4*E+4) = 2*(2*E*k)+4*k by ring]
    omega
  have hTG (e : Fin (E+1)) : S.G^e.val ≤ L^(2*E) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hGL _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos hL0) (by have := e.isLt; omega))
  have hTB (i : Fin (E*k+1)) : S.B^i.val ≤ L^E := by
    simp only [L,← pow_mul]
    exact (Nat.pow_le_pow_left hB.le _).trans
      (Nat.pow_le_pow_right hM0 (by have := i.isLt; rw [mul_comm k E]; omega))
  have hThird (e : Fin (E+1)) (i : Fin (E*k+1)) :
      S.target e i ≤ L^(3*E+2) := by
    have hA : S.G^e.val*S.B^i.val ≤ L^(2*E+E) := mul_pow_le (hTG e) (hTB i)
    have h₁ : S.res (D.extra.neg e i) ≤ L^1 := by simpa using (hr _).trans hML
    have h₂ := add_pow_le hL (hLgrow hA (show 2*E+E ≤ 3*E+1 by omega))
      (hLgrow h₁ (show 1 ≤ 3*E+1 by omega))
    exact h₂
  have hFourth (e : Fin (E+1)) (i : Fin (E*k+1)) :
      S.other e i ≤ L^(2*h+4*E+5) := by
    have hGpow : S.G^h ≤ L^(2*h) := by rw [pow_mul]; exact Nat.pow_le_pow_left hGL _
    have hmul := mul_pow_le hGpow (hw e i)
    simpa only [other,← Nat.add_assoc] using
      (add_pow_le hL (hLgrow (hv e i) (show 2*h ≤ 2*h+(4*E+4) by omega)) hmul)
  have hres (j : Fin (data k)) : S.res j ≤ L^(8*k+8) := by
    apply hLgrow (u:=1)
    · simpa using (hr j).trans hML
    · omega
  have hg (z : Tag d k E h) : S.group hh z ≤ L^(8*k+9) := by
    rcases z with (j|(_|⟨⟨e,i⟩,(j|(_|j))⟩))
    · refine (raise0_le _ _ _ _).trans ?_
      exact add_pow_le hL (hres _) (hLgrow ((Nat.sub_le ..).trans hrow) (by omega))
    · exact hLgrow hy (by omega)
    · refine (raise0_le _ _ _ _).trans ?_
      exact add_pow_le hL (hres _)
        (hLgrow ((plus_le _ _).trans (hThird e i)) (by omega))
    · exact add_pow_le hL (hres _)
        (hLgrow ((minus_le _ _).trans (hFourth e i)) (by omega))
    · exact hLgrow (hres _) (by omega)
  have hb : S.digits hh p ≤ L^(8*k+9) :=
    S.all_le hh (fun j => hLgrow (hres j) (by omega)) hg p
  have hu : S.digits hh p+1 ≤ L^(8*k+10) :=
    add_pow_le hL hb (Nat.pow_pos hL0)
  have hcut : 8*k+10 ≤ k^3 := by
    have h12 : 12 ≤ k^2 := by
      calc
        _ ≤ k := hk
        _ ≤ _ := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk0
    have h := Nat.mul_le_mul_right k h12
    rw [← pow_succ] at h
    change 12*k ≤ k^3 at h
    omega
  have hcut' : k*(8*k+10) ≤ data k := by
    calc
      _ ≤ k*k^3 := Nat.mul_le_mul_left _ hcut
      _ = k^4 := by ring
      _ ≤ _ := Nat.le_add_left _ _
  rw [show L^(8*k+10) = S.M^(k*(8*k+10)) by change (S.M^k)^(8*k+10) = _; rw [pow_mul]] at hu
  exact hu.trans (Nat.pow_le_pow_right hM0 hcut')

end Shadow
end Singmaster.Roots.Packed

