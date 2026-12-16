import Growing07.Roots.Window
import Growing07.Roots.Radix

/-! Finite estimates in the outer range.  The shared error meter is
K log(2K), where K is the larger column.  All constants are absolute,
except for the displayed coefficient of log ℓ on the simulation side. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots.Plan
open Real

variable {ι : Type*} {k s q t : ℕ} {η : ℝ} {D : Plan ι k}

structure Large (D : Plan ι k) (s q t : ℕ) (η : ℝ) : Prop where
  shape : Probes.Shape s q t D.N D.a D.l D.U η
  hη : 0 < η
  lower : ∀ i, η*D.l i/2 ≤ D.U i
  cut : s ≤ D.K
  digits : k ≤ D.K

namespace Large
variable (h : D.Large s q t η)
include h

theorem Kbig : 1200 ≤ (D.K:ℝ) :=
  by exact_mod_cast (h.shape.long.trans (h.shape.first 1) : 1200 ≤ D.l 1)

theorem realK : 4 ≤ D.K := by
  have hh : 1200 ≤ D.K := h.shape.long.trans (h.shape.first 1)
  omega

theorem Klog : 1 ≤ log (2*D.K) := by
  have h₁ : 1/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this ⊢; exact this
  have h₂ : log 4 ≤ log (2*D.K) :=
    log_le_log (by norm_num) (by linarith [h.Kbig])
  rw [show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at h₂
  linarith

theorem K_le : (D.K:ℝ) ≤ D.friction :=
  le_mul_of_one_le_right (by positivity) h.Klog

theorem log_le : log (2*D.K) ≤ D.friction :=
  le_mul_of_one_le_left (by linarith [h.Klog]) (by linarith [h.Kbig])

theorem positive : 0 < D.friction := by linarith [h.Kbig,h.K_le]

theorem col (i : Fin 2) : (D.l i:ℝ) ≤ D.K := by
  have : D.l i ≤ D.K := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact h.shape.strict.le
    · exact le_rfl
  exact_mod_cast this

theorem inc (i : Fin 2) : (D.U i:ℝ) ≤ D.K :=
  (Nat.cast_le.mpr (h.shape.extra_le i)).trans (h.col i)

theorem len (i : Fin 2) : ((D.l i + D.U i:ℕ):ℝ) ≤ 2*D.K := by
  rw [Nat.cast_add]
  linarith [h.inc i,h.col i]

theorem log2_le : log 2 ≤ log (2*D.K) :=
  log_le_log (by norm_num) (by linarith [h.Kbig])

theorem log4_le : log 4 ≤ D.friction :=
  (log_le_log (by norm_num) (by linarith [h.Kbig] : (4:ℝ) ≤ 2*D.K)).trans h.log_le

theorem sum_bound {x y : ℝ} (hx : x ≤ D.K) (hy : y ≤ log (2*D.K)) (hx' : 0 ≤ x) :
    x * y ≤ D.friction :=
  (mul_le_mul_of_nonneg_left hy hx').trans
    (mul_le_mul_of_nonneg_right hx (by linarith [h.Klog]))

theorem row (i : Fin 2) :
    D.l i * log (2+(D.a i:ℝ)) ≤ D.L + D.friction := by
  have hh := log_row (h.shape.positive i) h.shape.value_pos (h.shape.big i) (h.shape.choose i)
  have hi : 0 < (D.l i:ℝ) := by exact_mod_cast h.shape.positive i
  have he := h.sum_bound (h.col i)
    (log_le_log (by positivity : 0 < 2*(D.l i:ℝ)) (by linarith [h.col i])) hi.le
  unfold L
  linarith

theorem power_log (i : Fin 2) :
    D.U i * log (nodeSize (D.a i) (D.U i)) ≤ η*D.L + 2*D.friction := by
  have ha : (D.l i:ℝ) ≤ D.a i := by
    exact_mod_cast (show D.l i ≤ D.a i by have := h.shape.big i;omega)
  have hum : (D.U i:ℝ) ≤ D.l i := by exact_mod_cast h.shape.extra_le i
  have hn : nodeSize (D.a i) (D.U i) ≤ 4 * (2+(D.a i:ℝ)) := by unfold nodeSize;linarith
  have ht := log_le_log (by unfold nodeSize; positivity) hn
  rw [log_mul (by norm_num) (by positivity)] at ht
  have h4 : log 4 ≤ log (2*D.K) := log_le_log (by norm_num) (by linarith [h.Kbig])
  have h8 := h.sum_bound (h.inc i) h4 (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (D.U i))
  have h2 := mul_le_mul_of_nonneg_right (h.shape.increments i)
    (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (D.a i)] : 1 ≤ 2+(D.a i:ℝ)))
  have h3 := mul_le_mul_of_nonneg_left (h.row i) h.hη.le
  have h4 := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith [h.shape.hη']) h.positive.le
  linarith

theorem log_one_le {n : ℕ} (hn : (n:ℝ) ≤ D.K) :
    log (1+(n:ℝ)) ≤ log (2*D.K) :=
  log_le_log (by positivity) (by linarith [h.Kbig])

theorem clog : log D.c ≤ 2*D.friction := by
  have hb := log_le_log (zero_lt_one.trans_le D.c_one) D.c_bound
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hb
  have hi (i : Fin 2) := h.sum_bound (h.inc i) (h.log_one_le (h.inc i)) (Nat.cast_nonneg _)
  linarith [hi 0,hi 1]

theorem square_log {x : ℝ} (hx : 0 < x) (hx' : x ≤ 12*D.K) :
    log x ≤ 2 * log (2*D.K) := by
  have hh := log_le_log hx (by nlinarith [h.Kbig] : x ≤ (2*(D.K:ℝ))^2)
  rwa [Real.log_pow,Nat.cast_ofNat] at hh

theorem common (i : Fin 2) :
    log (D.commonCap i s) ≤ 4*D.friction := by
  rw [D.log_commonCap]
  have hh : (s:ℝ) ≤ D.K := by exact_mod_cast h.cut
  have ht := h.square_log (by positivity : 0 < 2+8*(D.U i:ℝ)+s)
    (by linarith [h.Kbig,h.inc i])
  linarith [h.log_le,h.clog]

theorem truth (i : Fin 2) :
    log (D.trueCap i s) ≤ 3*η*D.L + 11*D.friction := by
  rw [D.log_trueCap]
  have ht := h.sum_bound (h.col i) (h.log_one_le (h.col i)) (Nat.cast_nonneg _)
  linarith [h.common i,h.power_log i]


theorem ordinate (i : Fin 2) {u : ℕ} (hu : u < D.U i) :
    log (2 + (trueY (D.a i) (D.l i) (D.U i) u:ℝ)) ≤ η*D.L + 4*D.friction := by
  let y := trueY (D.a i) (D.l i) (D.U i) u
  have hy : 1 ≤ (y:ℝ) := by exact_mod_cast (trueY_pos (u:=u) (D.ha i))
  have hn : (D.a i:ℝ)+D.U i ≤ nodeSize (D.a i) (D.U i) := by
    unfold nodeSize; linarith [Nat.cast_nonneg (α:=ℝ) (D.U i)]
  have hb : (y:ℝ) ≤ (1+(D.l i:ℝ))^D.l i * nodeSize (D.a i) (D.U i)^D.U i := by
    have hh : (y:ℝ) ≤ (D.l i:ℝ)^D.l i * ((D.a i:ℝ)+D.U i)^D.U i :=
      by exact_mod_cast trueY_le hu.le
    exact hh.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by simp) _)
      (pow_le_pow_left₀ (by positivity) hn _) (by positivity) (by positivity))
  have hp := log_le_log (zero_lt_one.trans_le hy) hb
  rw [log_mul (by positivity) (by unfold nodeSize;positivity),log_pow,log_pow] at hp
  have hh := log_le_log (by positivity : 0 < 2+(y:ℝ)) (by linarith : 2+(y:ℝ) ≤ 4*y)
  rw [log_mul (by norm_num) (by positivity)] at hh
  have ht := h.sum_bound (h.col i) (h.log_one_le (h.col i)) (Nat.cast_nonneg _)
  change log (2+(y:ℝ)) ≤ _
  linarith [h.log4_le,h.power_log i]

theorem ratio (i : Fin 2) : ((D.l i + D.U i:ℕ):ℝ) / D.U i ≤ 4/η := by
  have hu : 0 < (D.U i:ℝ) := by exact_mod_cast D.hU i
  rw [div_le_div_iff₀ hu h.hη,Nat.cast_add]
  have h₀ := mul_le_mul_of_nonneg_right
    (show (D.U i:ℝ) ≤ D.l i by exact_mod_cast h.shape.extra_le i) h.hη.le
  linarith [h.lower i]

theorem auxiliary (j : ι) (i : Fin 2) :
    log (D.auxCap j i s) ≤ 20*D.friction + (4/η)*((k:ℝ)+1)*D.r*log (D.ℓ j) := by
  rw [D.log_auxCap]
  let m : ℝ := ((D.l i+D.U i:ℕ):ℝ)
  have hm : m ≤ 2*D.K := h.len i
  have h1 := h.square_log (by unfold m;positivity : 0 < 2+m+6*D.U i)
    (by linarith [h.Kbig,h.inc i])
  have h2 := h.square_log (by positivity : 0 < 1+3*(D.U i:ℝ))
    (by linarith [h.Kbig,h.inc i])
  have hk := h.log_one_le (by exact_mod_cast h.digits : (k:ℝ) ≤ D.K)
  have ht : log (2+m+6*D.U i) + (log 2 + (2*log (1+3*(D.U i:ℝ)) + log (1+(k:ℝ))))
      ≤ 8*log (2*D.K) := by linarith [h.log2_le]
  have hmt := mul_le_mul_of_nonneg_left ht (by unfold m;positivity : 0 ≤ m)
  have hmul : m*(8*log (2*D.K)) ≤ 16*D.friction := by
    unfold friction
    linarith [mul_le_mul_of_nonneg_right hm (zero_le_one.trans h.Klog)]
  let C := ((k:ℝ)+1)*D.r*log (D.ℓ j)
  have hC : 0 ≤ C := by
    have hj := log_nonneg (by exact_mod_cast (D.hp j).one_lt.le : 1 ≤ (D.ℓ j:ℝ))
    unfold C
    positivity
  have hlast : m * (C / D.U i) ≤ 4/η * C := by
    rw [←mul_div_assoc,mul_comm m,mul_div_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_right (h.ratio i) hC
  change log _ + m * (log (2+m+6*D.U i) + (log 2 +
    (2 * log (1 + 3*(D.U i:ℝ)) + log (1+(k:ℝ)) + C/D.U i))) ≤ _
  unfold C at *
  linarith [h.common i]


theorem bad_log (i : Fin 2) (he : 32 * D.friction ≤ D.L) :
    log (D.S i).bad ≤ 20 * D.L^2 := by
  have hN : 0 < D.L := by linarith [h.positive]
  have hp : 0 < ((D.S i).bad:ℝ) := by exact_mod_cast (D.S i).bad_pos
  have hh := log_le_log hp (D.bad_bound i (D.true_size i s))
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
  apply hh.trans
  have ha : log (D.trueCap i s) ≤ 2 * D.L := by
    linarith [h.truth i,mul_le_mul_of_nonneg_right h.shape.hη' hN.le,h.positive]
  have hb : (D.U i:ℝ) ≤ D.L := by linarith [h.inc i,h.K_le,h.positive]
  have hx := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 10*(D.U i:ℝ))
  linarith [mul_le_mul_of_nonneg_right hb hN.le]

theorem forbidden_pos {c₀ : ℕ} (hc₀ : 0 < c₀) : 0 < D.forbidden c₀ :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.shape.value_pos hc₀)
    (Int.natAbs_pos.mpr D.c_pos.ne')) (D.S 0).bad_pos) (D.S 1).bad_pos

theorem forbidden_bound {c₀ : ℕ} (hc₀ : 0 < c₀) (hc : log c₀ ≤ D.L)
    (hL : 50 ≤ D.L) (he : 32 * D.friction ≤ D.L) : log (D.forbidden c₀) ≤ D.L^3 := by
  have h₀ := (D.S 0).bad_pos
  have h₁ := (D.S 1).bad_pos
  have hn := h.shape.value_pos
  have hc' : 0 < (D.c:ℝ) := zero_lt_one.trans_le D.c_one
  have hcast : (D.c.natAbs:ℝ) = D.c := by
    rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,abs_of_pos hc']
  simp only [forbidden,Nat.cast_mul,hcast]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hhigh := mul_le_mul_of_nonneg_right hL (sq_nonneg D.L)
  change D.L + log c₀ + log D.c + _ + _ ≤ _
  nlinarith [h.clog,h.bad_log 0 he,h.bad_log 1 he]

end Large
end Singmaster.Growing.Roots.Plan
