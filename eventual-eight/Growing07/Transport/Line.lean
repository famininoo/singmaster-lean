import Growing07.Transport.Works

/-!
# Ordinary lines and low-height repairs over the integers
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open Real (exp)
open scoped Classical

variable {R S D E σ : Type} [CommRing R] [CommRing S] [Fintype σ] [DecidableEq σ]
  {s m ν b L : ℕ} [NeZero s] {P : Profile σ s} {T W₁ ω ε : ℝ}


/-- Exact congruence, stronger than the common-unit comparison needed in the end. -/
def Copies (L b : ℕ) (A C : Matrix D D R) : Prop :=
  ∀ (S : Type) [CommRing S] (f : R →+* S), (L:S)^b = 0 → A.map f = C.map f

namespace Copies
variable {A A' C C' : Matrix D D R}

theorem refl (L b : ℕ) (A : Matrix D D R) : Copies L b A A := fun _ _ _ _ => rfl

theorem trans [Fintype D] (h : Copies L b A C) (h' : Copies L b A' C') :
    Copies L b (A'*A) (C'*C) := by
  intro S _ f hp
  rw [Matrix.map_mul,Matrix.map_mul,h S f hp,h' S f hp]

theorem reindex (h : Copies L b A C) (e e' : E → D) :
    Copies L b (A.submatrix e' e) (C.submatrix e' e) := by
  intro S _ f hp
  exact congrArg (fun M => M.submatrix e' e) (h S f hp)

theorem block [DecidableEq E] {A C : E → Matrix D D R}
    (h : ∀ e, Copies L b (A e) (C e)) :
    Copies L b (Matrix.blockDiagonal A) (Matrix.blockDiagonal C) := by
  intro S _ f hp
  rw [Matrix.blockDiagonal_map _ _ (map_zero f),Matrix.blockDiagonal_map _ _ (map_zero f)]
  exact congrArg Matrix.blockDiagonal (funext fun e => h e S f hp)

theorem first [DecidableEq E] {A C : E → Matrix D D R}
    (h : ∀ e, Copies L b (A e) (C e)) :
    Copies L b (firstBlock A) (firstBlock C) :=
  (block h).reindex (Equiv.prodComm ..) (Equiv.prodComm ..)

end Copies

def residues (L b : ℕ) (z : ℤ) (l : ℕ) : ℤ :=
  if l = 0 then 1 else z^l % ((L^b:ℕ):ℤ)

@[simp] theorem residues_zero (L b : ℕ) (z : ℤ) : residues L b z 0 = 1 := by simp [residues]

theorem natAbs_residue {N : ℕ} (hN : 0 < N) (z : ℤ) : (z % (N:ℤ)).natAbs ≤ N := by
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  have he := Int.emod_lt_of_pos z hn
  have he' := Int.natAbs_of_nonneg (Int.emod_nonneg z hn.ne')
  omega

theorem residues_size (hL : 0 < L) (b : ℕ) (z : ℤ) (l : ℕ) :
    (residues L b z l).natAbs ≤ L^b := by
  rw [residues]
  split
  · simpa using (show 1 ≤ L^b from pow_pos hL b)
  · exact natAbs_residue (pow_pos hL b) _

theorem residues_cast (z : ℤ) (l : ℕ) (h : (L:S)^b = 0) :
    (residues L b z l : S) = (z:S)^l := by
  rw [residues]
  split
  · subst l; simp
  · have e := congrArg (Int.castRingHom S) (Int.emod_add_mul_ediv (z^l) ((L^b:ℕ):ℤ))
    simpa only [map_add,map_mul,map_natCast,Nat.cast_pow,h,zero_mul,add_zero,map_pow,
      Int.coe_castRingHom] using e

def lineBlock (d : Direction σ s) (z : ℤ) (g : G σ s ℤ) (i : Hermite.Slot m ν) :=
  g * line d (z+i.1.val)

def plainLine (R : Type) [CommRing R] (m ν : ℕ) (z : ℤ) :
    Matrix (Hermite.Slot m ν) (Hermite.Slot m ν) R :=
  Hermite.matrix (z:R)

def repairLine (R : Type) [CommRing R] (m ν L b : ℕ) (z z' : ℤ) :
    Matrix (Hermite.Slot m ν) (Hermite.Slot m ν) R :=
  Axis.corrected b (fun l => (residues L b (z'-z) l : R)) (z:R)

theorem repairLine_copies {z z' : ℤ} (hd : (L:ℤ) ∣ z'-z) :
    Copies L b (repairLine R m ν L b z z') (plainLine R m ν z') := by
  intro S _ f h
  rw [repairLine,Axis.corrected_map,plainLine,Hermite.matrix_map,map_intCast,map_intCast]
  apply Axis.corrected_eq_matrix
  · rw [← Int.cast_sub]
    obtain ⟨k,hk⟩ := hd
    rw [hk,Int.cast_mul,mul_pow,Int.cast_natCast,h,zero_mul]
  · intro l _
    rw [Function.comp_apply,map_intCast,← Int.cast_sub]
    exact residues_cast _ _ h

def axisCost (m ν : ℕ) (T : ℝ) : ℝ := 6*m*ν*(T+1)

theorem norm_int (f : ℤ →+* ℂ) (z : ℤ) : ‖f z‖ = (z.natAbs:ℝ) := by
  rw [show f = Int.castRingHom ℂ by exact Subsingleton.elim _ _,Int.coe_castRingHom,
    Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]

theorem integer_design [CharZero R] {z : ℤ} {w : ℕ → ℤ}
    (hb : 0 < b) (hw : w 0 = 1) (hν : b ≤ ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T)
    (hW : ∀ l < b, (w l).natAbs ≤ exp W₁) :
    Design (Axis.corrected (m:=m) (ν:=ν) b (fun l => (w l:R)) (z:R)) (W₁+axisCost m ν T) := by
  have hsmall : (Axis.Op.mk z 1 b w).Small m ν T W₁ := by
    refine ⟨one_ne_zero,hb,hw,hν,hT,hm,fun f => ?_,fun f => ?_,fun f l hl => ?_⟩
    · rw [norm_int]; exact hz
    · simpa using Real.one_le_exp hT
    · rw [norm_int]; exact hW l hl
  have h := Axis.Op.design (Int.castRingHom ℚ) (RingHom.injective_int _) hsmall
  have h' := h.map (Int.castRingHom R) (RingHom.injective_int _)
  change Design ((Axis.clear (m:=m) (ν:=ν) b w z 1).map (Int.castRingHom R)) _ at h'
  rw [Axis.map_clear,map_one] at h'
  have e := Axis.clear_eq (m:=m) (ν:=ν) b (fun l => (w l:R)) (z:R) 1
  rw [one_mul,one_pow,one_smul] at e
  rw [← e]
  exact h'

theorem plain_design [CharZero R] {z : ℤ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T) :
    Design (plainLine R m ν z) (axisCost m ν T) := by
  have h := integer_design (R:=R) (w:=fun _ => 1) (W₁:=0) one_pos rfl hν
    hT hm hz (by simp)
  rw [zero_add,Axis.corrected_eq_matrix (z':=(z:R)) (by simp) (by intro l hl; obtain rfl : l = 0 := (by omega); simp)] at h
  exact h

theorem repair_design [CharZero R] {z z' : ℤ} (hL : 0 < L) (hb : 0 < b) (hν : b ≤ ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T)
    (hW : (L:ℝ)^b ≤ exp W₁) :
    Design (repairLine R m ν L b z z') (W₁+axisCost m ν T) := by
  apply integer_design hb (residues_zero ..) hν hT hm hz
  intro l _
  exact le_trans (by exact_mod_cast residues_size hL b (z'-z) l) hW

variable {p : ℕ} [Fact p.Prime]

theorem view_line (P : Profile σ s) (g : Wig σ s p) (a : G σ s ℤ) (d : Direction σ s)
    (z : ℤ) :
    P.view g (lineBlock (m:=m) (ν:=ν) d z a) =
    fun j => sectionAt P.q P.a (g * castMask p a * line d ((z:OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) + j.1.val)) := by
  funext j
  simp only [Profile.view,castMask,lineBlock,map_mul,map_line,map_add,map_natCast,Int.coe_castRingHom,mul_assoc]

theorem plain_works [CharZero R] {z : ℤ} (d : Direction σ s) (a : G σ s ℤ)
    (hfit : Fit σ s 1 P.q m ν P.a ω) (hν : 0 < ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T) :
    Works P (lineBlock d 0 a) (lineBlock d z a)
      (plainLine R m ν z) (axisCost m ν T) (loss σ s P.a ω) := by
  refine ⟨plain_design hν hT hm hz, ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp
  intro _ f g
  rw [view_line,view_line]
  unfold Sends
  rw [plainLine,Hermite.matrix_map,map_intCast]
  have h := line_move hfit hp (g * castMask p a) d (z:W p s (ZMod p))
  simp only [Int.cast_zero,zero_add,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,map_intCast]
    at h ⊢
  exact h

theorem repair_works [CharZero R] {z z' : ℤ} (d : Direction σ s) (a : G σ s ℤ)
    (hfit : Fit σ s 1 P.q m ν P.a ω) (hL : 0 < L) (hb : 0 < b) (hν : b ≤ ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T)
    (hW : (L:ℝ)^b ≤ exp W₁) (he : (b:ℝ) ≤ ε*ν) :
    Works P (lineBlock d 0 a) (lineBlock d z a)
      (repairLine R m ν L b z z') (W₁+axisCost m ν T) (loss σ s P.a ω + dimCap σ s P.a*ε) := by
  refine ⟨repair_design hL hb hν hT hm hz hW, ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp
  intro _ f g
  rw [view_line,view_line]
  unfold Sends
  rw [repairLine,Axis.corrected_map,map_intCast]
  have h := line_move hfit hp (g * castMask p a) d (z:W p s (ZMod p))
  simp only [Int.cast_zero,zero_add,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,map_intCast]
    at h ⊢
  exact Axis.corrected_leak_rate (y:=fun j : Fin m => sectionAt P.q P.a
    (g * castMask p a * line d ((z:W p s (ZMod p)) + j.val))) _
    (r:=loss σ s P.a ω) h he (card_V_le_B P.pos P.enough)

end Singmaster.Growing.Transport
