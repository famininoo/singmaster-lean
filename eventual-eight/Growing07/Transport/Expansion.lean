import Growing07.Transport.Fold

/-!
# One geometric expansion step with uniform source and target fibers

The same proof applies to the ordinary and corrected displays. In
particular no cost proportional to the number of distinct prefixes,
offsets or auxiliary labels enters the bound.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport
open Real (exp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s]
  {P : Profile σ s} {D E : Type} [Fintype D] [Fintype E]
  {h : ℝ × ℝ} {r : ℝ} (C : Routing (Γ σ s) (ℝ × ℝ))

omit [Fintype σ] in
theorem batch_right {x y : D × E → Γ σ s}
    (u : ∀ e, C.ride (fun j => x (j,e)) (fun j => y (j,e)) h r) : C.ride x y h r := by
  let e := Equiv.prodComm D E
  have v : C.ride (x ∘ e.symm) (y ∘ e.symm) h r := C.batch u
  exact C.reindex v e e

def growth (s : ℕ) (L : ℝ) := L + gap s L

theorem le_growth (s : ℕ) {L : ℝ} (hL : 0 ≤ L) : L ≤ growth s L :=
  le_add_of_nonneg_right (by unfold gap; positivity)

namespace Geometry
variable (Gm : Geometry σ s) (m : Mesh P) (L d : ℝ)

def off := offsetCost σ s Gm.c₀ Gm.A * exp d * exp (-13*L/16)
def lossTail := (Box.cost σ s Gm.c₀:ℝ)*exp 1*exp (L-growth s L)
def stepErr (r : ℝ) := (Gm.n:ℝ)*(Gm.off L d + r + Gm.off L d) + Gm.lossTail L
def stepH (h : ℝ × ℝ) := Gm.n • h
abbrev LengthSpace := Level σ s (growth s L) × Level σ s L × m.Slots

variable {Gm m L d C}
variable {y : Γ σ s} (Q : Path y.val 1 (Gm.A*radius (growth s L)) Gm.n)

def place (k : ℕ) : Γ σ s := ⟨Q.mask k,Q.integral k⟩

@[simp] theorem place_zero : Gm.place Q 0 = 1 := Subtype.ext Q.start
@[simp] theorem place_top : Gm.place Q Gm.n = y := Subtype.ext Q.finish
theorem place_step (k : ℕ) :
    Gm.place Q (k+1) = Gm.place Q k * stroke (Q.dir k) (Q.t k) := Subtype.ext (Q.step_eq k)

variable (hL : 0 ≤ L) (hd : d ≤ 15*L/16) (hm : (m.m:ℝ) ≤ exp (d+L/16))
  (u : ∀ i t, Int.natAbs t ≤ Gm.A*radius (growth s L) →
    C.ride (row m i 0) (row m i t) h r)

include hL hd hm in
theorem offset_match (k : ℕ) (j : m.Slots) :
    Match (fun a : Level σ s L => box a * Gm.place Q k * row m (Q.dir k) 0 j)
      (fun a => box a * Gm.place Q k) (Gm.off L d) := by
  apply match_lift
  have hj : (((j.1.val:ℤ).natAbs):ℝ) ≤ exp (d+L/16) := by
    rw [Int.natAbs_natCast]
    exact (Nat.cast_le.mpr j.1.isLt.le).trans hm
  simp only [row,zero_add]
  exact match_expansion_offset Gm.basis Gm.factor_pos hL hd Q k (Q.dir k) _ hj

include hL hd hm u in
theorem move (k : ℕ) :
    C.ride (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k)
      (fun a => box a.1 * Gm.place Q (k+1)) h (Gm.off L d + r + Gm.off L d) := by
  have A : C.ride
      (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k * row m (Q.dir k) 0 a.2)
      (fun a => box a.1 * Gm.place Q k) 0 (Gm.off L d) :=
    batch_right C fun j => C.of_match (Gm.offset_match Q hL hd hm k j)
  have B : C.ride
      (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k * row m (Q.dir k) 0 a.2)
      (fun a => box a.1 * Gm.place Q k * row m (Q.dir k) (Q.t k) a.2) h r :=
    C.batch fun a => C.leftTranslate mul_assoc (u _ _ (Q.step_bound k)) (box a * Gm.place Q k)
  have E : C.ride
      (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k * row m (Q.dir k) (Q.t k) a.2)
      (fun a => box a.1 * Gm.place Q (k+1)) 0 (Gm.off L d) := by
    apply batch_right
    intro j
    apply C.of_match
    have hm₁ := Gm.offset_match Q hL hd hm k j
    simpa only [place_step,mul_assoc,row_slide] using hm₁.map (· * stroke (Q.dir k) (Q.t k))
  simpa only [zero_add,add_zero] using C.trans (C.trans (C.symm A) B) E

include hL hd hm u in
theorem walk (k : ℕ) :
    C.ride (fun a : Level σ s L × m.Slots => box a.1)
      (fun a => box a.1 * Gm.place Q k) (k • h)
      ((k:ℝ)*(Gm.off L d + r + Gm.off L d)) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,zero_smul,place_zero,mul_one] using
      C.refl (fun a : Level σ s L × m.Slots => box a.1)
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact C.trans ih (Gm.move Q hL hd hm u k)

include hL hd hm u in
theorem walk_to (y : Level σ s (growth s L)) :
    C.ride (fun a : Level σ s L × m.Slots => box a.1)
      (fun a => box a.1 * box y) (Gm.stepH h)
      ((Gm.n:ℝ)*(Gm.off L d + r + Gm.off L d)) := by
  obtain ⟨Q⟩ := Gm.path _ (radius_pos _) y.val y.mem y.bounded
  have e := Gm.walk (y:=box y) Q hL hd hm u Gm.n
  rw [place_top (y:=box y) Q] at e
  exact e

include hL in
theorem tail (Gm : Geometry σ s) (a : Level σ s L) :
    Match (fun y : Level σ s (growth s L) => box a * box y) box (Gm.lossTail L) := by
  apply match_lift
  change Match (fun y : Level σ s (growth s L) => a.val*y.val) Box.val _
  exact match_left_level (g:=a.val) (L:=L) (Y:=growth s L) Gm.basis hL
    (le_growth s hL) a.mem a.bounded

include hL hd hm u in
theorem expand :
    C.Shuttle (box : Level σ s L → Γ σ s) (box : Level σ s (growth s L) → Γ σ s)
      (Gm.stepH h) (Gm.stepErr L d r) (Fintype.card (LengthSpace m L)) := by
  have U : C.ride (fun a : LengthSpace m L => box a.2.1)
      (fun a => box a.2.1 * box a.1) (Gm.stepH h)
      ((Gm.n:ℝ)*(Gm.off L d + r + Gm.off L d)) :=
    C.batch fun y => Gm.walk_to hL hd hm u y
  have V : C.ride (fun a : LengthSpace m L => box a.2.1 * box a.1) (fun a => box a.1)
      0 (Gm.lossTail L) := by
    apply batch_right
    intro j
    exact C.of_match (Gm.tail hL j.1)
  have hf : EvenFibers (fun a : LengthSpace m L => a.2.1) :=
    EvenFibers.fst.comp EvenFibers.snd
  refine Routing.Shuttle.of_ride (f:=fun a : LengthSpace m L => a.2.1)
    (g:=(Prod.fst : LengthSpace m L → _)) hf EvenFibers.fst ?_
  have t := C.trans U V
  rw [add_zero] at t
  exact t

variable {R I : Type} [CommRing R] [IsDomain R] [CharZero R] {T : ℝ}
variable (hT : 0 ≤ T) (hnode : (m.m:ℝ) ≤ exp T)
  (hstep : ((Gm.A*radius (growth s L):ℕ):ℝ) ≤ exp T)

include hL hd hm hT hnode hstep in
theorem simple_step :
    (simple R P).Shuttle (box : Level σ s L → Γ σ s) (box : Level σ s (growth s L) → Γ σ s)
      (Gm.stepH (m.fee T,0)) (Gm.stepErr L d m.err) (Fintype.card (LengthSpace m L)) :=
  Gm.expand hL hd hm fun l t ht => simple_ride m l t T hT hnode ((Nat.cast_le.mpr ht).trans hstep)

include hL hd hm hT hnode hstep in
theorem folded_step {w : Window P} {ℓ : I → ℕ} {k : ℕ} {ε : ℝ}
    (hr : w.Room ℓ k) (hk : ∀ i, Window.modulus s (ℓ i) + m.m ≤ k) (hb : w.b ≤ m.ν)
    (he : (w.b:ℝ) ≤ ε*m.ν) :
    (w.route R ℓ).Shuttle (box : Level σ s L → Γ σ s) (box : Level σ s (growth s L) → Γ σ s)
      (Gm.stepH (w.lineFee m T)) (Gm.stepErr L d (w.lineErr m ε)) (Fintype.card (LengthSpace m L)) :=
  Gm.expand hL hd hm fun l t ht =>
    hr.line_ride m hk hb he hT hnode l t ((Nat.cast_le.mpr ht).trans hstep)

end Geometry
end Singmaster.Growing.Transport
