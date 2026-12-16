import Singmaster.Roots.Height
import Singmaster.Roots.FlatGrowth

/-! Integer channels from a sign row (in fact any integer row) of the
translation matrix.  The pair of axis polynomials and digit offset are
fixed before any place, label, or branch is chosen. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField
open Probes (Vars Labels)

structure Channel where
  d0 : ℤ
  R : Fin 2 → MvPolynomial (Fin 2) ℤ

def Channel.ModEq (C D : Channel) (M : ℕ) : Prop :=
  red M C.d0 = red M D.d0 ∧
    ∀ i, MvPolynomial.map (red M) (C.R i) = MvPolynomial.map (red M) (D.R i)

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)

def c : ℤ := ((D.U 0-1).factorial : ℤ) * (D.U 1-1).factorial

theorem c_pos : 0 < D.c := by
  unfold c
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem c_dvd (i : Fin 2) : ((D.U i-1).factorial:ℤ) ∣ D.c := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

def offset (A : Vars k → ℤ) (t : ℕ) (d : Fin (Probes.data k) → ℕ) : ℤ :=
  D.c * (A Probes.theta * t + ∑ b, A (Probes.digit b) * d b)

def amount {R : Type*} [CommRing R] (A : Vars k → ℤ) (p : Vars k → R) (i : Fin 2) : R :=
  (D.c:R) * ((A (Probes.x i):R) * p (Probes.x i) + (A (Probes.y i):R) * p (Probes.y i))

theorem total {R : Type*} [CommRing R] (A : Vars k → ℤ)
    (X Y : Fin 2 → R) (t : ℕ) (d : Fin (Probes.data k) → ℕ) :
    (D.offset A t d : R) +
      ∑ i, D.amount A (Probes.point X Y t (fun b => (d b:R))) i =
      (D.c:R) * ∑ z, (A z:R) * Probes.point X Y t (fun b => (d b:R)) z := by
  rw [Fintype.sum_sum_type (α₁:=Probes.Pair),Fintype.sum_sum_type,Fintype.sum_option]
  simp only [amount,offset,Int.cast_mul,Int.cast_add,Int.cast_sum,Int.cast_natCast,
    ← Finset.mul_sum,Finset.sum_add_distrib, Probes.x,Probes.y,Probes.theta,Probes.digit,
    Probes.point]
  ring

def trueH (A : Vars k → ℤ) (i : Fin 2) : ℤ[X] :=
  interpolate (D.a i) (D.U i) D.c
    (val (D.a i) (A (Probes.x i)) (A (Probes.y i))
      (fun t => (trueY (D.a i) (D.l i) (D.U i) t:ℤ)))

def auxH (j : ι) (A : Vars k → ℤ) (i : Fin 2) : ℤ[X] :=
  raw D.c (A (Probes.x i)) (A (Probes.y i)) (D.P j i)

def baseChart (A : Vars k → ℤ) (i : Fin 2) : Chart :=
  (D.S i).base (D.trueH A i)
def auxChart (j : ι) (A : Vars k → ℤ) (i : Fin 2) : Chart :=
  (D.S i).aux (D.coprime j) (D.trueH A i) (D.auxH j A i)

def baseChannel (A : Vars k → ℤ) (s : ℕ) : Channel :=
  ⟨D.offset A D.θ D.d,fun i => (D.baseChart A i).flat s⟩
def auxChannel (j : ι) (A : Vars k → ℤ) (s : ℕ) : Channel :=
  ⟨D.offset A (D.radix j) (D.digit j),fun i => (D.auxChart j A i).flat s⟩

def trueDen (u : Labels D.U) (i : Fin 2) : ℤ :=
  ((D.S i).base 0).D₁.eval (node (D.a i) (u i).val)

variable (j : ι) (A : Vars k → ℤ) (i : Fin 2) (s : ℕ)

theorem H_congr {t : ℕ} (ht : t < D.U i) :
    ((D.auxH j A i).map (red (D.M j))).eval (red (D.M j) (node (D.a i) t)) =
    ((D.trueH A i).map (red (D.M j))).eval (red (D.M j) (node (D.a i) t)) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  have hN : red (D.M j) (D.N:ℤ) = (D.G j : ZMod (D.M j)) := by
    rw [map_natCast]; exact D.G_congr j
  exact (D.S i).raw_match (D.coprime j) (D.hU i) (D.hm i) hN (D.c_dvd i)
    _ _ _ (fun n hn => D.true_eq i ⟨n,hn⟩) ht

theorem channel_congr : (D.auxChannel j A s).ModEq (D.baseChannel A s) (D.M j) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  constructor
  · have hd (b : Fin (Probes.data k)) :
        (D.digit j b : ZMod (D.M j)) = D.d b :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (D.digit_congr j b)
    simp only [baseChannel,auxChannel,offset,radix,map_mul,map_add,_root_.map_sum,
      map_natCast,ZMod.natCast_mod,hd]
  · intro i
    exact (D.S i).flat_congr (D.coprime j) (D.good j i) (fun _ => D.H_congr j A i) s

variable {K : Type*} [Field K] [NumberField K]
local notation "φ" => Int.castRingHom (𝓞 K)

def den (w : D.Label K) (i : Fin 2) : 𝓞 K :=
  (((D.S i).aux (D.coprime w.1) 0 0).D₁.map φ).eval (D.xi w i)

theorem trueDen_ne (u : Labels D.U) (i : Fin 2) : D.trueDen u i ≠ 0 := by
  simp only [trueDen,Star.base,Chart.D₁,Chart.A,derivative_mul,eval_add,eval_mul,
    (D.S i).eval_F (u i).isLt,mul_zero,zero_add]
  exact mul_ne_zero ((D.S i).good _ (u i).isLt) ((D.S i).simple (u i).isLt)

theorem den_ne (w : D.Label K) (i : Fin 2) : D.den w i ≠ 0 := D.denom_ne w i 0 0

theorem base_total {R : Type*} [CommRing R] (u : Labels D.U) :
    ((D.baseChannel A s).d0 : R) +
      ∑ i, D.amount A (Probes.truePoint R D.a D.l D.U D.θ D.d u) i =
      (D.c:R) * ∑ z, (A z:R) * Probes.truePoint R D.a D.l D.U D.θ D.d u z :=
  D.total A _ _ D.θ D.d

theorem aux_total (w : D.Label K) :
    ((D.auxChannel w.1 A s).d0 : 𝓞 K) + ∑ i, D.amount A (D.point w) i =
      (D.c:𝓞 K) * ∑ z, (A z:𝓞 K) * D.point w z :=
  D.total A _ _ (D.radix w.1) (D.digit w.1)

variable {W : Type*} [CommRing W] {s : ℕ}

omit [NumberField K] in
theorem base_flat (hs : 0 < s) (u : Labels D.U) (f : 𝓞 K →+* W) (w : W)
    (hw : f (D.trueDen u i) * w = 1) :
    Graph.trunc s (MvPolynomial.translate
      ![f (Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u (Probes.x i)),w]
      (MvPolynomial.map (f.comp φ) ((D.baseChannel A s).R i))) =
      MvPolynomial.C (f (D.amount A (Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u) i)) := by
  have h := (D.S i).flat_base hs (u i).isLt (f.comp φ) (D.trueH A i) (w:=w) hw
  rw [trueH,eval_interpolate _ (u i).isLt (D.c_dvd i)] at h
  simp only [val,RingHom.comp_apply,Int.coe_castRingHom,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    node] at h
  simpa only [baseChannel,baseChart,trueH,Probes.truePoint,amount,Probes.point_x,Probes.point_y] using h

theorem aux_flat (hs : 0 < s) (w : D.Label K) (f : 𝓞 K →+* W) (t : W)
    (ht : f (D.den w i) * t = 1) :
    Graph.trunc s (MvPolynomial.translate
      ![f (D.point w (Probes.x i)),t]
      (MvPolynomial.map (f.comp φ) ((D.auxChannel w.1 A s).R i))) =
      MvPolynomial.C (f (D.amount A (D.point w) i)) := by
  have hzero := congrArg f (D.eval_zero w i)
  rw [← eval_map_apply,Polynomial.map_map,map_zero] at hzero
  have hden : (((D.auxChart w.1 A i).D₁.map (f.comp φ)).eval (f (D.xi w i))) * t = 1 := by
    rw [auxChart,Star.aux_d_independent,←Polynomial.map_map,eval_map_apply]
    exact ht
  have h := (D.S i).flat_aux (D.coprime w.1) hs (f.comp φ) (D.trueH A i)
    (D.auxH w.1 A i) hzero hden
  have hy : ((D.auxH w.1 A i).map (f.comp φ)).eval (f (D.xi w i)) =
      f (D.amount A (D.point w) i) := by
    rw [←Polynomial.map_map,eval_map_apply]
    simp only [auxH,raw,Polynomial.map_mul,Polynomial.map_add,map_X,map_C,eval_mul,eval_add,
      eval_C,eval_X,Int.coe_castRingHom,amount,point,Probes.point_x,Probes.point_y,yi]
  rw [hy] at h
  exact h

end Plan

end Singmaster.Roots
