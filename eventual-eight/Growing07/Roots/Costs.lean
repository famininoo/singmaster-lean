import Growing07.Roots.AuxSize

/-! Concrete, automatically available inputs to the two channel size
theorems.  They separate the small auxiliary sides from the large true
coordinates and expose the precise logarithms used asymptotically. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {s U : ℕ} {B R : ℝ}

theorem Newton.Scale.enlarge (h : Newton.Scale s U B) (hr : B ≤ R) : Newton.Scale s U R :=
  ⟨h.two.trans hr, h.len.trans hr, h.cut.trans hr⟩

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2) (s : ℕ)

def commonCap : ℝ := (2 + 8*(D.U i:ℝ) + s) * (D.c:ℝ)
def trueCap : ℝ := D.commonCap i s * (1+(D.l i:ℝ))^(D.l i) *
  nodeSize (D.a i) (D.U i)^(3*D.U i)
def auxCap : ℝ := D.commonCap i s * D.auxRadius j i ^ (D.l i + D.U i)

theorem c_one : 1 ≤ (D.c:ℝ) := by
  exact_mod_cast (show (1:ℤ) ≤ D.c by have := D.c_pos;omega)

theorem c_bound : (D.c:ℝ) ≤ ((1:ℝ)+D.U 0)^(D.U 0) * ((1:ℝ)+D.U 1)^(D.U 1) := by
  have h (n : ℕ) : (((n-1).factorial:ℕ):ℝ) ≤ ((1:ℝ)+n)^n := by
    have h1 := Nat.factorial_le_pow (n-1)
    have h2 := Nat.pow_le_pow_left (by omega : n-1 ≤ 1+n) (n-1)
    have h3 := Nat.pow_le_pow_right (by omega : 0 < 1+n) (by omega : n-1 ≤ n)
    exact_mod_cast h1.trans (h2.trans h3)
  rw [c,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_le_mul (h _) (h _) (by positivity) (by positivity)

theorem commonScale : Newton.Scale s (D.U i) (D.commonCap i s) := by
  have h₀ : Newton.Scale s (D.U i) (2 + 8*(D.U i:ℝ) + s) := by
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (D.U i), Nat.cast_nonneg (α:=ℝ) s]
  exact h₀.enlarge (le_mul_of_one_le_right (by positivity) D.c_one)

theorem c_cap : |(D.c:ℝ)| ≤ D.commonCap i s := by
  rw [abs_of_nonneg (zero_le_one.trans D.c_one)]
  exact le_mul_of_one_le_left (zero_le_one.trans D.c_one)
    (by linarith [Nat.cast_nonneg (α:=ℝ) (D.U i),Nat.cast_nonneg (α:=ℝ) s])

theorem true_size : D.TrueSize i s (D.trueCap i s) := by
  let a := D.a i
  let U := D.U i
  let l := D.l i
  have hc := (D.commonScale i s).one
  have hn : 1 ≤ nodeSize a U := by linarith [nodeSize_big a U]
  have hl : 1 ≤ (1+(l:ℝ))^l := one_le_pow₀ (by simp)
  have hN := one_le_pow₀ (n:=3*U) hn
  have hh : D.commonCap i s ≤ D.trueCap i s :=
    (le_mul_of_one_le_right (zero_le_one.trans hc) hl).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hl)) hN)
  refine ⟨(D.commonScale i s).enlarge hh,
    le_mul_of_one_le_left (zero_le_one.trans hN) (one_le_mul_of_one_le_of_one_le hc hl),
    (D.c_cap i s).trans hh, ?_⟩
  intro u hu
  have hy : (trueY a l U u:ℝ) ≤ (l:ℝ)^l * ((a:ℝ)+U)^U :=
    by exact_mod_cast trueY_le hu.le
  apply hy.trans
  apply mul_le_mul _ _ (by positivity)
    (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hl))
  · exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
      (le_mul_of_one_le_left (zero_le_one.trans hl) hc)
  · apply (pow_le_pow_left₀ (by positivity)
      (show (a:ℝ)+U ≤ nodeSize a U by unfold nodeSize;linarith [Nat.cast_nonneg (α:=ℝ) U]) _).trans
    exact pow_le_pow_right₀ hn (by omega)

theorem aux_size : D.AuxSize j i s (D.auxCap j i s) := by
  have hc := (D.commonScale i s).one
  have hr : 1 ≤ D.auxRadius j i := by
    linarith [D.auxRadius_le j i,D.one_le_radius j i]
  have hp := one_le_pow₀ (n:=D.l i+D.U i) hr
  have hh : D.commonCap i s ≤ D.auxCap j i s :=
    le_mul_of_one_le_right (zero_le_one.trans hc) hp
  exact ⟨(D.commonScale i s).enlarge hh,le_mul_of_one_le_left
    (zero_le_one.trans hp) hc,(D.c_cap i s).trans hh⟩

theorem log_commonCap : Real.log (D.commonCap i s) =
    Real.log (2+8*(D.U i:ℝ)+s) + Real.log D.c := by
  exact Real.log_mul (by positivity) (zero_lt_one.trans_le D.c_one).ne'

theorem log_trueCap : Real.log (D.trueCap i s) =
    Real.log (D.commonCap i s) + D.l i * Real.log (1+(D.l i:ℝ)) +
       (3 * (D.U i:ℝ)) * Real.log (nodeSize (D.a i) (D.U i)) := by
  have hc := zero_lt_one.trans_le (D.commonScale i s).one
  have hn : 0 < nodeSize (D.a i) (D.U i) := by linarith [nodeSize_big (D.a i) (D.U i)]
  rw [trueCap,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_mul,Nat.cast_ofNat]

theorem log_auxCap : Real.log (D.auxCap j i s) =
    Real.log (D.commonCap i s) + ((D.l i+D.U i:ℕ):ℝ) *
      (Real.log (2+((D.l i + D.U i:ℕ):ℝ)+6*D.U i) +
      (Real.log 2 + (2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) +
      ((k:ℝ)+1)*D.r*Real.log (D.ℓ j)/D.U i))) := by
  have hc := zero_lt_one.trans_le (D.commonScale i s).one
  have hr := zero_lt_one.trans_le (D.one_le_radius j i)
  rw [auxCap,auxRadius,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),D.radius_log,logLoss]

end Plan

end Singmaster.Growing.Roots
