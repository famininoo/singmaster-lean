import Singmaster.Grid
import Singmaster.WittChunk
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

def wLift (K : Type*) [Field K] (s : ℕ) [NeZero s] (P : ℕ) :
    MvPolynomial (Fin 2) K →ₐ[K] WP (Fin 2) s K :=
  aeval (fun j => X (j,(0:Fin s))^P)

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

private theorem weight_finTwo (w : Fin 2 → ℝ) (a : Fin 2 →₀ ℕ) :
    weight w a = (a 0:ℝ)*w 0 + (a 1:ℝ)*w 1 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  simp only [nsmul_eq_mul]

theorem deg_wLift (P : ℕ) (w : Fin 2 × Fin s → ℝ) (d : ℝ)
    {f : MvPolynomial (Fin 2) K}
    (hf : Deg (fun i => (P:ℝ)*w (i,0)) d f) :
    Deg w d (wLift K s P f) :=
  hf.aeval (fun _i => (Deg.X le_rfl).pow P)

/-- An ordinary rectangular box lifts to the Witt box at cost (AP). -/
theorem wLift_box {m n A P : ℕ} {f : MvPolynomial (Fin 2) K}
    (hf : f ∈ box K (A*m) (A*n)) :
    WBox p ![m,n] ((A:ℝ)*P) (wLift K s P f) := by
  obtain ⟨hf0,hf1⟩ := mem_box_iff.mp hf
  constructor
  · apply deg_wLift
    intro a ha
    change weight (fun i : Fin 2 => (P:ℝ)*energy p (i,(0:Fin s))) a ≤ (A:ℝ)*P
    rw [weight_finTwo]
    simp only [energy, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    positivity
  · intro j
    apply deg_wLift
    intro a ha
    change weight (fun i : Fin 2 => (P:ℝ)*wAxis p j (i,(0:Fin s))) a ≤
      ((A:ℝ)*P)*(![m,n] j : ℕ)
    have h0 : (a 0:ℝ) ≤ (A:ℝ)*m := by exact_mod_cast degreeOf_le_iff.mp hf0 a ha
    have h1 : (a 1:ℝ) ≤ (A:ℝ)*n := by exact_mod_cast degreeOf_le_iff.mp hf1 a ha
    rw [weight_finTwo]
    fin_cases j
    · simp [wAxis,scaledWt,wt]
      nlinarith only [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) P)]
    · simp [wAxis,scaledWt,wt]
      nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) P)]

/-- The integral margin bounds the lifted weight for every pair of
nonnegative coefficient rates with the given side-length cost. -/
theorem wLift_weightedMargin {m n M P : ℕ} {V : MvPolynomial (Fin 2) ℤ}
    (hV : WeightedMargin m n M V) (hm : 0 < m) (hn : 0 < n)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
    {c : ℝ} (hc0 : v 0*m ≤ c) (hc1 : v 1*n ≤ c) :
    Deg (scaledWt p v) (c*(M-3/4:ℝ)*P) (wLift K s P (MvPolynomial.map (Int.castRingHom K) V)) := by
  apply deg_wLift
  intro a ha
  have haV : a ∈ V.support := support_map_subset _ _ ha
  have hVm : (4:ℝ)*((a 0:ℝ)*n+(a 1:ℝ)*m)+3*((m:ℝ)*n) ≤ 4*M*((m:ℝ)*n) := by
    exact_mod_cast hV a haV
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ c := (mul_nonneg (hv 0) hmp.le).trans hc0
  have hmargin : (a 0:ℝ)*n+(a 1:ℝ)*m ≤ (M-3/4:ℝ)*((m:ℝ)*n) := by nlinarith only [hVm]
  have hb : (a 0:ℝ)*v 0 + (a 1:ℝ)*v 1 ≤ c*(M-3/4:ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hmp hnp)
    calc
      _ = ((a 0:ℝ)*n)*(v 0*m) + ((a 1:ℝ)*m)*(v 1*n) := by ring
      _ ≤ ((a 0:ℝ)*n)*c + ((a 1:ℝ)*m)*c :=
        add_le_add (mul_le_mul_of_nonneg_left hc0 (by positivity))
          (mul_le_mul_of_nonneg_left hc1 (by positivity))
      _ = c*((a 0:ℝ)*n+(a 1:ℝ)*m) := by ring
      _ ≤ c*((M-3/4:ℝ)*((m:ℝ)*n)) := mul_le_mul_of_nonneg_left hmargin hc
      _ = _ := by ring
  change weight (fun i : Fin 2 => (P:ℝ) * scaledWt p v (i,(0:Fin s))) a ≤ c*(M-3/4:ℝ)*P
  rw [weight_finTwo]
  have he (i : Fin 2) : scaledWt p v (i,(0:Fin s)) = v i := by simp [scaledWt,wt]
  simp only [he]
  nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) P)]

theorem wLift_gridFactor [Fact p.Prime] [CharP K p] (i : Fin 2) (m : ℕ) :
    wLift K s (p^(s-1)) (gridFactor K i m) = wAxisChunk K s i m (p^(s-1)) := by
  have hcast (a : ℕ) : (C (a:K) : WP (Fin 2) s K)^(p^(s-1)) = C (a:K) := by
    rw [← map_pow, ← iterateFrobenius_def, map_natCast]
  rw [gridFactor,wAxisChunk,← Finset.prod_pow,map_prod,
    Fin.prod_univ_eq_prod_range (fun j : ℕ => (X (i,(0:Fin s)) - C (j:K))^(p^(s-1)))]
  apply Finset.prod_congr rfl
  intro j _
  simp only [wLift,map_sub,aeval_X,aeval_C,algebraMap_eq,sub_pow_char_pow,hcast]

end Singmaster
