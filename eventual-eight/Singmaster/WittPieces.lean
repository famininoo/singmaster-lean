import Singmaster.WittPairShear
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.WeightsSupport
import Mathlib.Tactic.FinCases

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

variable {K : Type*} [CommRing K] {σ : Type*} {s : ℕ}

def wPiece (p n : ℕ) : WP σ s K →ₗ[K] WP σ s K :=
  keep (fun a => weight (wt p) a = (n:ℝ))

theorem homog_wPiece (p n : ℕ) (f : WP σ s K) :
    Homog (wt p) (n:ℝ) (wPiece p n f) := onSupp_keep _ _

theorem sum_wPiece_of_deg (p N : ℕ) (f : WP σ s K) (hf : Deg (wt p) (N:ℝ) f) :
    f = ∑ n ∈ Finset.range (N+1), wPiece p n f := by
  classical
  apply MvPolynomial.ext
  intro m
  let n : ℕ := weight (fun i : σ × Fin s => p^i.2.val) m
  have hn : weight (wt p) m = (n:ℝ) := by
    rw [show wt p = (fun i : σ × Fin s => ((p^i.2.val : ℕ):ℝ)) from by
      funext i; exact (Nat.cast_pow p i.2.val).symm]
    exact weight_natCast _ _
  rw [coeff_sum]
  by_cases hc : f.coeff m = 0
  · simp [wPiece,coeff_keep,hc]
  · have hms : m ∈ f.support := mem_support_iff.mpr hc
    have hN : n ≤ N := by
      have h := hf m hms
      change weight (wt p) m ≤ (N:ℝ) at h
      rw [hn] at h
      exact_mod_cast h
    rw [Finset.sum_eq_single n]
    · simp [wPiece,coeff_keep,hn]
    · intro k _ hk
      have hk' : (n:ℝ) ≠ (k:ℝ) := by exact_mod_cast hk.symm
      simp [wPiece,coeff_keep,hn,hk']
    · exact fun hn' => False.elim (hn' (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))

private theorem keep_eq_of_homog {d : ℝ} {w : σ × Fin s → ℝ} {f : WP σ s K}
    (hf : Homog w d f) (e : ℝ) :
    keep (fun m => weight w m = e) f = if d = e then f else 0 := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_keep]
  by_cases hc : f.coeff m = 0
  · simp only [hc, ite_self]
    split <;> simp [hc]
  · have hm : weight w m = d := hf m (mem_support_iff.mpr hc)
    by_cases hde : d = e <;> simp [hm,hde]

variable {p : ℕ} [Fact p.Prime]

theorem homog_xWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Homog (wt p) d f) :
    Homog (Count.xWt p) d (wChart p f) := by
  rw [← wAxis_zero_eq_xWt p s]
  apply hf.waeval_wt
  intro i
  have h0 : WHomog (wAxis p (0 : Fin 2)) 1 (wx (p := p) (s := s) (R := K) 0) := by
    exact WHomog.wx_scaled
  have h1 : WHomog (wAxis p (0 : Fin 2)) 0 (wx (p := p) (s := s) (R := K) 1) := by
    exact WHomog.wx_scaled
  fin_cases i
  · simpa using h0
  · simpa using h0.mul h1

theorem wChart_wPiece (n : ℕ) (f : WP (Fin 2) s K) :
    wChart p (wPiece p n f) =
      keep (fun a => weight (Count.xWt p) a = (n:ℝ)) (wChart p f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    have hs : Homog (wt p) (weight (wt p) m) (monomial m r) := Homog.monomial rfl
    have hh := homog_xWt_wChart (p := p) hs
    rw [wPiece, keep_eq_of_homog hs, keep_eq_of_homog hh]
    split <;> simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hg, hf, map_add]

theorem low_xBase_wChart_of_wPairLow [NeZero s] {b : ℝ} {f : WP (Fin 2) s K}
    (h : WPairLow p b f) : Low Count.xBase b (wChart p f) := by
  have hw (i : Fin 2 × Fin s) : 0 ≤ Count.xBase i := by unfold Count.xBase; split <;> norm_num
  have hG : Low Count.xBase 1 (W.base (wx (p := p) (s := s) (R := K) (0 : Fin 2))) := by
    rw [base_wx]
    exact Low.X (by simp [Count.xBase])
  simpa only [mul_one, wChart] using h Count.xBase hw (wx 0) 1 (wx 1) hG

theorem wPairLow_wPiece [NeZero s] [CharP K p] {b : ℝ} {f : WP (Fin 2) s K}
    (hf : WPairLow p b f) (n : ℕ) : WPairLow p b (wPiece p n f) := by
  apply wPairLow_of_low_xBase_wChart
  rw [wChart_wPiece]
  exact (low_xBase_wChart_of_wPairLow hf).keep _

end Singmaster
