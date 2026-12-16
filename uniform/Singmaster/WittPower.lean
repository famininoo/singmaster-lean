import Singmaster.WittBox
import OAI.NumberTheory.ABC.Witt.JetBasic
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false
noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [CommRing K] {p s : ℕ}

/-- The first (2J+1) terms of the binomial expansion of (h^T)
around (f). -/
def wPhi₁ (T J : ℕ) (f h : WP σ s K) : WP σ s K :=
  ∑ u ∈ Finset.range (2*J+1), C (T.choose u : K) * f^(T-u) * (h-f)^u

/-- Retaining these terms suffices for agreement through the weight (JP). -/
theorem jet_wPhi₁ [Fact p.Prime] {f h : WP σ s K} {ζ : σ → W p s K}
    {P : ℝ} (hP : 0 ≤ P) {T J : ℕ} (hJT : 2*J ≤ T) (hj : Jet ζ (P/2) f h) :
    Jet ζ ((J:ℝ)*P) (wPhi₁ T J f h) (h^T) := by
  classical
  let term (u : ℕ) := C (T.choose u : K) * f^(T-u) * (h-f)^u
  have hsub : Finset.range (2*J+1) ⊆ Finset.range (T+1) :=
    Finset.range_subset_range.mpr (Nat.succ_le_succ hJT)
  have hfull : h^T = ∑ u ∈ Finset.range (T+1), term u := by
    have he := add_pow (h-f) f T
    rw [sub_add_cancel] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [term, map_natCast]
    ring
  apply Jet.symm
  rw [Jet, hfull]
  change High (wt p) ((J:ℝ)*P) (shift ζ
    ((∑ u ∈ Finset.range (T+1), term u) - ∑ u ∈ Finset.range (2*J+1), term u))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, map_sum]
  apply High.sum
  intro u hu
  have hu' : 2*J+1 ≤ u := Nat.le_of_not_gt (fun h =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_range.mpr h))
  have hu0 : 0 < u := by omega
  have hju : 2*(J:ℝ) ≤ u := by exact_mod_cast (show 2*J ≤ u by omega)
  have hs : High (wt p) ((u:ℝ)*(P/2)) ((shift ζ (h-f))^u) := hj.symm.high.pow hu0
  have hs' := hs.mono (show (J:ℝ)*P ≤ u*(P/2) by
    linarith [mul_le_mul_of_nonneg_right hju (show 0 ≤ P/2 by positivity)])
  simp only [term,map_mul,map_pow]
  exact hs'.mul_left (wt_nonneg p)

variable [DecidableEq σ] {M : σ → ℕ}

theorem wBox_wPhi₁ {f h : WP σ s K} {d : ℝ} (_hd : 0 ≤ d)
    (hf : WBox p M d f) (hh : WBox p M d h) {T J : ℕ} (hJT : 2*J ≤ T) :
    WBox p M ((T:ℝ)*d) (wPhi₁ T J f h) := by
  unfold wPhi₁
  apply WBox.sum
  intro u hu
  have huT : u ≤ T := (Nat.le_of_lt_succ (Finset.mem_range.mp hu)).trans hJT
  have hdiff : WBox p M d (h-f) := by
    simpa only [sub_eq_add_neg] using hh.add hf.neg
  rw [mul_assoc]
  refine (((hf.pow (T-u)).mul (hdiff.pow u)).C_mul _).mono ?_
  rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel huT]

omit [DecidableEq σ] in
theorem deg_scaledWt_wPhi₁ {f h : WP σ s K} (w : σ → ℝ) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf' : Deg (scaledWt p w) e f)
    (hf : Deg (scaledWt p w) d f) (hh : Deg (scaledWt p w) d h)
    {T J : ℕ} :
    Deg (scaledWt p w) ((T:ℝ)*e+2*(J:ℝ)*d) (wPhi₁ T J f h) := by
  unfold wPhi₁
  apply Deg.sum
  intro u hu
  have huJ : (u:ℝ) ≤ 2*(J:ℝ) := by
    have hu' : u ≤ 2*J := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hcast : (u:ℝ) ≤ ((2*J:ℕ):ℝ) := Nat.cast_le.mpr hu'
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  rw [mul_assoc (C (T.choose u : K)) (f^(T-u)) ((h-f)^u)]
  have hdiff : Deg (scaledWt p w) d (h-f) := hh.sub hf
  have hpow := ((hf'.pow (T-u)).mul (hdiff.pow u)).C_mul (T.choose u : K)
  apply hpow.mono
  have hut : ((T-u:ℕ):ℝ) ≤ (T:ℝ) := Nat.cast_le.mpr (Nat.sub_le T u)
  exact add_le_add (mul_le_mul_of_nonneg_right hut he) (mul_le_mul_of_nonneg_right huJ hd)

end Singmaster
