import Singmaster.WittPatch
import OAI.NumberTheory.ABC.Witt.Expand
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type*} {K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]

/-- If the Witt-axis equation holds at a center, its translated residual
has at least unit normalized order in the increment variables. -/
theorem wLow_wFalling_residual_shift (x g y : σ) (n : ℕ)
    (z : σ → W p s K)
    (hz : (∏ j : Fin n, (z x - (j.val : W p s K))) = z g * z y) :
    WLow (wt p) 1 (W.map (shift z) (wFalling p x n - wx g * wx y)) := by
  let Q : MvPolynomial σ (W p s K) :=
    (∏ j : Fin n, (X x - C (j.val : W p s K))) - X g * X y
  have hQ : eval z Q = 0 := by
    simp only [Q, map_sub, map_prod, map_mul, eval_X, eval_C, hz, sub_self]
  have h := WLow.expandW_shift hQ
  simpa only [Q, map_sub, map_prod, map_mul, expandW_X, expandW_C, wFalling] using h

variable [CharP K p] [NeZero s]

/-- The residual of the base-slot equation after raising to (p^{s-1})
has weight at least (p^{s-1}) at the center. -/
theorem wFalling_base_pow_residual_low (x g y : σ) (n : ℕ)
    (z : σ → W p s K)
    (hz : (∏ j : Fin n, (z x - (j.val : W p s K))) = z g * z y) :
    Low (wt p) ((p^(s-1):ℕ):ℝ)
      (shift z ((∏ j : Fin n, (X (x,(0:Fin s))^(p^(s-1)) - C (j.val:K))) -
        X (g,(0:Fin s))^(p^(s-1)) * X (y,(0:Fin s))^(p^(s-1)))) := by
  let P := p^(s-1)
  have h0 := (wLow_wFalling_residual_shift x g y n z hz).slot_zero
  have h1 : Low (wt p) 1 (shift z
      ((∏ j : Fin n, (X (x,(0:Fin s)) - C (j.val:K))) - X (g,(0:Fin s)) * X (y,(0:Fin s)))) := by
    simpa only [← W.base_apply, W.base_map, map_sub, map_mul, base_wFalling, base_wx] using h0
  have h := h1.pow P
  rw [← map_pow, show P = p^(s-1) from rfl, sub_pow_char_pow, mul_pow, ← Finset.prod_pow] at h
  have hcast (r : ℕ) : (C (r:K) : WP σ s K)^(p^(s-1)) = C (r:K) := by
    rw [← map_pow, ← iterateFrobenius_def, map_natCast]
  simp only [sub_pow_char_pow, hcast,mul_one] at h
  exact h

theorem wFalling_base_pow_jet (x g y : σ) (n : ℕ)
    (z : σ → W p s K)
    (hz : (∏ j : Fin n, (z x - (j.val : W p s K))) = z g * z y) :
    Jet z (((p^(s-1):ℕ):ℝ)/2)
      (∏ j : Fin n, (X (x,(0:Fin s))^(p^(s-1)) - C (j.val:K)))
      (X (g,(0:Fin s))^(p^(s-1)) * X (y,(0:Fin s))^(p^(s-1))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : (0:ℝ) < ((p^(s-1):ℕ):ℝ) := by exact_mod_cast (pow_pos hp (s-1))
  exact (wFalling_base_pow_residual_low x g y n z hz).high (by linarith)

end Singmaster
