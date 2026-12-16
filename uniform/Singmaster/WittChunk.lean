import Singmaster.WittExpansion
import Singmaster.WittGlobal
import Singmaster.WittRemainder
import Mathlib.Algebra.CharP.Lemmas

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

theorem wAxisChunk_aeval (i : Fin 2) (m P : ℕ) :
    wAxisChunk K s i m P =
      Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) ((gridPoly K m)^P) := by
  simp only [wAxisChunk,gridPoly,map_prod,map_pow,map_sub,Polynomial.aeval_X,
    Polynomial.aeval_C,algebraMap_eq]

theorem wAxisChunk_box (n : Fin 2 → ℕ) (i : Fin 2) (P : ℕ) :
    WBox p n (P:ℝ) (wAxisChunk K s i (n i) P) := by
  rw [wAxisChunk_aeval]
  exact WBox.polynomial_aeval_base i _ (gridPoly_pow_natDegree K (n i) P).le

theorem wAxisChunk_deg_scaledWt (n : Fin 2 → ℕ) (i : Fin 2) (P : ℕ)
    (v : Fin 2 → ℝ) (hv : 0 ≤ v i) {c : ℝ} (hc : v i*n i ≤ c) :
    Deg (scaledWt p v) (c*P) (wAxisChunk K s i (n i) P) := by
  rw [wAxisChunk_aeval]
  exact deg_scaledWt_polynomial_aeval_base v i hv hc _ (gridPoly_pow_natDegree K (n i) P).le

variable [Fact p.Prime] [CharP K p]

/-- Evaluating an axis chunk at the embedded variables, and commuting the
prime-power exponent with its factors, gives the power-form base residual. -/
theorem wAxisChunk_waeval_prime_power {σ : Type*}
    (x : Fin 2 → σ) (i : Fin 2) (m : ℕ) :
    waeval (p := p) (fun j => wx (x j)) (wAxisChunk K s i m (p^(s-1))) =
      ∏ j : Fin m, (X (x i,(0:Fin s))^(p^(s-1)) - C (j.val:K)) := by
  have hcast (r : ℕ) : (C (r:K) : WP σ s K)^(p^(s-1)) = C (r:K) := by
    rw [← map_pow, ← iterateFrobenius_def, map_natCast]
  simp only [wAxisChunk,map_pow,map_prod,map_sub,waeval_X,slot_wx,waeval_C,algebraMap_eq,
    ← Finset.prod_pow,sub_pow_char_pow,hcast]

/-- The embedded axis chunk has a common base factor to the prescribed jet depth. -/
theorem wAxisChunk_jetFactor {σ : Type} [DecidableEq σ]
    (x y : Fin 2 → σ) (g : σ) (n : Fin 2 → ℕ) (M : σ → ℕ) (i : Fin 2)
    (hy : 1 ≤ M (y i)) :
    JetFactor (wCenters p s K x g y n) M g (p^(s-1)) ((p:ℝ)^(s-1)/2)
      (((p^(s-1):ℕ):ℝ))
      (waeval (p := p) (fun j => wx (x j)) (wAxisChunk K s i (n i) (p^(s-1)))) := by
  refine ⟨X (y i,(0:Fin s))^(p^(s-1)),?_,?_⟩
  · have hb : WBox p M 1 (X (y i,(0:Fin s)) : WP σ s K) := by
      rw [← base_wx (p := p) (y i)]
      exact (WBound.wx _ hy).base (by norm_num)
    simpa only [mul_one] using hb.pow (p^(s-1))
  · intro z hz
    rw [wAxisChunk_waeval_prime_power, ← Nat.cast_pow]
    exact wFalling_base_pow_jet (x i) g (y i) (n i) z (hz i)

end Singmaster
