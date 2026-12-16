import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Zero.Tangent

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f : WP σ s R} {d : ℝ}

/-- Formal Witt addition does not increase energy. -/
theorem Deg.coadd_energy (hf : Deg (energy p) d f) :
    Deg (Sum.elim (energy p) (energy p)) d (coadd p f) := by
  apply hf.waeval_energy
  intro i
  apply WEnergy.add <;>
    intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Deg.X le_rfl

/-- An invariant derivative loses the energy of its extracted monomial. -/
theorem Deg.invDeriv_energy (hf : Deg (energy p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (energy p) (d - Finsupp.weight (energy p) m) (invDeriv p m f) :=
  hf.coadd_energy.coeffL m

end OAI.NumberTheory.ABC.Witt

namespace Singmaster
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {f : WP σ s K} {d : ℝ}

private theorem deg_iterate_D_energy (i : σ) (k : Fin s) (hf : Deg (energy p) d f) (n : ℕ) :
    Deg (energy p) (d - n * energy p (i,k)) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single] using ih.invDeriv_energy (Finsupp.single (i,k) 1)

/-- At a positive slot an energy bound forces the indicated tangent
derivative iterate to vanish. No characteristic hypothesis is needed. -/
theorem iterate_D_eq_zero_of_energy (i : σ) (k : Fin s) (hk : 1 ≤ k.val) (a : ℕ)
    (hf : Deg (energy p) ((a:ℝ) * (p:ℝ)^k.val) f) :
    (D p i k)^[a+1] f = 0 := by
  have hp : 0 < (p : ℝ) ^ k.val :=
    pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
  have hk' : (1:ℝ) ≤ (k.val:ℝ) := by exact_mod_cast hk
  have he : (p:ℝ)^k.val ≤ energy p (i,k) := by
    change (p:ℝ)^k.val ≤ (k.val:ℝ)*(p:ℝ)^k.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hp.le
  have hdeg := deg_iterate_D_energy i k hf (a+1)
  refine High.eq_zero ((Low.any (energy_nonneg p)).high ?_) hdeg
  rw [sub_neg, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ (a:ℝ)+1 by positivity)
  linarith

end Singmaster
