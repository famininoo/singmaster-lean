import Singmaster.WittEnergy
import OAI.NumberTheory.ABC.Witt.Determinant

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (D D_apply)
variable {σ R : Type*} [DecidableEq σ] [CommRing R] {p s : ℕ}
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s R}

/-- Single-axis Witt weight. -/
def wAxis (p : ℕ) (i : σ) : σ × Fin s → ℝ :=
  scaledWt p (fun j => if j = i then 1 else 0)

/-- The common cost is independent of the side lengths m. -/
structure WBox (p : ℕ) (m : σ → ℕ) (d : ℝ) (f : WP σ s R) : Prop where
  en : Deg (energy p) d f
  axis : ∀ i, Deg (wAxis p i) (d * m i) f

theorem wAxis_nonneg (i : σ) (j : σ × Fin s) : 0 ≤ wAxis p i j :=
  scaledWt_nonneg p (fun _ => by split <;> norm_num) j

namespace WBox

theorem mono (hf : WBox p m d f) (he : d ≤ e) : WBox p m e f :=
  ⟨hf.en.mono he, fun i => (hf.axis i).mono (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem zero : WBox p m d (0 : WP σ s R) := ⟨Deg.zero, fun _ => Deg.zero⟩

theorem const (c : R) (hd : 0 ≤ d) : WBox p m d (C c : WP σ s R) :=
  ⟨Deg.C hd, fun _ => Deg.C (by positivity)⟩

theorem one (hd : 0 ≤ d) : WBox p m d (1 : WP σ s R) :=
  ⟨Deg.one hd, fun _ => Deg.one (by positivity)⟩

theorem add (hf : WBox p m d f) (hg : WBox p m d g) : WBox p m d (f + g) :=
  ⟨hf.en.add hg.en, fun i => (hf.axis i).add (hg.axis i)⟩

theorem neg (hf : WBox p m d f) : WBox p m d (-f) :=
  ⟨hf.en.neg, fun i => (hf.axis i).neg⟩

theorem mul (hf : WBox p m d f) (hg : WBox p m e g) : WBox p m (d + e) (f * g) :=
  ⟨hf.en.mul hg.en, fun i => by rw [add_mul]; exact (hf.axis i).mul (hg.axis i)⟩

theorem C_mul (hf : WBox p m d f) (c : R) : WBox p m d (C c * f) :=
  ⟨hf.en.C_mul c, fun i => (hf.axis i).C_mul c⟩

theorem pow (hf : WBox p m d f) (n : ℕ) : WBox p m (n*d) (f^n) :=
  ⟨hf.en.pow n, fun i => by rw [mul_assoc]; exact (hf.axis i).pow n⟩

theorem sum {ι : Type*} {u : Finset ι} {F : ι → WP σ s R}
    (hF : ∀ i ∈ u, WBox p m d (F i)) : WBox p m d (∑ i ∈ u, F i) :=
  ⟨Deg.sum (fun j hj => (hF j hj).en), fun i => Deg.sum (fun j hj => (hF j hj).axis i)⟩

theorem det {n : ℕ} {M : Matrix (Fin n) (Fin n) (WP σ s R)}
    (hM : ∀ i j, WBox p m d (M i j)) : WBox p m (n*d) M.det := by
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Deg.det (M := M) (c := fun _ => d) (fun i j => (hM i j).en)
  · intro i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using Deg.det (M := M) (c := fun _ => d * m i) (fun x y => (hM x y).axis i)

variable [Fact p.Prime]

theorem inv (hf : WBox p m d f) (a : σ × Fin s →₀ ℕ) : WBox p m d (invDeriv p a f) := by
  constructor
  · exact (hf.en.invDeriv_energy a).mono (sub_le_self _ (weight_nonneg (energy_nonneg p) a))
  · intro i
    exact ((hf.axis i).invDeriv_scaled a).mono (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))

theorem iter (hf : WBox p m d f) (i : σ) (k : Fin s) (n : ℕ) :
    WBox p m d ((D p i k)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply', D_apply]; exact ih.inv _

theorem root [CharP R p] [IsDomain R] (hf : WBox p m (p*d) (f^p)) : WBox p m d f :=
  ⟨hf.en.of_frobenius, fun i => by
    have hi := hf.axis i
    rw [mul_assoc] at hi
    exact hi.of_frobenius⟩

end WBox
end Singmaster
