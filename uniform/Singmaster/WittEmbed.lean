import Singmaster.WittSource
import Singmaster.WittBound

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable {S : Set (σ → W p s K)}

omit [NeZero s] in
/-- Distinct source axes can be embedded in a larger Witt system, and
translated by independent constants, at unchanged normalized cost. -/
theorem WBox.embed {n : Fin 2 → ℕ} (hf : WBox p n d f) (hd : 0 ≤ d)
    {x : Fin 2 → σ} (hx : Function.Injective x) (hm : ∀ j, n j ≤ m (x j))
    (u : Fin 2 → W p s K) :
    WBox p m d (waeval (fun j => wx (x j) - W.map C (u j)) f) := by
  constructor
  · exact hf.en.waeval_energy (fun _ => WEnergy.wx.sub WEnergy.map_C)
  · intro k
    have hX (j : Fin 2) :
        WDeg (wAxis p k) (if x j = k then 1 else 0)
          (wx (p := p) (s := s) (R := K) (x j) - W.map C (u j)) :=
      WDeg.wx_scaled.sub (WDeg.map_C.mono (by split <;> norm_num))
    by_cases hr : ∃ j, x j = k
    · obtain ⟨j,rfl⟩ := hr
      have h : Deg (wAxis p (x j)) (d*n j) (waeval
          (fun l => wx (x l) - W.map C (u l)) f) := by
        apply (hf.axis j).waeval_scaled
        intro l
        simpa only [hx.eq_iff] using hX l
      exact h.mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm j)) hd)
    · have h : Deg (scaledWt p (fun _ : Fin 2 => 0)) (d*m k) f := by
        intro a _
        simp only [Finsupp.weight_apply, Finsupp.sum, scaledWt, zero_mul, smul_zero,
          Finset.sum_const_zero]
        positivity
      apply h.waeval_scaled
      intro l
      simpa only [ite_eq_right (show x l ≠ k from fun e => hr ⟨l,e⟩)] using hX l

omit [NeZero s] [DecidableEq σ] in
theorem waeval_shift_cancel (x : Fin 2 → σ) (u : Fin 2 → W p s K) (f : WP (Fin 2) s K) :
    waeval (fun j => wx (x j) - W.map C (u j)) (shift u f) =
      waeval (fun j => wx (p := p) (R := K) (x j)) f := by
  rw [waeval_shift]
  apply waeval_congr
  intro j
  change W.map C (u j) + (wx (x j)-W.map C (u j)) = _
  rw [add_sub_cancel]

end Singmaster
