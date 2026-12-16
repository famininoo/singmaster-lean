import OAI.NumberTheory.ABC.Witt.WeightsBasic
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

variable {σ K : Type*} [Field K]

/-- Taking a Hasse coefficient reduces the weight bound by the
weight of its exponent. -/
theorem deg_hasse {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ K}
    (hf : Deg w d f) (k : σ →₀ ℕ) : Deg w (d-weight w k) (hasse k f) := by
  intro a ha
  have h := hf (a+k) (mem_support_of_mem_support_hasse ha)
  change weight w (a+k) ≤ d at h
  rw [map_add] at h
  exact le_sub_iff_add_le.mpr h

/-- The top weighted piece of a product is the product of the top
weighted pieces, for arbitrary real weights. -/
theorem keep_weight_mul_top {w : σ → ℝ} {d e : ℝ} {f g : MvPolynomial σ K}
    (hf : Deg w d f) (hg : Deg w e g) :
    keep (fun a => weight w a = d+e) (f*g) =
      keep (fun a => weight w a = d) f * keep (fun a => weight w a = e) g := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [coeff_keep, coeff_mul, coeff_mul]
  have hanti {u : (σ →₀ ℕ) × (σ →₀ ℕ)} (hu : u ∈ Finset.antidiagonal a) :
      weight w u.1 + weight w u.2 = weight w a := by
    rw [← map_add, Finset.mem_antidiagonal.mp hu]
  split
  · rename_i ha
    apply Finset.sum_congr rfl
    intro u hu
    simp only [coeff_keep]
    by_cases hfu : f.coeff u.1 = 0
    · simp [hfu]
    by_cases hgu : g.coeff u.2 = 0
    · simp [hgu]
    have hfd : weight w u.1 ≤ d := hf _ (mem_support_iff.mpr hfu)
    have hgd : weight w u.2 ≤ e := hg _ (mem_support_iff.mpr hgu)
    have hsum := hanti hu
    have h1 : weight w u.1 = d := by linarith
    have h2 : weight w u.2 = e := by linarith
    simp [h1,h2]
  · rename_i ha
    symm
    apply Finset.sum_eq_zero
    intro u hu
    rw [coeff_keep,coeff_keep]
    by_cases h1 : weight w u.1 = d
    · have h2 : weight w u.2 ≠ e := fun h => ha ((hanti hu).symm.trans (by rw [h1,h]))
      simp only [h2,ite_false,mul_zero]
    · simp only [h1,ite_false,zero_mul]

/-- Cancel a known attained top weight in a product degree bound. -/
theorem deg_of_mul_left_top {w : σ → ℝ} {d e : ℝ} {h q : MvPolynomial σ K}
    (hh : Deg w e h) (htop : ∃ a ∈ h.support, weight w a = e)
    (hq : Deg w d (h*q)) : Deg w (d-e) q := by
  classical
  by_cases hq0 : q = 0
  · rw [hq0]; exact Deg.zero
  obtain ⟨a,ha,hwa⟩ := htop
  obtain ⟨b,hb,hwb⟩ := Finset.exists_max_image q.support (weight w)
    (support_nonempty.mpr hq0)
  have hnt : keep (fun u => weight w u = e) h ≠ 0 :=
    support_nonempty.mp ⟨a,mem_support_keep.mpr ⟨ha,hwa⟩⟩
  have hnq : keep (fun u => weight w u = weight w b) q ≠ 0 :=
    support_nonempty.mp ⟨b,mem_support_keep.mpr ⟨hb,rfl⟩⟩
  have hk := keep_weight_mul_top hh hwb
  have hne : keep (fun u => weight w u = e+weight w b) (h*q) ≠ 0 :=
    hk ▸ mul_ne_zero hnt hnq
  obtain ⟨m,hm⟩ := support_nonempty.mpr hne
  obtain ⟨hms,hmw⟩ := mem_support_keep.mp hm
  have hhq := hq m hms
  change weight w m ≤ d at hhq
  change weight w m = e + weight w b at hmw
  rw [hmw] at hhq
  intro u hu
  exact (hwb u hu).trans (by linarith)

/-- If taking the Hasse derivative leaves a nonzero factor (h), the
quotient has the original (Q)-degree bound minus the Hasse weight. -/
theorem deg_hasse_quot {w : σ → ℝ} {d : ℝ} {h Q q : MvPolynomial σ K}
    {k : σ →₀ ℕ} (hmul : hasse k (h*Q) = h*q) (h₀ : h ≠ 0)
    (hQ : Deg w d Q) : Deg w (d-weight w k) q := by
  classical
  obtain ⟨a,ha,hta⟩ := Finset.exists_max_image h.support (weight w)
    (support_nonempty.mpr h₀)
  have hh : Deg w (weight w a) h := hta
  have h := deg_hasse (hh.mul hQ) k
  rw [hmul] at h
  have h' := deg_of_mul_left_top hh ⟨a,ha,rfl⟩ h
  convert h' using 1
  ring

end Singmaster
