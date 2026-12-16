import Growing07.GraphCellWeights
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Exact integer extraction of a lower monomial

For the lattice of §transport of the Singmaster candidate we replace
successive differences followed by triangular elimination with the adjugate
of one fixed integral Vandermonde matrix. This gives an *exact* one-step
derivative identity with integer multipliers depending only on the cutoff.
No division in the lattice is needed. The argument uses the Hasse API from
OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Hasse at d8a83e95f278.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph

variable {σ : Type*} {s : ℕ}

private def grid (s : ℕ) := Matrix.vandermonde (fun j : Fin (s+2) => (j.val : ℤ))

/-- The signed integral clearing factor. -/
def scale (s : ℕ) : ℤ := (grid s).det

theorem scale_ne_zero (s : ℕ) : scale s ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.ofNat_injective h)

/-- Integer weights selecting the linear term. -/
def wt (s : ℕ) (j : Fin (s+2)) : ℤ := (grid s).adjugate ⟨1, by omega⟩ j

theorem moment {k : ℕ} (hk : k ≤ s) :
    (∑ j : Fin (s+2), wt s j * (j.val : ℤ) ^ k) =
      if k = 1 then scale s else 0 := by
  let r : Fin (s+2) := ⟨1, by omega⟩
  let c : Fin (s+2) := ⟨k, by omega⟩
  change ((grid s).adjugate * grid s) r c = _
  rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : k = 1
  · rw [ite_eq_left (show r = c from Fin.ext h.symm), ite_eq_left h, smul_eq_mul, mul_one]; rfl
  · rw [ite_eq_right (show r ≠ c from fun he => h (congrArg Fin.val he.symm)), ite_eq_right h, smul_zero]

variable [DecidableEq σ]

private theorem moments_on_axis (i : σ) (t : ℤ) (m : σ →₀ ℕ) (hm : m.degree ≤ s) :
    (∑ j : Fin (s+2), wt s j * (m.prod fun a k => (Pi.single (M:=fun _ => ℤ) i ((j.val : ℤ)*t) a)^k)) =
      if m = Finsupp.single i 1 then scale s * t else 0 := by
  by_cases h : m.support ⊆ {i}
  · obtain ⟨k, rfl⟩ := Finsupp.support_subset_singleton'.mp h
    simp only [Finsupp.degree_single] at hm
    have hp (j : Fin (s+2)) :
        ((Finsupp.single i k).prod fun a k =>
          (Pi.single (M:=fun _ => ℤ) i ((j.val : ℤ)*t) a)^k) = ((j.val:ℤ)*t)^k := by
      rw [Finsupp.prod_single_index (h:=fun a k => (Pi.single (M:=fun _ => ℤ) i ((j.val : ℤ)*t) a)^k) (pow_zero _), Pi.single_eq_same]
    simp only [hp, mul_pow, ← mul_assoc, ← Finset.sum_mul, moment hm,
      (Finsupp.single_injective i).eq_iff]
    split <;> simp_all
  · obtain ⟨a, ha, hai⟩ := Finset.not_subset.mp h
    have he : m ≠ Finsupp.single i 1 := fun hm => h (Finsupp.eq_single_iff.mp hm).1
    rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finsupp.prod, Finset.prod_eq_zero ha, mul_zero]
    rw [Pi.single_eq_of_ne (show a ≠ i from fun h => hai (by simp [h]))]
    exact zero_pow (Finsupp.mem_support_iff.mp ha)

theorem extract_one (hs₀ : 0 < s) (i : σ) (t : ℤ) (p : MvPolynomial σ ℤ) (hp : p.totalDegree ≤ s) :
    (∑ j : Fin (s+2), wt s j • translate (Pi.single i ((j.val : ℤ)*t)) p) =
      (scale s * t) • hasse (Finsupp.single i 1) p := by
  simp only [translate_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hs (m : σ →₀ ℕ) (hm : m ∈ (hasseSeries p).support) :
      m.degree ≤ s := (degree_le_of_hasse_ne_zero ((mem_support_hasseSeries m p).mp hm)).trans hp
  rw [Finset.sum_eq_single (Finsupp.single i 1)]
  · rw [← Finset.sum_smul, moments_on_axis _ _ _ (by simpa using (show 1 ≤ s from hs₀)), ite_eq_left rfl]
  · intro m hm hne
    rw [← Finset.sum_smul, moments_on_axis _ _ _ (hs m hm), ite_eq_right hne, zero_smul]
  · intro h
    have hzero := not_not.mp (mt (mem_support_hasseSeries _ _).mpr h)
    simp [hzero]

theorem extract_monomial (i : σ) (t c : ℤ) (a : σ →₀ ℕ) (ha : a.degree < s) :
    (∑ j : Fin (s+2), translate (Pi.single i ((j.val : ℤ)*t))
      (monomial (a + Finsupp.single i 1) (wt s j * c))) =
      monomial a (scale s * (a i + 1 : ℤ) * c * t) := by
  let p := monomial (a + Finsupp.single i 1) c
  have hp : p.totalDegree ≤ s := (totalDegree_monomial_le _ _).trans (by
    change (a + Finsupp.single i 1).degree ≤ s
    rw [map_add, Finsupp.degree_single]; omega)
  have h := extract_one (by omega) i t p hp
  simp only [p, ← map_smul, hasse_monomial, add_tsub_cancel_right,
    Finsupp.choose_single, Finsupp.add_apply, Finsupp.single_eq_same, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one, smul_eq_mul] at h
  convert h using 2
  ring

end Singmaster.Growing.Transport
