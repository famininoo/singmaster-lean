import Singmaster.WittEliminate
import Singmaster.WittBase

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero MvPolynomial
variable {σ K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime]
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s K} {a : ℕ} {k l : Fin s}
local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

/-- One bound for all axis factors, all energies and all multiplier costs.
It depends only on the initial factor, number of axes and number of descents. -/
def elimCost (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => jump^[n] a + elimCost n k (jump^[n] a)

variable [Fintype σ] [NeZero s] [CharP K p] [PerfectRing K p]
local notation "N" => Fintype.card σ

/-- A base polynomial power, with a bounded multiplier certificate. -/
theorem witt_project_power {k : ℕ} (hk : k < s) (ha : elimCost N k a < p)
    (hne : f ≠ 0) (hf : WBox p m (a*(p:ℝ)^k) f) :
    ∃ B : MvPolynomial σ K, B ≠ 0 ∧
      (∀ i, B.degreeOf i ≤ elimCost N k a * m i) ∧
      WRep p m (elimCost N k a * (p:ℝ)^k) (((N:ℝ)+1)*k*(p:ℝ)^k)
        f ((rename (fun i => (i,(0:Fin s))) B)^(p^k)) := by
  induction k generalizing a f with
  | zero =>
    rw [elimCost] at ha
    rw [pow_zero, mul_one] at hf
    obtain ⟨B,hB,hd⟩ := base_of_energy ha hf.en hf.axis
    refine ⟨B,fun hb => hne (hB.symm.trans (by rw [hb,map_zero])),hd,?_⟩
    rw [pow_zero p,pow_one,hB]
    exact WRep.refl (by positivity) (by positivity)
  | succ k ih =>
    let j := jump^[N] a
    let c := elimCost N k j
    change j+c < p at ha
    have hk' : k < s := by omega
    obtain ⟨g,hg,hbg,hr⟩ := WCarrier.descend
      (k := ⟨k+1,hk⟩) (l := ⟨k,hk'⟩) (a := a) rfl (show j ≤ p by omega) hne hf
    obtain ⟨B,hB,hd,hrep⟩ := ih (a := j) hk' (by change c < p; omega) hg hbg
    refine ⟨B,hB, fun i => (hd i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),?_⟩
    rw [pow_succ p k, pow_mul]
    refine (hr.trans hrep.pth).mono ?_ ?_
    · change (p:ℝ) * (c * (p:ℝ)^k) + j * (p:ℝ)^(k+1) ≤ (↑(j+c):ℝ) * (p:ℝ)^(k+1)
      rw [Nat.cast_add]; apply le_of_eq; ring
    · change ((N:ℝ)+1)*(p:ℝ)^(k+1) + p*(((N:ℝ)+1)*k*(p:ℝ)^k)
        ≤ ((N:ℝ)+1)*↑(k+1)*(p:ℝ)^(k+1)
      rw [Nat.cast_add_one]; apply le_of_eq; ring


/-- Projection with the actual family of bounded polynomial multipliers.
The characteristic cutoff is independent of either side length. -/
theorem witt_projection {m : Fin 2 → ℕ} {f : WP (Fin 2) s K}
    (ha : elimCost 2 (s-1) a < p)
    (hne : f ≠ 0) (hf : WBox p m (a*(p:ℝ)^(s-1)) f) :
    ∃ (B : MvPolynomial (Fin 2) K) (u : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K),
      B ≠ 0 ∧ (∀ i, B.degreeOf i ≤ elimCost 2 (s-1) a * m i) ∧
      (∀ b, WBox p m (elimCost 2 (s-1) a * (p:ℝ)^(s-1)) (u b)) ∧
      aeval (fun i => ((X (i,(0:Fin s))) : WP (Fin 2) s K)^(p^(s-1))) B =
        ∑ b ∈ invSupport p f with Finsupp.weight (wt p) b ≤ 4*s*(p:ℝ)^(s-1),
          u b * invDeriv p b f := by
  have hk : s-1 < s := Nat.sub_lt (NeZero.pos _) (by decide)
  obtain ⟨B,hB,hd,hr⟩ := witt_project_power hk (by simpa using ha) hne hf
  rw [Fintype.card_fin] at hd hr
  have ht : ((↑(2:ℕ):ℝ)+1)*↑(s-1)*(p:ℝ)^(s-1) ≤ 4*s*(p:ℝ)^(s-1) := by
    have hs : (↑(s-1):ℝ) ≤ s := Nat.cast_le.mpr (Nat.sub_le _ _)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) s]) (by positivity)
  obtain ⟨u,hu,hru⟩ := (hr.mono le_rfl ht).coefficients
  rw [rename_base_pow_eq_aeval_map_frobenius] at hru
  refine ⟨MvPolynomial.map (iterateFrobenius K p (s-1)) B, u, ?_, ?_, hu, hru⟩
  · intro hz
    exact hB (MvPolynomial.map_injective _ (RingHom.injective _) (hz.trans (map_zero _).symm))
  · exact fun i => (degreeOf_map_iterateFrobenius_le B _ _).trans (hd i)

end Singmaster
