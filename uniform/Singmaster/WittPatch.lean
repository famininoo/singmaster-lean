import Singmaster.WittPartition
import Singmaster.WittBound

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [Field K] {σ : Type*} {s : ℕ}

def wOmit (p : ℕ) [Fact p.Prime] (i : σ) (n : ℕ) (j : Fin n) :
    W p s (WP σ s K) :=
  ∏ l ∈ Finset.univ.erase j, (wx i - W.map C (l.val : W p s K))

def wFalling (p : ℕ) [Fact p.Prime] (i : σ) (n : ℕ) :
    W p s (WP σ s K) :=
  ∏ l : Fin n, (wx i - W.map C (l.val : W p s K))

variable {p : ℕ} [Fact p.Prime]

theorem wOmit_mul (i : σ) (n : ℕ) (j : Fin n) :
    wOmit (K := K) (s := s) p i n j * (wx i - W.map C (j.val : W p s K)) =
      wFalling p i n := by
  exact Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)

theorem base_wOmit [NeZero s] (i : σ) (n : ℕ) (j : Fin n) :
    W.base (wOmit (K := K) (s := s) p i n j) =
      Polynomial.aeval (X (i,(0:Fin s)) : WP σ s K) (omitPoly K n j) := by
  rw [aeval_omitPoly_base]
  simp only [wOmit, map_prod, map_sub, base_wx, map_natCast]

theorem base_wFalling [NeZero s] (i : σ) (n : ℕ) :
    W.base (wFalling (K := K) (s := s) p i n) =
      ∏ j : Fin n, (X (i,(0:Fin s)) - C (j.val:K)) := by
  simp only [wFalling, map_prod, map_sub, base_wx, map_natCast]

variable [DecidableEq σ] [CharP K p]

theorem wOmit_bound (m : σ → ℕ) (i : σ) (n : ℕ) (j : Fin n) (hn : n ≤ m i) :
    WBound m 1 (wOmit (K := K) (s := s) p i n j) := by
  apply WBound.falling
  exact (Finset.card_erase_le (s := Finset.univ) (a := j)).trans (by simpa using hn)

theorem wFalling_bound (m : σ → ℕ) (i : σ) (n : ℕ) (hn : n ≤ m i) :
    WBound m 1 (wFalling (K := K) (s := s) p i n) := by
  apply WBound.falling
  simpa using hn

omit [CharP K p] in
/-- A polynomial in a single base variable inherits a Witt box bound
from its ordinary univariate degree. -/
theorem wBox_aeval_base [NeZero s] (m : σ → ℕ) (i : σ) (hi : 1 ≤ m i)
    (V : Polynomial K) (E : ℕ) (hV : V.natDegree ≤ E) :
    WBox p m (E:ℝ) (Polynomial.aeval (X (i,(0:Fin s)) : WP σ s K) V) := by
  let x : WP σ s K := X (i,(0:Fin s))
  have hx : WBox p m 1 x := by
    change WBox p m 1 (X (i,(0:Fin s)))
    rw [← base_wx (p := p) i]
    exact (WBound.wx i hi).base (by norm_num)
  change WBox p m (E:ℝ) (Polynomial.aeval x V)
  rw [V.as_sum_support_C_mul_X_pow, map_sum]
  apply WBox.sum
  intro j hj
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hh : j ≤ E := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans hV
  exact (((hx.pow j).C_mul (V.coeff j)).mono (by simpa using (Nat.cast_le.mpr hh : (j:ℝ) ≤ E)))

/-- Lift the univariate partition of unity to the Witt base axis. -/
theorem exists_wOmit_partition [NeZero s] (m : σ → ℕ) (i : σ) (n : ℕ) (E : ℕ)
    (hn : 0 < n) (hnp : n ≤ p) (hnm : n ≤ m i) :
    ∃ U : Fin n → WP σ s K, (∀ j, WBox p m (E:ℝ) (U j)) ∧
      ∑ j, (W.base (wOmit p i n j))^E * U j = 1 := by
  obtain ⟨V,hV,hpart⟩ := exists_omitPoly_partition (K := K) hn hnp E
  let H : Polynomial K →ₐ[K] WP σ s K := Polynomial.aeval (X (i,(0:Fin s)) : WP σ s K)
  refine ⟨fun j => H (V j), fun j => wBox_aeval_base m i (by omega) (V j) E (hV j), ?_⟩
  simpa only [map_sum,map_pow,map_mul,map_one,H,base_wOmit] using congrArg H hpart

end Singmaster
