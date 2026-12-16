import Singmaster.WittBox
import Singmaster.WittAdjoint

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ}

/-- Bounds on the energy and on each normalized axis degree of a Witt vector. -/
structure WBound (m : σ → ℕ) (d : ℝ) (x : W p s (WP σ s K)) : Prop where
  en : WEnergy (energy p) x
  axis : ∀ i, WDeg (wAxis p i) (d*m i) x

namespace WBound

variable {m : σ → ℕ} {d e : ℝ} {x y : W p s (WP σ s K)}

theorem mono (hx : WBound m d x) (hde : d ≤ e) : WBound m e x :=
  ⟨hx.en, fun i => (hx.axis i).mono (mul_le_mul_of_nonneg_right hde (Nat.cast_nonneg _))⟩

variable [Fact p.Prime]

theorem add (hx : WBound m d x) (hy : WBound m d y) : WBound m d (x+y) :=
  ⟨hx.en.add hy.en, fun i => (hx.axis i).add (hy.axis i)⟩

theorem sub (hx : WBound m d x) (hy : WBound m d y) : WBound m d (x-y) :=
  ⟨hx.en.sub hy.en, fun i => (hx.axis i).sub (hy.axis i)⟩

theorem mul [CharP K p] (hx : WBound m d x) (hy : WBound m e y) :
    WBound m (d+e) (x*y) :=
  ⟨hx.en.mul hy.en, fun i => by rw [add_mul]; exact (hx.axis i).mul (hy.axis i)⟩

omit [Fact p.Prime] in
theorem wx (i : σ) (hi : 1 ≤ m i) :
    WBound m 1 (Witt.wx (p := p) (s := s) (R := K) i) := by
  refine ⟨WEnergy.wx, ?_⟩
  intro j
  have hj : WDeg (wAxis p j) (if i = j then 1 else 0)
      (Witt.wx (p := p) (s := s) (R := K) i) := WDeg.wx_scaled
  apply hj.mono
  split
  next h =>
    subst j
    rw [one_mul]
    exact_mod_cast hi
  next => positivity

theorem map_C (a : W p s K) : WBound m 0 (W.map C a) :=
  ⟨WEnergy.map_C, fun _ => by rw [zero_mul]; exact WDeg.map_C⟩

theorem base [NeZero s] (hx : WBound m d x) (hd : 0 ≤ d) :
    WBox p m d (W.base x) := by
  constructor
  · have h : Deg (energy p) 0 (x.slot 0) := by simpa using hx.en 0
    exact h.mono hd
  · exact fun i => (hx.axis i).slot_zero

theorem adj [NeZero s] [CharP K p] (hx : WBound m d x) (hd : 0 ≤ d) :
    WBound m (s*d) (wAdj x) := by
  refine ⟨wAdj_wEnergy hx.en, ?_⟩
  intro i
  rw [mul_assoc]
  exact wAdj_wDeg (by positivity) (hx.axis i)

set_option maxHeartbeats 500000 in
theorem falling [CharP K p] {ι : Type*} {t : Finset ι}
    (i : σ) (a : ι → W p s K) (hi : t.card ≤ m i) :
    WBound m 1 (∏ j ∈ t, (Witt.wx (p := p) i - W.map C (a j))) := by
  refine ⟨WEnergy.prod (fun _ _ => WEnergy.wx.sub WEnergy.map_C), ?_⟩
  intro k
  have hX : WDeg (wAxis p k) (if i = k then 1 else 0)
      (Witt.wx (p := p) (s := s) (R := K) i) := WDeg.wx_scaled
  have hprod := WDeg.prod (t := t) (c := fun _ => if i = k then (1:ℝ) else 0)
    (z := fun j => Witt.wx (p := p) i - W.map C (a j)) (fun _ _ =>
      hX.sub (WDeg.map_C.mono (by split <;> norm_num)))
  apply hprod.mono
  by_cases hk : i = k
  · subst k
    simpa [Finset.sum_const, nsmul_eq_mul] using (Nat.cast_le.mpr hi : (t.card:ℝ) ≤ m i)
  · simp [hk]

end WBound
end Singmaster
