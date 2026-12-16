import Singmaster.WittJetFactor
import Singmaster.WittBound
import OAI.NumberTheory.ABC.Witt.Eval

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [CharP K p]

/-- In characteristic (p), a first-order translated difference becomes
a jet congruence after raising to any multiple of a power of (p). -/
theorem jet_pow_of_low_one {F G : WP σ s K} {z : σ → W p s K}
    (h : Low (wt p) 1 (shift z (F-G))) {k H : ℕ} (hH : p^k ∣ H) :
    Jet z ((p:ℝ)^k/2) (F^H) (G^H) := by
  obtain ⟨q,rfl⟩ := hH
  simp only [pow_mul]
  apply Jet.pow
  rw [Jet, ← sub_pow_char_pow, map_pow]
  have h' := h.pow (p^k)
  rw [Nat.cast_pow, mul_one] at h'
  have hp : 0 < (p:ℝ)^k :=
    pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
  exact h'.high (by linarith)

variable [DecidableEq σ] [NeZero s]

/-- For high-window powers, transfer the first-order relation between
Witt products and extract a fixed base-axis factor at all centers. -/
theorem jetFactor_high_term (S : Set (σ → W p s K)) (m : σ → ℕ) (i : σ)
    (hi : 1 ≤ m i) (A Z Y : W p s (WP σ s K))
    (hA : WBound m 1 A) (_hZ : WBound m 1 Z) (hY : WBound m 1 Y)
    (hrel : ∀ z ∈ S, WLow (wt p) 1 (W.map (shift z) (A*Z-wx i*Y)))
    (b H E : ℕ) (hbH : b ≤ H) (hHE : H ≤ E) (hH : p^(s-1) ∣ H) :
    JetFactor S m i b ((p:ℝ)^(s-1)/2) (2*(E:ℝ)) ((W.base A)^E * (W.base Z)^H) := by
  let T : WP σ s K := X (i,(0:Fin s))
  let L := (W.base A)^(E-H) * T^(H-b) * (W.base Y)^H
  have hA' := hA.base (show (0:ℝ) ≤ 1 by norm_num)
  have hY' := hY.base (show (0:ℝ) ≤ 1 by norm_num)
  have hT : WBox p m 1 T := by
    simpa [T, base_wx] using (WBound.wx (p := p) (s := s) (K := K) i hi).base (show (0:ℝ) ≤ 1 by norm_num)
  have hdeg : WBox p m (2*(E:ℝ)) L := by
    have hh := ((hA'.pow (E-H)).mul (hT.pow (H-b))).mul (hY'.pow H)
    refine hh.mono ?_
    simp only [mul_one, Nat.cast_sub hHE, Nat.cast_sub hbH]
    have h' : (H:ℝ) ≤ E := by exact_mod_cast hHE
    have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  refine ⟨L,hdeg,?_⟩
  intro z hz
  have hlow : Low (wt p) 1
      (shift z (W.base A * W.base Z - T * W.base Y)) := by
    have hh := hrel z hz (0 : Fin s)
    change Low (wt p) ((1:ℝ)*(p:ℝ)^(0:ℕ)) ((W.map (shift z) (A*Z-wx i*Y)).slot 0) at hh
    rw [W.slot_map, ← W.base_apply] at hh
    simpa only [map_sub, map_mul, base_wx, T, pow_zero, mul_one] using hh
  have hj := (jet_pow_of_low_one (k := s-1) hlow hH).mul_left ((W.base A)^(E-H))
  rw [mul_pow, mul_pow] at hj
  have hleft : (W.base A)^(E-H)*((W.base A)^H*(W.base Z)^H) =
      (W.base A)^E*(W.base Z)^H := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hHE]
  have hright : (W.base A)^(E-H)*(T^H*(W.base Y)^H) = T^b*L := by
    dsimp only [L]
    have ht : T^H = T^b * T^(H-b) := by rw [← pow_add, Nat.add_sub_of_le hbH]
    rw [ht]
    ring
  rwa [hleft, hright] at hj

end Singmaster
