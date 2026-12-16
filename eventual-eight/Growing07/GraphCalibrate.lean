import Growing07.GraphScale

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Filter Probes
open scoped Classical

/-- The quantities fixed before the channel count and the digit count. -/
structure Calibration (C ρ γ a₀ : ℝ) : Prop where
  gamma_pos : 0 < γ
  gamma_le : γ ≤ 1
  cost : 40000*(C+1)*γ ≤ 1
  aperture_pos : 0 < a₀
  aperture_le : a₀ ≤ 1/4
  room : 8*a₀ ≤ ρ*γ

variable {C ρ γ a₀ : ℝ} {n Q T : ℕ}
theorem calibrated (hC : 0 ≤ C) (hρ : 0 < ρ) :
    Calibration C ρ (1/(40000*(C+10))) (min 1 (ρ/2*(1/(40000*(C+10))))/4) := by
  have hc : 0 < 40000*(C+10) := by positivity
  refine ⟨by positivity,?_,?_,by positivity,?_,?_⟩
  · rw [div_le_iff₀ hc]; linarith
  · rw [←mul_div_assoc,div_le_iff₀ hc]; linarith
  · gcongr; exact min_le_left _ _
  · linarith only [min_le_right (1:ℝ) (ρ/2*(1/(40000*(C+10))))]

def channels (γ : ℝ) (n T : ℕ) : ℕ := ⌊T / (γ*n)⌋₊

theorem Calibration.scale (hc : Calibration C ρ γ a₀) (hn : 0 < n)
    (ht : 2*γ*n ≤ T) :
    2 ≤ channels γ n T ∧
    10000*(C+1)*T ≤ (n:ℝ)*channels γ n T ∧
    2*a₀*channels γ n T*n ≤ ρ/2*T := by
  have hg : 0 < γ*n := mul_pos hc.gamma_pos (by positivity)
  have h₂ : (2:ℝ) ≤ T/(γ*n) := (le_div_iff₀ hg).mpr (by linarith only [ht])
  have hQ : 2 ≤ channels γ n T := Nat.le_floor (by simpa using h₂)
  have hi : (channels γ n T:ℝ)*(γ*n) ≤ T :=
    (le_div_iff₀ hg).mp (Nat.floor_le (by linarith only [h₂]))
  have hj : (T:ℝ) < ((channels γ n T:ℝ)+1)*(γ*n) :=
    (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  refine ⟨hQ,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hc.gamma_pos
    have hl := mul_le_mul_of_nonneg_right hc.cost (Nat.cast_nonneg T)
    linarith only [hl,hj,ht]
  · apply le_of_mul_le_mul_left _ hc.gamma_pos
    have hx := mul_le_mul_of_nonneg_right hi hc.aperture_pos.le
    have hy := mul_le_mul_of_nonneg_right hc.room (Nat.cast_nonneg T)
    linarith only [hx,hy,mul_nonneg hc.aperture_pos.le (Nat.cast_nonneg (α:=ℝ) T)]

variable {s q t N k θ : ℕ} {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}
local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t
local notation "T₁" => support₁ l η k B C₀ T
local notation "T₂" => support₂ l η k B C₀ T

/-- The sign array can be fixed independently of the reduction prime. -/
theorem sign_decoder (h : Shape s q t N a l U η)
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Window B C₀ k T ρ)
    (hc : Calibration (budget B C₀) ρ γ a₀)
    (hn : 0 < n) (hn' : (2^(k+5))^2 ∣ n) (ht : 2*γ*n ≤ T) :
    ∃ A : Fin n → Vars k → ℤ, (∀ i j, |A i j| = 1) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        letI : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
        let J := order ρ T
        let r := sideOrder k J
        let Q := channels γ n T
        Robust A (wThrough (substitute (ZMod p) p s k) ⁻¹'
          wCenters p s (ZMod p) sx sg sy (lengths l U))
          (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
          (digits (ZMod p) k ^ (B*(T-2*J))) J T₁ T₂
          (cap s*Q*P p s) (a₀*Q*P p s) (a₀/cap s) := by
  have h₂ : k+5 < 2^(k+5) := Nat.lt_two_pow_self
  obtain ⟨A,hA,hm⟩ := exists_sign_moments (by omega) ⟨k+5,rfl⟩ h₂.le hn'
  obtain ⟨hQ,hc₁,hc₂⟩ := hc.scale hn ht
  let _ : NeZero n := ⟨hn.ne'⟩
  refine ⟨A,hA,eventually_decoder h hN u hQ hm ?_ hc.aperture_pos ?_ ?_⟩
  · simpa using hc₁
  · linarith only [hc.aperture_le]
  · simpa using hc₂

end Singmaster.Growing.Graph
