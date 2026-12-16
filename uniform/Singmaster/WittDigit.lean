import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.Energy
import OAI.NumberTheory.ABC.Witt.Eval

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

/-- The ordinary polynomial for a digit expansion in a variable radix. -/
def digitPoly (R : Type*) [CommRing R] {σ : Type*} {k : ℕ}
    (θ : σ) (d : Fin k → σ) : MvPolynomial σ R :=
  ∑ i : Fin k, (X θ)^i.val * X (d i)

/-- The same digit expansion in Witt coordinates. -/
def wDigits (K : Type*) [CommRing K] (p s : ℕ) [Fact p.Prime]
    {σ : Type*} {k : ℕ} (θ : σ) (d : Fin k → σ) : W p s (WP σ s K) :=
  ∑ i : Fin k, (wx θ)^i.val * wx (d i)

variable {K : Type*} [CommRing K] {σ : Type*} {k p s : ℕ} [Fact p.Prime]

theorem wDigits_base [NeZero s] (θ : σ) (d : Fin k → σ) :
    W.base (wDigits K p s θ d) =
      aeval (fun j => (X (j,(0:Fin s)) : WP σ s K)) (digitPoly K θ d) := by
  simp only [wDigits,digitPoly,map_sum,map_mul,map_pow,base_wx,aeval_X]

theorem map_waeval_wDigits {A : Type*} [CommRing A] [Algebra K A]
    (ζ : σ → W p s A) (θ : σ) (d : Fin k → σ) :
    W.map (waeval (R := K) ζ) (wDigits K p s θ d) =
      ∑ i : Fin k, (ζ θ)^i.val * ζ (d i) := by
  simp only [wDigits,map_sum,map_mul,map_pow,map_waeval_wx]

theorem wDigits_energy [CharP K p] (θ : σ) (d : Fin k → σ) :
    WEnergy (energy p) (wDigits K p s θ d) := by
  apply WEnergy.sum
  intro i _
  exact (WEnergy.wx.pow i.val).mul WEnergy.wx

/-- The digit expression has the maximum of the individual monomial
costs as a normalized Witt degree bound. -/
theorem wDigits_wDeg (θ : σ) (d : Fin k → σ) (v : σ → ℝ) {e : ℝ}
    (h : ∀ i, (i.val:ℝ)*v θ + v (d i) ≤ e) :
    WDeg (scaledWt p v) e (wDigits K p s θ d) := by
  apply WDeg.sum
  intro i _
  have hθ : WDeg (scaledWt p v) (v θ) (wx (p := p) (s := s) (R := K) θ) :=
    WDeg.wx_scaled
  have hd : WDeg (scaledWt p v) (v (d i)) (wx (p := p) (s := s) (R := K) (d i)) :=
    WDeg.wx_scaled
  exact ((hθ.pow _).mul hd).mono (h i)

omit [Fact p.Prime] in
/-- The corresponding weighted bound for the ordinary digit polynomial. -/
theorem digitPoly_deg (θ : σ) (d : Fin k → σ) (v : σ → ℝ) {e : ℝ}
    (h : ∀ i, (i.val:ℝ)*v θ + v (d i) ≤ e) :
    Deg v e (digitPoly K θ d) := by
  apply Deg.sum
  intro i _
  have hθ : Deg v (v θ) (X θ : MvPolynomial σ K) := Deg.X le_rfl
  have hd : Deg v (v (d i)) (X (d i) : MvPolynomial σ K) := Deg.X le_rfl
  exact ((hθ.pow _).mul hd).mono (h i)

end Singmaster
