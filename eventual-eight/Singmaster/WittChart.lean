import Singmaster.WittBox
import Singmaster.SlotConcentration
import OAI.NumberTheory.ABC.Witt.Energy
import OAI.NumberTheory.ABC.Witt.Eval

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

/-- The chart ((X,Y)=(G,GW)) in Witt coordinates. -/
def wChart (p : ℕ) [Fact p.Prime] :
    WP (Fin 2) s K →ₐ[K] WP (Fin 2) s K :=
  waeval (p := p) ![wx (0 : Fin 2), wx 0 * wx 1]

theorem wAxis_zero_eq_xWt (p s : ℕ) :
    wAxis p (0 : Fin 2) = (Count.xWt p : Fin 2 × Fin s → ℝ) := by
  funext i
  simp only [wAxis, scaledWt, Count.xWt]
  split <;> simp_all

theorem wAxis_one_eq_yWt (p s : ℕ) :
    wAxis p (1 : Fin 2) = (yWt p : Fin 2 × Fin s → ℝ) := by
  funext i
  simp only [wAxis, scaledWt, yWt]
  split <;> simp_all

omit [Fact p.Prime] in
private theorem wx_axis_deg (i j : Fin 2) :
    WDeg (wAxis p i) (if j = i then 1 else 0)
      (wx (p := p) (s := s) (R := K) j) :=
  WDeg.wx_scaled

omit [Fact p.Prime] in
private theorem wx_axis_low (i j : Fin 2) :
    WLow (wAxis p i) (if j = i then 1 else 0)
      (wx (p := p) (s := s) (R := K) j) :=
  WLow.wx_scaled

theorem deg_energy_wChart [CharP K p] {d : ℝ} {f : WP (Fin 2) s K}
    (hf : Deg (energy p) d f) : Deg (energy p) d (wChart p f) := by
  apply hf.waeval_energy
  intro i
  fin_cases i
  · exact WEnergy.wx
  · exact WEnergy.wx.mul WEnergy.wx

private theorem deg_wAxis_wChart (i : Fin 2) {d : ℝ} {f : WP (Fin 2) s K}
    (hf : Deg (wt p) d f) : Deg (wAxis p i) d (wChart p f) := by
  apply hf.waeval_wt
  intro j
  fin_cases i <;> fin_cases j
  · simpa using (wx_axis_deg (p := p) (s := s) (K := K) 0 0)
  · simpa using ((wx_axis_deg (p := p) (s := s) (K := K) 0 0).mul
      (wx_axis_deg (p := p) (s := s) (K := K) 0 1))
  · exact (wx_axis_deg (p := p) (s := s) (K := K) 1 0).mono (by simp)
  · simpa using ((wx_axis_deg (p := p) (s := s) (K := K) 1 0).mul
      (wx_axis_deg (p := p) (s := s) (K := K) 1 1))

theorem deg_xWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Deg (wt p) d f) :
    Deg (Count.xWt p) d (wChart p f) := by
  rw [← wAxis_zero_eq_xWt p s]
  exact deg_wAxis_wChart 0 hf

theorem deg_yWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Deg (wt p) d f) :
    Deg (yWt p) d (wChart p f) := by
  rw [← wAxis_one_eq_yWt p s]
  exact deg_wAxis_wChart 1 hf

theorem low_xWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Low (wt p) d f) :
    Low (Count.xWt p) d (wChart p f) := by
  rw [← wAxis_zero_eq_xWt p s]
  apply hf.waeval_wt
  intro i
  fin_cases i
  · simpa using (wx_axis_low (p := p) (s := s) (K := K) 0 0)
  · simpa using ((wx_axis_low (p := p) (s := s) (K := K) 0 0).mul
      (wx_axis_low (p := p) (s := s) (K := K) 0 1))

theorem waeval_wChart {A : Type*} [CommRing A] [Algebra K A] (G W' : W p s A)
    (f : WP (Fin 2) s K) : waeval ![G,W'] (wChart p f) = waeval ![G,G*W'] f := by
  rw [wChart, algHom_waeval]
  have h : (fun i : Fin 2 => W.map (waeval (R := K) ![G,W'])
      ((![wx (0 : Fin 2), wx 0 * wx 1] : Fin 2 → W p s (WP (Fin 2) s K)) i)) = ![G,G*W'] := by
    funext i
    fin_cases i <;> simp
  rw [h]

end Singmaster
