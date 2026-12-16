import Growing07.GraphGroup
import OAI.NumberTheory.ABC.Witt.Ops

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {w : τ → ℝ}
variable (z : σ → W p s (MvPolynomial τ K))
variable (F : MvPolynomial σ (W p s (MvPolynomial τ K)))

private theorem wDeg_natCast (n : ℕ) : WDeg w 0 (n : W p s (MvPolynomial τ K)) := by
  rw [← map_natCast (W.map (p:=p) (s:=s) (C (σ:=τ) (R:=K)))]
  exact WDeg.map_C

theorem wDeg_coeff_translate
    (hz : ∀ i, WDeg w 1 (z i))
    (hD : F.totalDegree < s)
    (hF : ∀ a, WDeg w ((s-a.degree : ℕ) : ℝ) (F.coeff a))
    (a : σ →₀ ℕ) :
    WDeg w ((s-a.degree : ℕ) : ℝ) ((translate z F).coeff a) := by
  classical
  rw [coeff_translate, eval_eq]
  apply WDeg.sum
  intro b hb
  change WDeg w _ (coeff b (hasse a F) * _)
  rw [coeff_hasse]
  have hNZ : F.coeff (b+a) ≠ 0 := by
    intro h
    have hh := mem_support_iff.mp hb
    change coeff b (hasse a F) ≠ 0 at hh
    rw [coeff_hasse, h, mul_zero] at hh
    exact hh rfl
  have hda : b.degree + a.degree ≤ s := by
    rw [← map_add]
    exact (le_totalDegree (mem_support_iff.mpr hNZ)).trans hD.le
  have hP : WDeg w (b.degree : ℝ) (∏ i ∈ b.support, z i ^ b i) := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact WDeg.prod fun i _ => by simpa using (hz i).pow (b i)
  have hd : (s-(b+a).degree : ℕ) + b.degree = s-a.degree := by
    rw [map_add]
    omega
  have hd' : ((s-(b+a).degree : ℕ) : ℝ) + (b.degree : ℝ) =
      ((s-a.degree : ℕ) : ℝ) := by exact_mod_cast hd
  simpa only [zero_add, hd'] using ((wDeg_natCast _).mul (hF (b+a))).mul hP

/-- Only coefficients at exponents above the requested exponent enter the bound.
Translation values may have constants when their minimum weight is at least zero. -/
theorem wLow_coeff_translate_of_le {d : ℝ}
    (hz : ∀ i, WLow w 0 (z i)) (a : σ →₀ ℕ)
    (hF : ∀ c, a ≤ c → WLow w d (F.coeff c)) :
    WLow w d ((translate z F).coeff a) := by
  classical
  rw [coeff_translate, eval_eq]
  apply WLow.sum
  intro b _
  change WLow w d (coeff b (hasse a F) * _)
  rw [coeff_hasse]
  have hC := (wDeg_natCast (w := -w) (p:=p) (s:=s) (K:=K) ((b+a).choose a))
  have hN : WLow w 0 ((b+a).choose a : W p s (MvPolynomial τ K)) := by
    rw [wlow_iff_wdeg_neg, neg_zero]
    exact hC
  have hP : WLow w 0 (∏ i ∈ b.support, z i ^ b i) := by
    have h := WLow.prod (c := fun _ : σ => 0) (t := b.support)
      (z := fun i => z i ^ b i) fun i _ => by simpa using (hz i).pow (b i)
    simpa using h
  simpa only [zero_add, add_zero] using
    (hN.mul (hF (b+a) (le_add_of_nonneg_left (show 0 ≤ b from zero_le)))).mul hP

theorem wLow_coeff_translate {d : ℝ}
    (hz : ∀ i, WLow w 0 (z i)) (hF : ∀ a, WLow w d (F.coeff a)) (a : σ →₀ ℕ) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate_of_le z F hz a fun c _ => hF c

theorem wLow_coeff_translate_one
    (hz : ∀ i, WLow w 1 (z i)) (hF : ∀ a, WLow w 1 (F.coeff a)) (a : σ →₀ ℕ) :
    WLow w 1 ((translate z F).coeff a) :=
  wLow_coeff_translate z F (fun i => (hz i).mono zero_le_one) hF a

theorem wLow_coeff_translate_of_ne_zero {d : ℝ}
    (hz : ∀ i, WLow w 0 (z i)) (hF : ∀ a ≠ 0, WLow w d (F.coeff a))
    {a : σ →₀ ℕ} (ha : a ≠ 0) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate_of_le z F hz a fun c hac => hF c fun hc =>
    ha (le_antisymm (hc ▸ hac) (show 0 ≤ a from zero_le))

theorem wLow_coeff_translate_of_nonneg {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ a, WLow w d (F.coeff a)) (a : σ →₀ ℕ) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate z F (fun _ => WLow.any hw) hF a

theorem wLow_coeff_translate_of_nonneg_of_ne_zero {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ a ≠ 0, WLow w d (F.coeff a))
    {a : σ →₀ ℕ} (ha : a ≠ 0) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate_of_ne_zero z F (fun _ => WLow.any hw) hF ha

end Singmaster.Growing.Graph
