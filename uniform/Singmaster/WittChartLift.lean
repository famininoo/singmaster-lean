import Singmaster.WittChart
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Vanishing.Shear

set_option autoImplicit false
noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Vanishing.Stability (algHom_binary)

/- The two following lemmas reproduce the internal Stability interfaces of
OpenAI/math, commit d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/ABC/Vanishing/Stability.lean. The fixed upstream file
does not export these lemmas. -/

/-- Recover the adjusted weight bound before an injective monomial shear. -/
theorem low_of_shear {σ R : Type*} [CommRing R] {r : σ → ℕ} {w v : σ → ℝ}
    {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff, Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]

/-- Over a characteristic-(p) ring, a sufficiently high power of the
Teichmüller representative is divisible by the specified Witt-vector power. -/
theorem dvd_teich_power {R : Type*} [CommRing R] {p s e k : ℕ} [Fact p.Prime]
    [NeZero s] [CharP R p] (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)

private inductive ChartVar | g | z | y deriving DecidableEq

private def chartCost {s : ℕ} (i : ChartVar × Fin s) : ℝ :=
  if i.1 = .g ∧ i.2.val = 0 then 1 else 0

private theorem chartCost_nonneg {s : ℕ} (i : ChartVar × Fin s) : 0 ≤ chartCost i := by
  unfold chartCost
  split <;> norm_num

private def chartShear (p : ℕ) {s : ℕ} (i : ChartVar × Fin s) : ℕ :=
  if i.1 = .y then s * p ^ i.2.val else 0

private def chartPack {A : Type*} (G Z Y : A) : ChartVar → A
  | .g => G | .z => Z | .y => Y

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem low_waeval_chart {σ : Type*} {w : σ → ℝ} {b : ℝ}
    {f : WP (Fin 2) s K} (hw : ∀ i, 0 ≤ w i) (hf : Low Count.xBase b (wChart p f))
    (G Y : W p s (MvPolynomial σ K)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G,G*Y] f) := by
  rw [← waeval_wChart]
  refine Low.aeval hf ?_
  intro i
  unfold Count.xBase
  split
  · subst i
    exact hG
  · exact Low.any hw

private theorem chart_formal_factor [CharP K p] {b : ℝ} {f : WP (Fin 2) s K}
    (hf : Low Count.xBase b (wChart p f)) :
    Low chartCost b (waeval
      ![wx (p := p) (R := K) ChartVar.g * wx ChartVar.z, wx ChartVar.g * wx ChartVar.y] f) := by
  let S := Shear.send (R := K) (ChartVar.z, (0 : Fin s)) (chartShear p)
  apply low_of_shear (b := (ChartVar.z, (0 : Fin s))) (r := chartShear p) (v := chartCost)
  · intro i
    simp [chartCost]
  change Low chartCost b (S (waeval
    ![wx (p := p) (R := K) ChartVar.g * wx ChartVar.z, wx ChartVar.g * wx ChartVar.y] f))
  have hfixed (i : ChartVar) (hi : i ≠ .y) :
      W.map S (wx (p := p) i) = wx i := by
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (i,j)) = _ from Shear.send_X _ _ _]
    simp [chartShear, hi]
  have hshear : W.map S (wx (p := p) ChartVar.y) =
      W.teich (W.base (wx (p := p) (s := s) (R := K) ChartVar.z)) ^ s * wx ChartVar.y := by
    rw [← map_pow]
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (ChartVar.y,j)) = _ from Shear.send_X _ _ _,
      W.slot_teich_mul, ← pow_mul]
    simp [chartShear, base_wx, slot_wx]
  obtain ⟨U,hU⟩ := dvd_teich_power (e := 1) (k := s)
    (wx (p := p) (s := s) (R := K) ChartVar.z) (by omega)
  rw [pow_one] at hU
  rw [algHom_binary, map_mul, map_mul, hfixed .g (by decide), hfixed .z (by decide),
    hshear, hU]
  have hh : wx (p := p) (s := s) (R := K) ChartVar.g *
      (wx ChartVar.z * U * wx ChartVar.y) =
      (wx ChartVar.g * wx ChartVar.z) * (U * wx ChartVar.y) := by simp [mul_assoc]
  rw [hh]
  apply low_waeval_chart chartCost_nonneg hf
  rw [map_mul, base_wx]
  exact (Low.X (by simp [chartCost])).mul_right chartCost_nonneg

/-- (G_0)-order in the standard Witt chart persists after replacing
both chart inputs by arbitrary multiples of (G). -/
theorem low_waeval_mul_pair_of_wChart [CharP K p] {σ : Type*} {w : σ → ℝ}
    {b : ℝ} {f : WP (Fin 2) s K} (hw : ∀ i, 0 ≤ w i)
    (hf : Low Count.xBase b (wChart p f)) (G Z Y : W p s (MvPolynomial σ K))
    (hG : Low w 1 (W.base G)) : Low w b (waeval ![G*Z,G*Y] f) := by
  have h : Low w b (waeval (chartPack G Z Y)
    (waeval ![wx (p := p) (R := K) ChartVar.g * wx ChartVar.z, wx ChartVar.g * wx ChartVar.y] f)) := by
    apply Low.aeval (chart_formal_factor hf)
    rintro ⟨i,j⟩
    cases i with
    | g =>
      change Low w (if ChartVar.g = ChartVar.g ∧ j.val = 0 then 1 else 0) (G.slot j)
      by_cases hj : j = 0
      · subst j
        simpa [W.base_apply] using hG
      · have hj' : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
        simpa [hj'] using (Low.any hw : Low w 0 (G.slot j))
    | z => exact Low.any hw
    | y => exact Low.any hw
  simpa only [algHom_binary, map_mul, map_waeval_wx, chartPack] using h

end Singmaster
