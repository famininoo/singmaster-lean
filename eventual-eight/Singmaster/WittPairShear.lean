import Singmaster.WittChartLift

set_option autoImplicit false
noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Vanishing.Stability (algHom_binary)

variable {K : Type*} [CommRing K] {s : ℕ}

/-- A simultaneous factor (G), with positive base-slot order, yields the
specified lower bound for the evaluated polynomial. -/
def WPairLow (p : ℕ) [Fact p.Prime] [NeZero s] (b : ℝ) (f : WP (Fin 2) s K) : Prop :=
  ∀ {σ : Type} (w : σ → ℝ), (∀ i, 0 ≤ w i) →
    ∀ G Z Y : W p s (MvPolynomial σ K), Low w 1 (W.base G) →
      Low w b (waeval ![G*Z,G*Y] f)

variable {p : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

theorem wPairLow_of_low_xBase_wChart {b : ℝ} {f : WP (Fin 2) s K}
    (hf : Low Count.xBase b (wChart p f)) : WPairLow p b f := by
  intro σ w hw G Z Y hG
  exact low_waeval_mul_pair_of_wChart hw hf G Z Y hG

/- The simultaneous perturbation follows the second shear in
openai/math, commit d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/ABC/Vanishing/Stability.lean. -/

private inductive PairVar | g | z | y | d0 | d1

private def pairCost (p : ℕ) {s : ℕ} (a : PairVar × Fin s) : ℝ :=
  match a with
  | (.g, j) => if j.val = 0 then 1 else 0
  | (.d0, j) | (.d1, j) => s * (p:ℝ)^j.val
  | _ => 0

private def pairCost0 {s : ℕ} (a : PairVar × Fin s) : ℝ :=
  match a with
  | (.g, j) => if j.val = 0 then 1 else 0
  | _ => 0

omit [NeZero s] in
private theorem pairCost0_nonneg (a : PairVar × Fin s) : 0 ≤ pairCost0 a := by
  rcases a with ⟨i,j⟩
  cases i <;> simp only [pairCost0] <;> positivity

private def pairShear (p : ℕ) {s : ℕ} (a : PairVar × Fin s) : ℕ :=
  match a with
  | (.d0, j) | (.d1, j) => s * p^j.val
  | _ => 0

private def pairPack {A : Type*} (G Z Y Δ₀ Δ₁ : A) : PairVar → A
  | .g => G | .z => Z | .y => Y | .d0 => Δ₀ | .d1 => Δ₁

private theorem formal_pair_translation {b : ℝ} {f : WP (Fin 2) s K}
    (hf : WPairLow p b f) :
    Low (pairCost p) b (waeval (p := p)
      ![wx (R := K) PairVar.g * wx PairVar.z + wx PairVar.d0,
        wx PairVar.g * wx PairVar.y + wx PairVar.d1] f) := by
  let S := Shear.send (R := K) (PairVar.g, (0 : Fin s)) (pairShear p)
  apply low_of_shear (b := (PairVar.g, (0 : Fin s))) (r := pairShear p) (v := pairCost0)
  · rintro ⟨i,j⟩
    cases i <;> simp [pairCost, pairCost0, pairShear]
  change Low pairCost0 b (S (waeval (p := p)
    ![wx (R := K) PairVar.g * wx PairVar.z + wx PairVar.d0,
      wx PairVar.g * wx PairVar.y + wx PairVar.d1] f))
  have hfixed (i : PairVar) (hi : ∀ j : Fin s, pairShear p (i,j) = 0) :
      W.map S (wx (p := p) i) = wx i := by
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (i,j)) = _ from Shear.send_X _ _ _]
    simp [hi]
  have hscaled (i : PairVar) (hi : ∀ j : Fin s, pairShear p (i,j) = s*p^j.val) :
      W.map S (wx (p := p) i) =
        W.teich (W.base (wx (p := p) (s := s) (R := K) PairVar.g)) ^ s * wx i := by
    rw [← map_pow]
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (i,j)) = _ from Shear.send_X _ _ _,
      W.slot_teich_mul, ← pow_mul]
    simp [hi, base_wx, slot_wx]
  obtain ⟨U,hU⟩ := dvd_teich_power (e := 1) (k := s)
    (wx (p := p) (s := s) (R := K) PairVar.g) (by omega)
  rw [pow_one] at hU
  rw [algHom_binary, map_add, map_add, map_mul, map_mul,
    hfixed .g (fun _ => rfl), hfixed .z (fun _ => rfl), hfixed .y (fun _ => rfl),
    hscaled .d0 (fun _ => rfl), hscaled .d1 (fun _ => rfl), hU]
  simp only [mul_assoc, ← mul_add]
  apply hf _ pairCost0_nonneg _ _ _
  rw [base_wx]
  exact Low.X (by simp [pairCost0])

/-- Both arguments may be perturbed independently by Witt vectors of
small-weight order at least (s) per normalized slot. -/
theorem WPairLow.translation {b : ℝ} {f : WP (Fin 2) s K}
    (hf : WPairLow p b f) {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G Z Y Δ₀ Δ₁ : W p s (MvPolynomial σ K)) (hG : Low w 1 (W.base G))
    (hΔ₀ : WLow w (s:ℝ) Δ₀) (hΔ₁ : WLow w (s:ℝ) Δ₁) :
    Low w b (waeval ![G*Z+Δ₀,G*Y+Δ₁] f) := by
  have h : Low w b (waeval (pairPack G Z Y Δ₀ Δ₁)
    (waeval (p := p) ![wx (R := K) (s := s) PairVar.g * wx PairVar.z + wx PairVar.d0,
      wx PairVar.g * wx PairVar.y + wx PairVar.d1] f)) := by
    apply Low.aeval (formal_pair_translation (p := p) (f := f) hf)
    rintro ⟨i,j⟩
    cases i with
    | g =>
      change Low w (if j.val = 0 then 1 else 0) (G.slot j)
      by_cases hj : j = 0
      · subst j
        simpa [W.base_apply] using hG
      · have hj' : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
        simpa [hj'] using (Low.any hw : Low w 0 (G.slot j))
    | z => exact Low.any hw
    | y => exact Low.any hw
    | d0 => exact hΔ₀ j
    | d1 => exact hΔ₁ j
  simpa only [algHom_binary, map_add, map_mul, map_waeval_wx, pairPack] using h

end Singmaster
