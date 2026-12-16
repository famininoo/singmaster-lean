import Growing07.WittRoute
import Singmaster.WittNormalize
import Singmaster.OrdSelectors
import Singmaster.WittPairing

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {σ ι α β : Type} {K : Type*} [Field K]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {h : MvPolynomial σ K} {D wd : ℝ}
variable {v : ι → σ → ℝ} {t₁ t₂ : ι → ℝ}
variable {S : Set (σ → W p s K)} {z : α → σ → W p s K}
variable {m : σ →₀ ℕ} {a : α}
variable {U : Fin 2 → Finset K} {j : Fin 2 → σ}
variable {T₁ T₂ : Finset (σ →₀ ℕ)}
/-- The ordinary cost of two independent selectors. -/
def wSelectCost (U : Fin 2 → Finset K) (j : Fin 2 → σ)
    (J : ℕ) (w : σ → ℝ) : ℝ :=
  (U 0).card*(J+1:ℕ)*w (j 0)+(U 1).card*(J+1:ℕ)*w (j 1)

/-- A bounded pair of ordinary-variable polynomials with the prescribed
diagonal response at one true column. -/
def WRow (S : Set (σ → W p s K)) (z : α → σ → W p s K)
    (h : MvPolynomial σ K) (D wd : ℝ) (J : ℕ)
    (v : ι → σ → ℝ) (t₁ t₂ : ι → ℝ) (a : α) (m : σ →₀ ℕ) : Prop :=
  ∃ A B : Mixed σ s K,
    WittDeg p wd A ∧ WittDeg p wd B ∧
    (∀ i, Deg (v i) (t₁ i) A) ∧ (∀ i, Deg (v i) (t₂ i) B) ∧
    (∀ b : α, Rect (z b) D J (ordShift (center (z b)) A)
      (if b = a then monomial m 1 else 0)) ∧
    (∀ ζ ∈ S, Rect ζ D J (ordShift (center ζ) A)
      (ordShift (center ζ) (ordinary h * B)))

theorem WStack.row (H : WStack S (z a) h D wd J v t₁ t₂)
    (hz : ∀ b, z b ∈ S)
    (hinj : Function.Injective (fun b i => center (z b) (j i)))
    (hU : ∀ b i, center (z b) (j i) ∈ U i)
    (hv : ∀ i r, 0 ≤ v i r) (hv' : ∀ i r, v i r ≤ 1) (hm : m.degree ≤ J) :
    WRow S z h D (wd+D) J v
      (fun i => t₁ i+J+wSelectCost U j J (v i))
      (fun i => t₂ i+J+wSelectCost U j J (v i)) a m := by
  obtain ⟨A,B,f,ha,hb,ha',hb',hf,hz'⟩ := H
  obtain ⟨V,hV,hV',hnorm⟩ := exists_witt_normalization f (z a) D J (center (z a)) hf m hm
  obtain ⟨Q,hQ,hselect⟩ :=
    exists_ord_two_axis_selector (fun b => center (z b)) j hinj U hU a J
  refine ⟨A*V*ordinary Q,B*V*ordinary Q,?_,?_,?_,?_,?_,?_⟩
  · simpa only [add_zero] using (ha.mul hV).mul (WittDeg.ordinary Q)
  · simpa only [add_zero] using (hb.mul hV).mul (WittDeg.ordinary Q)
  · exact fun i => ((ha' i).mul (hV' _ (hv i) (hv' i))).mul (wDeg_ordinary (hQ _ (hv i)))
  · exact fun i => ((hb' i).mul (hV' _ (hv i) (hv' i))).mul (wDeg_ordinary (hQ _ (hv i)))
  · intro b
    rw [map_mul,map_mul]
    have hsel := (hselect b).rect_ordinary (z b) D
    have hh := ((hz' _ (hz b)).1.mul_right (ordShift (center (z b)) V)).mul hsel
    by_cases hba : b = a
    · subst b
      simp only [ite_true,map_one,mul_one] at hh ⊢
      exact hh.trans hnorm
    · simp only [hba,ite_false,map_zero,mul_zero] at hh ⊢
      exact hh
  · intro ζ hζ
    obtain ⟨h₁,h₂⟩ := hz' ζ hζ
    rw [← mul_assoc (ordinary h),← mul_assoc (ordinary h),map_mul,map_mul,map_mul,map_mul]
    exact ((h₁.trans h₂.symm).mul_right _).mul_right _

end Singmaster.Growing
