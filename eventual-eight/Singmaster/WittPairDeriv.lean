import Singmaster.WittPairShear
import Singmaster.SlotWindow
import OAI.NumberTheory.ABC.Witt.WeightsCoeffL

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {b c : ℝ} {f g : WP (Fin 2) s K} {A : ℕ}

/-- Coefficient extraction in independent increments over a polynomial ring. -/
theorem waeval_invDeriv_coeffL {σ τ : Type*} (a : σ × Fin s →₀ ℕ) (F : WP σ s K)
    (x : σ → W p s (MvPolynomial τ K)) :
    waeval x (invDeriv p a F) = coeffL a (waeval (p := p)
      (fun i => W.map (rename Sum.inr) (x i) +
        W.map (rename (Sum.inl : σ × Fin s → σ × Fin s ⊕ τ)) (wx i)) F) := by
  change aeval (fun i : σ × Fin s => (x i.1).slot i.2) (coeffL a (coadd p F)) = _
  rw [aeval_coeffL, coadd, algHom_waeval]
  congr 1
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> ext j <;> simp

variable [NeZero s]

theorem WPairLow.mono (hf : WPairLow p b f) (h : c ≤ b) : WPairLow p c f :=
  fun w hw G Z Y hG => (hf w hw G Z Y hG).mono h

theorem WPairLow.add (hf : WPairLow p b f) (hg : WPairLow p b g) : WPairLow p b (f+g) := by
  intro σ w hw G Z Y hG
  rw [map_add]
  exact (hf w hw G Z Y hG).add (hg w hw G Z Y hG)

theorem WPairLow.sub (hf : WPairLow p b f) (hg : WPairLow p b g) : WPairLow p b (f-g) := by
  intro σ w hw G Z Y hG
  rw [map_sub]
  exact (hf w hw G Z Y hG).sub (hg w hw G Z Y hG)

theorem WPairLow.inv [CharP K p] (hf : WPairLow p b f) (a : Count.Exps s) :
    WPairLow p (b - s * weight (wt p) a) (invDeriv p a f) := by
  intro σ w hw G Z Y hG
  let V : Count.Slot s ⊕ σ → ℝ := Sum.elim ((s:ℝ) • wt p) w
  let r := rename (R := K) (Sum.inr : σ → Count.Slot s ⊕ σ)
  let l := rename (R := K) (Sum.inl : Count.Slot s → Count.Slot s ⊕ σ)
  have hV : ∀ i, 0 ≤ V i := by
    rintro (j|i)
    · exact mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _)
    · exact hw _
  have hG' : Low V 1 (W.base (W.map r G)) := by
    rw [W.base_map]
    exact hG.rename (fun _ => le_rfl)
  have hΔ (i : Fin 2) : WLow V (s:ℝ) (W.map l (wx (p := p) i)) := by
    intro j
    rw [W.slot_map, slot_wx]
    unfold l
    rw [rename_X]
    apply Low.X
    exact le_rfl
  have h := hf.translation hV (W.map r G) (W.map r Z) (W.map r Y)
    (W.map l (wx 0)) (W.map l (wx 1)) hG' (hΔ 0) (hΔ 1)
  rw [waeval_invDeriv_coeffL]
  have h' := h.coeffL a
  rw [Witt.weight_smul] at h'
  have hx : (fun i => W.map r ((![G*Z,G*Y] : Fin 2 → W p s (MvPolynomial σ K)) i) +
      W.map l (wx (p := p) i)) =
      ![W.map r G * W.map r Z + W.map l (wx 0), W.map r G * W.map r Y + W.map l (wx 1)] := by
    funext i
    fin_cases i <;> simp
  change Low w _ (coeffL a (waeval (fun i => W.map r ((![G*Z,G*Y] :
    Fin 2 → W p s (MvPolynomial σ K)) i) + W.map l (wx (p := p) i)) f))
  rw [hx]
  exact h'


/-- The discarded base window automatically has both-factor order A. -/
theorem wPairLow_high_window (p : ℕ) [Fact p.Prime] (A : ℕ) (f : WP (Fin 2) s K) :
    WPairLow p (A:ℝ) (f - keep (slotWindow s A) f) := by
  let v : Count.Slot s → ℝ := fun j => if j.2 = 0 then 1 else 0
  have h : Low v (A:ℝ) (f - keep (slotWindow s A) f) := by
    intro a ha
    have hn := onSupp_sub_keep (slotWindow s A) f a ha
    unfold slotWindow at hn
    change (A:ℝ) ≤ weight v a
    have hterm (i : Fin 2) : (a (i,0):ℝ) ≤ weight v a := by
      have hv : ∀ j, 0 ≤ v j := fun j => by unfold v; split <;> norm_num
      simpa only [v, ite_true, nsmul_eq_mul, mul_one] using Witt.nsmul_le_weight hv a (i,0)
    by_cases h0 : A ≤ a (0,0)
    · exact (Nat.cast_le.mpr h0).trans (hterm 0)
    · exact (Nat.cast_le.mpr (by omega : A ≤ a (1,0))).trans (hterm 1)
  intro σ w hw G Z Y hG
  apply h.aeval
  rintro ⟨i,j⟩
  by_cases hj : j=0
  · subst j
    change Low w 1 (W.base ((![G*Z,G*Y] : Fin 2 → W p s (MvPolynomial σ K)) i))
    fin_cases i
    · change Low w 1 (W.base (G*Z))
      rw [map_mul]
      exact hG.mul_right hw
    · change Low w 1 (W.base (G*Y))
      rw [map_mul]
      exact hG.mul_right hw
  · dsimp only [v]; rw [ite_eq_right hj]; exact Low.any hw

theorem wPairLow_iff_window (A : ℕ) (f : WP (Fin 2) s K) :
    WPairLow p (A:ℝ) f ↔ WPairLow p (A:ℝ) (keep (slotWindow s A) f) := by
  constructor
  · intro h
    have hh : WPairLow p (A:ℝ) (f-(f-keep (slotWindow s A) f)) :=
      WPairLow.sub h (wPairLow_high_window p A f)
    rw [sub_sub_cancel] at hh
    exact @hh
  · intro h
    have hh : WPairLow p (A:ℝ) (f-keep (slotWindow s A) f + keep (slotWindow s A) f) :=
      WPairLow.add (wPairLow_high_window p A f) h
    rw [sub_add_cancel] at hh
    exact @hh

end Singmaster
