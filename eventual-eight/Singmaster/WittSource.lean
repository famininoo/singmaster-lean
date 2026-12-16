import Singmaster.WittPairDeriv
import Singmaster.SlotParameters
import Singmaster.WittProjection

/-!
# The growing-degree source and its differentiated common-factor condition

We fix δ = 1/100, C = 4. Write b₀ = 200q and P = p^(s-1).
The explicit surplus sP after differentiation pays for one more Taylor expansion.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

theorem WBox.shift {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime]
    {d : ℝ} {m : σ → ℕ} {f : WP σ s K} (hf : WBox p m d f) (z : σ → W p s K) :
    WBox p m d (Witt.shift z f) :=
  ⟨hf.en.shift_energy z,fun i => (hf.axis i).shift_scaled (fun _ => by split <;> norm_num) z⟩

variable {K : Type*} [Field K] {p s q : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {m : Fin 2 → ℕ} {f : WP (Fin 2) s K}

def slotOrder (p s q : ℕ) := (200*q+s)*p^(s-1)
def slotFactor (s q : ℕ) := 1600*s*q

structure WittSource (p : ℕ) [Fact p.Prime] (m : Fin 2 → ℕ)
    (q : ℕ) (f : WP (Fin 2) s K) : Prop where
  ne : f ≠ 0
  en : Deg (energy p) (slotFactor s q * (p:ℝ)^(s-1)) f
  axis : ∀ i, Deg (wAxis p i) (2*q*(p:ℝ)^(s-1) * m i) f
  order : ∀ a : Count.Exps s, weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1) →
    ∀ u : Fin 2 → ℕ, (∀ i, u i < 5*m i) →
      WPairLow p (slotOrder p s q : ℝ)
        (shift (fun i => (u i : W p s K)) (invDeriv p a f))

theorem exists_witt_source (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : 2 ≤ s) (hq : 0 < q) (hm : ∀ i, 1200 ≤ m i)
    (hsq : s*(4*s+1) ≤ 200*q) (hsq' : s^2 ≤ 200*q)
    (hscale : 120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2) :
    ∃ f : WP (Fin 2) s K, WittSource p m q f := by
  let J := Fin (5*m 0) × Fin (5*m 1)
  let z : J → Fin 2 → W p s K := fun j => ![(j.1.val:W p s K), (j.2.val:W p s K)]
  have hJ : Fintype.card J ≤ 25*m 0*m 1 := by
    simp only [J,Fintype.card_prod,Fintype.card_fin]
    apply le_of_eq
    ring
  obtain ⟨f,hne,he,hx,hy,hwin⟩ :=
    exists_slot_source_parameters z hs hq (hm 0) (hm 1) hsq hsq' hJ hscale
  refine ⟨f,hne,?_,?_,?_⟩
  · simpa only [slotFactor,Nat.cast_mul,Nat.cast_pow] using he
  · refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
    · rw [wAxis_zero_eq_xWt]
      convert hx using 1
      push_cast; ring
    · rw [wAxis_one_eq_yWt]
      convert hy using 1
      push_cast; ring
  · intro a ha u hu
    let j : J := (⟨u 0,hu 0⟩,⟨u 1,hu 1⟩)
    have hz : (fun i => (u i : W p s K)) = z j :=
      funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
    rw [hz,shift_invDeriv]
    have h0 : WPairLow p (slotParameterA p s q : ℝ) (shift (z j) f) :=
      (wPairLow_iff_window _ _).mpr (wPairLow_of_low_xBase_wChart (hwin j))
    apply WPairLow.mono (WPairLow.inv h0 a)
    unfold slotOrder slotParameterA
    push_cast
    have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg s)
    linarith

omit [CharP K p] in
theorem WittSource.box (hf : WittSource p m q f) :
    WBox p m (slotFactor s q * (p:ℝ)^(s-1)) f := by
  refine ⟨hf.en,fun i => (hf.axis i).mono ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : 0 < s := NeZero.pos _
  unfold slotFactor
  exact_mod_cast Nat.mul_le_mul_right q (show 2 ≤ 1600*s by omega)

omit [CharP K p] in
theorem WittSource.translated (hf : WittSource p m q f) (a : Count.Exps s)
    (ha : weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1)) (u : Fin 2 → ℕ) (hu : ∀ i, u i ≤ 4*m i)
    (j : Fin 2 → ℕ) (hj : ∀ i, j i < m i) :
    WPairLow p (slotOrder p s q : ℝ)
      (shift (fun i => (j i : W p s K))
        (shift (fun i => (u i : W p s K)) (invDeriv p a f))) := by
  rw [shift_shift]
  have h : (fun i => (u i : W p s K)) + (fun i => (j i : W p s K)) =
      (fun i => ((u i+j i:ℕ):W p s K)) := funext (fun i => (Nat.cast_add _ _).symm)
  rw [h]
  apply hf.order a ha (fun i => u i+j i)
  intro i
  specialize hu i; specialize hj i
  omega

end Singmaster
