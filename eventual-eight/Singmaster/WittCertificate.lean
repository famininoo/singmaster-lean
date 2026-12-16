import Singmaster.WittGlobal

/-!
# The two-variable Witt certificate at growing degrees (manuscript §A.3)

Here δ = 1/100, C = 4, b₀ = 200q. These are the parameters used downstream.
Unlike a pointwise interpolation assertion, `JetFactor` supplies the same
bounded quotient for *every* center satisfying the two Witt equations.
The elimination identity is polynomial, not just equality on the centers.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

variable {n : Fin 2 → ℕ} {x y : Fin 2 → σ}

/-- The fixed parameters may be chosen before the side lengths and the characteristic. -/
structure WittScale (s q : ℕ) : Prop where
  hs : 2 ≤ s
  hq : 0 < q
  tax : s*(4*s+1) ≤ 200*q
  energy : s^2 ≤ 200*q
  scale : 120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2

theorem exists_witt_scale : ∃ s q₀, ∀ q : ℕ, q₀ ≤ q → WittScale s q := by
  obtain ⟨s,hs,hscale⟩ := exists_slot_scale
  refine ⟨s,s*(4*s+1)+s^2+1,fun q hq => ⟨hs,?_,?_,?_,hscale⟩⟩ <;> omega

def wWindowCost (s q : ℕ) : ℕ := slotFactor s q + 2*(200*q+s)
def wQuotCost (s q : ℕ) : ℕ := slotFactor s q + (6*s+3)*wWindowCost s q
def wElimCost (s q : ℕ) : ℕ := elimCost 2 (s-1) (slotFactor s q)

variable {q : ℕ}

/-- The local divisibility part, with the weight and all degree bounds made explicit. -/
theorem WittSource.quotient
    (hf : WittSource p n q f)
    (hi : 1 ≤ m i) (hx : Function.Injective x) (hn : ∀ j, 0 < n j)
    (hnp : ∀ j, n j ≤ p) (hm : ∀ j, n j ≤ m (x j)) (hy : ∀ j, 1 ≤ m (y j))
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1))
    (u : Fin 2 → ℕ) (hu : ∀ j, u j ≤ 4*n j) :
    JetFactor (wCenters p s K x i y n) m i (200*q*p^(s-1)) ((p:ℝ)^(s-1)/2)
      (wQuotCost s q * (p:ℝ)^(s-1))
      (waeval (p := p) (fun j => wx (x j))
        (shift (fun j => (u j : W p s K)) (invDeriv p a f))) := by
  let N := wWindowCost s q * p^(s-1)
  have hb : 200*q*p^(s-1) ≤ slotOrder p s q := Nat.mul_le_mul_right _ (by omega)
  have hp : p^(s-1) ∣ slotOrder p s q := dvd_mul_left _ _
  have h1 : ((200*q*p^(s-1):ℕ):ℝ)+s*((p:ℝ)^(s-1)/2) ≤ (slotOrder p s q : ℝ) := by
    unfold slotOrder
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (pow_nonneg (Nat.cast_nonneg p) (s-1))]
  have h2 : slotFactor s q * (p:ℝ)^(s-1) + 2*(slotOrder p s q:ℝ) ≤ (N:ℝ) := by
    unfold N wWindowCost slotOrder
    push_cast
    apply le_of_eq
    ring
  have hglobal := jetFactor_global hb hp h1 (by positivity) h2 hi hx hn hnp hm hy
    ((hf.box.inv a).shift (fun j => (u j : W p s K))) (hf.translated a ha u hu)
  refine hglobal.mono ?_ le_rfl
  unfold N wQuotCost
  push_cast
  apply le_of_eq
  ring

/-- A simultaneous source, explicit polynomial elimination, and all-center
jet quotient. The threshold `wElimCost` depends only on the fixed parameters. -/
theorem witt_certificate (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (h : WittScale s q) (hn : ∀ j, 1200 ≤ n j)
    (hnp : ∀ j, n j ≤ p) (hp : wElimCost s q < p) :
    ∃ (f : WP (Fin 2) s K) (B : MvPolynomial (Fin 2) K)
      (R : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K),
      f ≠ 0 ∧ Deg (energy p) (slotFactor s q * (p:ℝ)^(s-1)) f ∧
      (∀ j, Deg (wAxis p j) (2*q*(p:ℝ)^(s-1)*n j) f) ∧
      B ≠ 0 ∧ (∀ j, B.degreeOf j ≤ wElimCost s q*n j) ∧
      (∀ a, WBox p n (wElimCost s q*(p:ℝ)^(s-1)) (R a)) ∧
      (aeval (fun j => ((X (j,(0:Fin s))) : WP (Fin 2) s K)^(p^(s-1))) B =
        ∑ a ∈ invSupport p f with Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1),
          R a * invDeriv p a f) ∧
      ∀ {τ : Type} [DecidableEq τ] {M : τ → ℕ} {g : τ} {X' Y : Fin 2 → τ},
        1 ≤ M g → Function.Injective X' → (∀ j, n j ≤ M (X' j)) → (∀ j, 1 ≤ M (Y j)) →
        ∀ a : Fin 2 × Fin s →₀ ℕ, Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1) →
        ∀ u : Fin 2 → ℕ, (∀ j, u j ≤ 4*n j) →
        JetFactor (wCenters p s K X' g Y n) M g (200*q*p^(s-1)) ((p:ℝ)^(s-1)/2)
          (wQuotCost s q * (p:ℝ)^(s-1))
          (waeval (p := p) (fun j => wx (X' j))
            (shift (fun j => (u j : W p s K)) (invDeriv p a f))) := by
  obtain ⟨f,hf⟩ := exists_witt_source K p h.hs h.hq hn h.tax h.energy h.scale
  obtain ⟨B,R,hB,hd,hR,heq⟩ := witt_projection (a := slotFactor s q) hp hf.ne hf.box
  refine ⟨f,B,R,hf.ne,hf.en,hf.axis,hB,hd,hR,heq,?_⟩
  intro τ _ M g X' Y hg hx hm hy a ha u hu
  exact hf.quotient hg hx (fun j => lt_of_lt_of_le (by decide) (hn j)) hnp hm hy a ha u hu

end Singmaster
