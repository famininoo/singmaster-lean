import Growing07.Price.Word
import Growing07.Price.Taylor

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open MvPolynomial Real

variable {X A B σ R H₀ : Type} [CommRing R]

/-- The weighted Hasse stack of an arbitrary polynomial tensor. Use a
single coefficient of the product for the four ordinary corners.
The `w` factor is the *whole* masked transport, independent of order. -/
def jet (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (w : A → X → R)
    (F : X → MvPolynomial σ R) (i : A × H₀) (x : X) : R :=
  w i.1 x * (translate (z i.1) (F x)).coeff (ord i.2)

lemma jet_sub (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (w : A → X → R)
    (F G : X → MvPolynomial σ R) :
    jet z ord w F - jet z ord w G = jet z ord w (F - G) := by
  funext i x
  simp [jet,mul_sub]

lemma jet_map {R' : Type} [CommRing R'] (f : R →+* R')
    (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (w : A → X → R)
    (F : X → MvPolynomial σ R) (i : A × H₀) (x : X) :
    f (jet z ord w F i x) =
      jet (fun j u => f (z j u)) ord (fun j y => f (w j y))
        (fun y => MvPolynomial.map f (F y)) i x := by
  simp only [jet,map_mul,← coeff_map,map_translate]
  rfl

variable {K : Type} [Field K] [NumberField K]

/-- Extension of an integral family of rows. -/
def castRows (t : A → X → 𝓞 K) : A → X → K := fun i x => (t i x : K)

omit [NumberField K] in
lemma castRows_ne {t : A → X → 𝓞 K} (ht : t ≠ 0) : castRows t ≠ 0 := by
  intro h
  apply ht
  funext i x
  exact Subtype.ext (congrFun (congrFun h i) x)

omit [NumberField K] in
lemma int_stack (u : A → X → 𝓞 K) (d : B → X → 𝓞 K) :
    ∀ x, IsIntegral ℤ (stack (castRows u) (castRows d) x) := by
  rintro ⟨_|(i|j),x⟩
  · exact isIntegral_zero
  · exact (u i x).property
  · exact (d j x).property

variable [Finite X] [Fintype A] [Finite B] [Finite H₀]
  {L : Layout Plane X} {M : Plane} {H : ColdPrice K}

/-- Local recovery by true Taylor translation. The arithmetic assumptions
concern only the individual centres and transported matrices; neither the
Taylor coefficients nor the restricted prices enter as hypotheses. -/
theorem Coherent.cheap_taylor (hH : Coherent H) {P : Finset Nat.Primes}
    {s : Finset Plane} {m a : ℝ} {J q n : ℕ}
    (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (ord : H₀ → σ →₀ ℕ) (hn : ∀ h, n ≤ q * (J + 1 - (ord h).degree))
    (z : A → σ → 𝓞 K) (x₀ : B → σ → 𝓞 K)
    (U : A → X → 𝓞 K) (V : B → X → 𝓞 K)
    (F : X → MvPolynomial σ (𝓞 K))
    (hm : 1 ≤ m) (ha : 0 < a)
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hw : 0 < Flat.width s)
    (hgap : 2 * m^2 * (2 * Flat.width s ^ 2 + 1) *
      Price.arch (stack (castRows (jet z (fun h : ↥S => h.val) U F))
        (castRows (jet x₀ ord V F))) < a * P.card)
    (hd : jet x₀ ord V F ≠ 0)
    (hplaces : ∀ v : FinPlace K, v.resPrime ∈ P →
      a ≤ n * log v.resPrime.val ∧ ∀ b : B, ∃ i : A, ∃ c : 𝓞 K,
        (∀ j, x₀ b j - z i j ∈ (v.asIdeal ^ v.e)^q) ∧
        (∀ x, V b x - U i x * c ∈ (v.asIdeal ^ v.e)^n)) :
    let W := stackL L M (A × ↥S) (B × H₀)
    let u := castRows (jet z (fun h : ↥S => h.val) U F)
    let d := castRows (jet x₀ ord V F)
    stack u (0 : (B × H₀) → X → K) ≠ 0 ∧
      m * (H.real W (stack u d) - H.real W (stack u 0)) < 1 := by
  classical
  refine hH.cheap_stack hm ha hL hM hw hgap (int_stack _ _) (castRows_ne hd) ?_
  intro v hv
  obtain ⟨hlog,h⟩ := hplaces v hv
  choose r c h₁ h₂ using h
  let g (b : B × H₀) (_ : X) := rowCoeff S z x₀ r c b.1 (ord b.2)
  refine ⟨fun b x i => (g b x i : K), fun _ _ _ _ _ => rfl, ?_⟩
  rintro ⟨b,hb⟩ x
  exact rows_error_of_mem (v := v) (n := n)
    (d := jet x₀ ord V F) (u := jet z (fun h : ↥S => h.val) U F)
    (g := g) (b,hb) x (weighted_mod (v.asIdeal ^ v.e) S hS z x₀ r c b
      (ord hb) (hn hb) (h₁ b) (fun i => U i x) (V b x) (h₂ b x) (F x)) hlog

end Singmaster.Growing.Price
