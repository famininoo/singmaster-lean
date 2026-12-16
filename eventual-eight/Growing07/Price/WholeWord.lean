import Growing07.Price.Budget

/-! # From arithmetic assumptions to every marked word -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real MvPolynomial

variable {K X A B σ H₀ : Type} [Field K] [NumberField K] [Finite X]

/-- A single collection of bounds reused at the two largest word lengths.
U and C are the characteristic-zero images of the integral tensors. -/
def Words (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (m₀ : ℕ) (Lc : ℝ) (U C : X → K) : Prop :=
  U ≠ 0 ∧ ∀ m : ℕ, 0 < m → m ≤ m₀ →
    H.val (wave L M m) (markedTensor m U C) ≤ ↑(m * H.real L U + Lc)

omit [NumberField K] [Finite X] in
lemma castRows_sub (u d : A → X → 𝓞 K) : castRows (u - d) = castRows u - castRows d := by
  funext i x
  rfl

omit [NumberField K] [Finite X] in
lemma cast_stack_aux (u : A → X → 𝓞 K) :
    algebraMap (𝓞 K) K ∘ stack u (0 : B → X → 𝓞 K) =
    stack (castRows u) (0 : B → X → K) := by
  funext y
  rcases y with ⟨_|(i|j),x⟩ <;> rfl

omit [NumberField K] [Finite X] in
lemma cast_stack_true (c : B → X → 𝓞 K) :
    algebraMap (𝓞 K) K ∘ stack (0 : A → X → 𝓞 K) c =
    stack (0 : A → X → K) (castRows c) := by
  funext y
  rcases y with ⟨_|(i|j),x⟩ <;> rfl

variable [Fintype A] [Finite B] [Finite H₀]
  {L : Layout Plane X} {M : Plane} {H : ColdPrice K}

/-- The only local input is congruence of centres and transported entries.
The only global inputs are infinite-place maxima, the divisor of the second
block and the displayed scalar budget. -/
theorem Coherent.taylor_words (hH : Coherent H) {P : Finset Nat.Primes}
    {s : Finset Plane} {Z TH Ξ ζ C α β : ℝ} {J q n m₀ N : ℕ}
    (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (ord : H₀ → σ →₀ ℕ) (hn : ∀ h, n ≤ q * (J + 1 - (ord h).degree))
    (z : A → σ → 𝓞 K) (x₀ : B → σ → 𝓞 K)
    (U : A → X → 𝓞 K) (V : B → X → 𝓞 K)
    (F G : X → MvPolynomial σ (𝓞 K))
    (hL : L.supp ⊆ s) (hM : M ∈ s)
    (b : Budget (Flat.width s) Z TH Ξ ζ C α β (log N)
      (log (Nat.card (Tag (A × ↥S) (B × H₀) × X))) m₀ P.card)
    (hd : jet x₀ ord V (F-G) ≠ 0)
    (hu : ∀ v : InfinitePlace K, ∀ i x, v (castRows
      (jet z (fun h : ↥S => h.val) U (F-G)) i x) ≤ exp α)
    (hv : ∀ v : InfinitePlace K, ∀ j x, v (castRows (jet x₀ ord V (F-G)) j x) ≤ exp (C*TH))
    (hc : ∀ v : InfinitePlace K, ∀ j x, v (castRows (jet x₀ ord V F) j x) ≤ exp β)
    (hnz : N ≠ 0) (he : ∀ j x, ∃ d : 𝓞 K, castRows (jet x₀ ord V G) j x = (N : K) * d)
    (hplaces : ∀ v : FinPlace K, v.resPrime ∈ P →
      exp (-410*Z) * TH / 2 ≤ n * log v.resPrime.val ∧ ∀ a : B, ∃ i : A, ∃ c : 𝓞 K,
        (∀ j, x₀ a j - z i j ∈ (v.asIdeal ^ v.e)^q) ∧
        (∀ x, V a x - U i x * c ∈ (v.asIdeal ^ v.e)^n)) :
    Words H M (stackL L M (A × ↥S) (B × H₀)) m₀ (1+300*(Flat.width s + 1)/(ζ/2))
      (algebraMap (𝓞 K) K ∘ stack (jet z (fun h : ↥S => h.val) U (F-G)) 0)
      (algebraMap (𝓞 K) K ∘ stack 0 (jet x₀ ord V F)) := by
  have hz := b.ht
  have hgap := b.localGap (b.arch (castRows_ne hd) hu hv)
  obtain ⟨h₁,h₂⟩ := hH.cheap_taylor S hS ord hn z x₀ U V (F-G)
    (by exact_mod_cast b.hm) (by positivity) hL hM b.hw hgap hd hplaces
  rw [cast_stack_aux,cast_stack_true]
  refine ⟨h₁, ?_⟩
  obtain ⟨x,_⟩ := Function.ne_iff.mp h₁
  let : Nonempty (Tag (A × ↥S) (B × H₀) × X) := ⟨x⟩
  rw [← jet_sub x₀ ord V,castRows_sub] at h₂
  intro m hm hm'
  exact hH.word_of_divisible hm' hL hM (half_pos b.hz) (by linarith only [b.hz']) b.hΞ
    (b.wordSize hm hm') b.hα b.hβ (fun i y => (jet z (fun h : ↥S => h.val) U (F-G) i y).property)
    (fun j y => (jet x₀ ord V F j y).property) hu hc hnz he
    (by linarith only [b.havg,b.hΞ]) h₂

end Singmaster.Growing.Price
