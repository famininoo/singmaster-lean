import Growing07.Price.Network
import Growing07.Price.Interpolation
import Growing07.Price.Recovery

/-! # Common-support interpolation applied to the integral auxiliary stack -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real MvPolynomial
open scoped Classical

variable {K α D E δ A B X σ R I₁ I₂ I₃ I₄ H₀ : Type} [Field K] [CommRing R]

/-- The shared-variable four-factor product. The last polynomial may
already include the subtraction of the second probe. -/
def corners (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (v₄ : I₄ → MvPolynomial σ R)
    (r : I₁ × I₂ × I₃ × I₄) :=
  v₁ r.1 * (v₂ r.2.1 * (v₃ r.2.2.1 * v₄ r.2.2.2))

lemma corners_pure {S : Type} (a b c d : S) (u : R →+* K) (z : σ → K)
    (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (v₄ : I₄ → MvPolynomial σ R) :
    (maskL a b c d I₁ I₂ I₃ I₄).Pure (fun r =>
      eval z (MvPolynomial.map u (corners v₁ v₂ v₃ v₄ r))) := by
  have pure {Y : Type} (e : S) (v : Y → MvPolynomial σ R) :
      (Layout.atom e Y).Pure (fun i => eval z (MvPolynomial.map u (v i))) :=
    Layout.At.pure (s := e) (fun i j h => congrArg (fun y => eval z (MvPolynomial.map u (v y))) (h rfl))
  exact ((pure a v₁).tmul ((pure b v₂).tmul ((pure c v₃).tmul (pure d v₄)))).congr
    (fun x => by simp only [tmul_apply,corners,map_mul])

def maskJet (z : A → σ → R) (ord : H₀ → σ →₀ ℕ)
    (f : D → α) (g : E → δ) (B : A → Matrix E D R)
    (F : X → MvPolynomial σ R) : A × H₀ → (α × D × E × δ) × X → R :=
  jet z ord (fun i x => maskCarrier f g (B i) x.1) (fun x => F x.2)

def extendZero {V : Type} [Zero V] (F : A → V) : Tag A B → V
  | some (.inl i) => F i
  | _ => 0

lemma maskL_supp {S : Type} {a b c d : S} {s : Set S}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (α D E δ : Type) : (maskL a b c d α D E δ).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
    ((Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb))
      ((Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hc))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hd)))))))

abbrev cornerL (l G t : ℝ) (I₁ I₂ I₃ I₄ : Type) :=
  maskL (coords l G t .L) (coords l G t .L') (coords l G t .T') (coords l G t .T)
    I₁ I₂ I₃ I₄

lemma cornerL_supp (l G t : ℝ) (I₁ I₂ I₃ I₄ : Type) :
    (cornerL l G t I₁ I₂ I₃ I₄).supp ⊆ ↑(rect l G t) := by
  apply maskL_supp <;> simp [coords,rect]

variable [Finite α] [Finite D] [Finite E] [Finite δ] [Finite A] [Finite X]
  [Nonempty α] [Nonempty D] [Nonempty δ] [Finite H₀] [Infinite K]

/-- The logarithmic support cardinality may be estimated *before*
specializing at the nodes, with coefficients in the original base ring. -/
theorem cheapU_jet (P : PlanePrice (trivAV K)) (u : R →+* K)
    {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    {L : Layout Plane X} (hL : L.supp ⊆ ↑(rect l G t)) (f : D → α) (g : E → δ)
    (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (B : A → Matrix E D R)
    (F : X → MvPolynomial σ R) (B' : Type) [Finite B']
    (hv : ∀ y : σ → K, L.Pure (fun r => eval y (MvPolynomial.map u (F r))))
    (S : Finset (σ →₀ ℕ)) (hS : ∀ r, (F r).support ⊆ S)
    {d n : ℝ} (hd : log S.card ≤ d + n) :
    P.val (stackL ((carry l G t α D E δ).prod L) (coords l G t .M) (A × H₀) B')
      (u ∘ stack (maskJet z ord f g B F) (0 : B' → (α × D × E × δ) × X → R)) ≤
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
      (l + G + t) * d + (l + G + t) * n) := by
  obtain ⟨J,hJ,node,c,hcard,he⟩ := interpolation K S
  have hj : log (Fintype.card J) ≤ d + n := by
    by_cases h0 : Fintype.card J = 0
    · simpa [h0] using (log_natCast_nonneg S.card).trans hd
    exact (log_le_log (by positivity) (by exact_mod_cast hcard)).trans hd
  let V (j : J) (r : X) := eval (node j) (MvPolynomial.map u (F r))
  let w (i : A × H₀) := (B i.1).map u
  let Q (i : A × H₀) (r : X) := u ((translate (z i.1) (F r)).coeff (ord i.2))
  let C' (i : A × H₀) := c (u ∘ z i.1) (ord i.2)
  have hi (i : Tag (A × H₀) B') (r : X) : extendZero Q i r =
    ∑ j, extendZero C' i j * V j r := by
    rcases i with _| (i|k)
    · simp [extendZero]
    · simp only [extendZero,Q,←coeff_map,map_translate,C',V]
      exact he _ _ _ ((support_map_subset ..).trans (hS r))
    · simp [extendZero]
  have h := cheapU P hl hG ht hL f g (extendZero (B := B') w)
    (extendZero Q) _ V (fun j => hv (node j)) hi hj
  have hEq : (u ∘ stack (maskJet z ord f g B F) (0 : B' → (α × D × E × δ) × X → R)) =
      (fun (i,x,r) => maskCarrier f g (extendZero (B := B') w i) x * extendZero Q i r) := by
    funext ⟨i,x,r⟩
    rcases i with _| (i|k) <;> simp [extendZero,w,Q,stack,maskJet,jet]
  rw [hEq]
  exact h

end Singmaster.Growing.Price
