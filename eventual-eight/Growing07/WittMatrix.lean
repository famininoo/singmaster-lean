import Growing07.WittRow
import Singmaster.OrdRank
import Singmaster.OrdHermite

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
variable {b : α} {L : β → σ →₀ ℕ}

/-- A support may have several simultaneous rate constraints. -/
def Fits (T : Finset (σ →₀ ℕ)) (v : ι → σ → ℝ) (t : ι → ℝ) : Prop :=
  ∀ m, (∀ i, Finsupp.weight (v i) m ≤ t i) → m ∈ T

theorem Fits.subset {R : Type*} [CommSemiring R]
    (h : Fits T₁ v t₁) {f : MvPolynomial σ R}
    (hf : ∀ i, Deg (v i) (t₁ i) f) : f.support ⊆ T₁ :=
  fun m hm => h m (fun i => hf i m hm)

/-- The ordinary probes have disjoint row supports, also over the integers. -/
def firstProbe {R : Type*} [CommRing R] (T₁ T₂ : Finset (σ →₀ ℕ))
    (x : σ → R) (k : σ →₀ ℕ) : (↥T₁ ⊕ ↥T₂) → R :=
  Sum.elim (fun i => (translate x (monomial i.val 1)).coeff k) (fun _ => 0)

def secondProbe {R : Type*} [CommRing R] (T₁ T₂ : Finset (σ →₀ ℕ))
    (h : MvPolynomial σ R) (x : σ → R) (k : σ →₀ ℕ) : (↥T₁ ⊕ ↥T₂) → R :=
  Sum.elim (fun _ => 0) (fun i => (translate x (h * monomial i.val 1)).coeff k)

def wPairRow (T₁ T₂ : Finset (σ →₀ ℕ)) (A B : Mixed σ s K) :
    (↥T₁ ⊕ ↥T₂) → WP σ s K :=
  Sum.elim (fun i => A.coeff i.val) (fun i => B.coeff i.val)

omit [NeZero s] in
theorem firstProbe_pair (A B : Mixed σ s K)
    (hA : A.support ⊆ T₁) (x : σ → K) (k : σ →₀ ℕ) :
    ∑ r, wPairRow T₁ T₂ A B r * C (firstProbe T₁ T₂ x k r) =
      (ordShift x A).coeff k := by
  rw [Fintype.sum_sum_type]
  simpa only [wPairRow,firstProbe,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,
    Finset.sum_const_zero,add_zero,map_one,one_mul] using wPairing_coeff A 1 T₁ hA x k

omit [NeZero s] in
theorem secondProbe_pair (A B : Mixed σ s K)
    (hB : B.support ⊆ T₂) (x : σ → K) (k : σ →₀ ℕ) :
    ∑ r, wPairRow T₁ T₂ A B r * C (secondProbe T₁ T₂ h x k r) =
      (ordShift x (ordinary h*B)).coeff k := by
  rw [Fintype.sum_sum_type]
  simpa only [wPairRow,secondProbe,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,
    Finset.sum_const_zero,zero_add] using wPairing_coeff B h T₂ hB x k

/-- Through the same Witt radius, interpolate all selected columns at
their own centers and kill every difference column at every specified center. -/
def WMatrix (S : Set (σ → W p s K)) (z : α → σ → W p s K) (L : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (D wd : ℝ) (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)) : Prop :=
  ∃ G : Matrix (α×β) (↥T₁ ⊕ ↥T₂) (WP σ s K),
    (∀ i r, Deg (wt p) wd (G i r)) ∧
    (∀ i b : α×β, Jet (z b.1) D
      (∑ r, G i r * C (firstProbe T₁ T₂ (center (z b.1)) (L b.2) r))
      (if i = b then 1 else 0)) ∧
    (∀ ζ ∈ S, ∀ k : σ →₀ ℕ, k.degree ≤ J → ∀ i, Jet ζ D
      (∑ r, G i r * C (firstProbe T₁ T₂ (center ζ) k r))
      (∑ r, G i r * C (secondProbe T₁ T₂ h (center ζ) k r)))

theorem wMatrix_of_rows
    (h₁ : Fits T₁ v t₁) (h₂ : Fits T₂ v t₂)
    (hinj : Function.Injective L) (hl : ∀ i, (L i).degree ≤ J)
    (hr : ∀ i : α×β, WRow S z h D wd J v t₁ t₂ i.1 (L i.2)) :
    WMatrix S z L h D wd J T₁ T₂ := by
  unfold WRow at hr
  choose A B hA hB ha hb htrue heq using hr
  refine ⟨fun i => wPairRow T₁ T₂ (A i) (B i),?_,?_,?_⟩
  · rintro i (r|r)
    · exact hA i r.val
    · exact hB i r.val
  · rintro ⟨a,i⟩ ⟨b,r⟩
    rw [firstProbe_pair _ _ (h₁.subset (ha (a,i)))]
    refine (htrue (a,i) b (L r) (hl r)).trans (Jet.of_eq ?_)
    dsimp only
    by_cases hba : b = a
    · subst b
      simp [coeff_monomial,hinj.eq_iff]
    · simp [hba,Ne.symm hba]
  · intro ζ hζ k hk i
    rw [firstProbe_pair _ _ (h₁.subset (ha i)),secondProbe_pair _ _ (h₂.subset (hb i))]
    exact heq i ζ hζ k hk


theorem wMatrix_of_stacks
    (hz : ∀ b, z b ∈ S)
    (hinj : Function.Injective (fun b i => center (z b) (j i)))
    (hU : ∀ b i, center (z b) (j i) ∈ U i)
    (hv : ∀ i r, 0 ≤ v i r) (hv' : ∀ i r, v i r ≤ 1)
    (h₁ : Fits T₁ v (fun i => t₁ i+J+wSelectCost U j J (v i)))
    (h₂ : Fits T₂ v (fun i => t₂ i+J+wSelectCost U j J (v i)))
    (hi : Function.Injective L) (hl : ∀ i, (L i).degree ≤ J)
    (hr : ∀ a, WStack S (z a) h D wd J v t₁ t₂) :
    WMatrix S z L h D (wd+D) J T₁ T₂ :=
  wMatrix_of_rows h₁ h₂ hi hl (fun i => (hr i.1).row hz hinj hU hv hv' (hl i.2))

theorem rank_of_fits {x : α → σ → K}
    (hinj : Function.Injective (fun b i => x b (j i)))
    (hU : ∀ b i, x b (j i) ∈ U i)
    (hv : ∀ i r, 0 ≤ v i r) (hv' : ∀ i r, v i r ≤ 1)
    (hT : Fits T₁ v (fun i => wSelectCost U j J (v i)+J))
    (hi : Function.Injective L) (hl : ∀ i, (L i).degree ≤ J)
    (hh : ∀ a, eval (x a) h ≠ 0) :
    LinearIndependent K (ordColumns x L h T₁).col := by
  apply ordColumns_col_linearIndependent x L h T₁ J hi hl hh
  intro a r
  obtain ⟨f,hd,hf⟩ := exists_ord_hermite_basis_term x j hinj U hU a J (L r) (hl r)
  refine ⟨f,hT.subset (fun i => hd (v i) (fun t => ⟨hv i t,hv' i t⟩)),?_⟩
  intro b k hk
  rw [hf b k hk]
  split <;> simp

end Singmaster.Growing
