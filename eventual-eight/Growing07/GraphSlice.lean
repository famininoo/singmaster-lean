import Growing07.GraphSlots
import Growing07.GraphOrder

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R S : Type*} [CommRing R] [CommRing S]
variable {p s : ℕ} [Fact p.Prime]

@[simp] theorem lo_zero (n : ℕ) : lo n (0 : W p s R) = 0 := by
  ext j
  simp

@[simp] theorem hi_zero (n : ℕ) : hi n (0 : W p s R) = 0 := by
  ext j
  simp

/-- Keep the slots with slot index plus monomial degree below the cutoff. -/
def lowP (s : ℕ) (F : MvPolynomial σ (W p s R)) : MvPolynomial σ (W p s R) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset F.support
    (fun a => lo (s-a.degree) (F.coeff a)) (by
      intro a ha
      apply mem_support_iff.mpr
      intro hz
      exact ha (by simp [hz])))

/-- The complementary slots, splitting coefficientwise under Witt addition. -/
def highP (s : ℕ) (F : MvPolynomial σ (W p s R)) : MvPolynomial σ (W p s R) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset F.support
    (fun a => hi (s-a.degree) (F.coeff a)) (by
      intro a ha
      apply mem_support_iff.mpr
      intro hz
      exact ha (by simp [hz])))

@[simp] theorem coeff_lowP (F : MvPolynomial σ (W p s R)) (a : σ →₀ ℕ) :
    (lowP s F).coeff a = lo (s-a.degree) (F.coeff a) := rfl

@[simp] theorem coeff_highP (F : MvPolynomial σ (W p s R)) (a : σ →₀ ℕ) :
    (highP s F).coeff a = hi (s-a.degree) (F.coeff a) := rfl

theorem support_lowP_subset (F : MvPolynomial σ (W p s R)) :
    (lowP s F).support ⊆ F.support := by
  intro a ha
  have hm : (lowP s F).coeff a ≠ 0 := mem_support_iff.mp ha
  rw [coeff_lowP] at hm
  exact mem_support_iff.mpr fun hz => hm (by simp [hz])

theorem support_highP_subset (F : MvPolynomial σ (W p s R)) :
    (highP s F).support ⊆ F.support := by
  intro a ha
  have hm : (highP s F).coeff a ≠ 0 := mem_support_iff.mp ha
  rw [coeff_highP] at hm
  exact mem_support_iff.mpr fun hz => hm (by simp [hz])

theorem totalDegree_lowP_le (F : MvPolynomial σ (W p s R)) :
    (lowP s F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_lowP_subset F)

theorem totalDegree_highP_le (F : MvPolynomial σ (W p s R)) :
    (highP s F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_highP_subset F)

theorem lowP_add_highP (F : MvPolynomial σ (W p s R)) : lowP s F + highP s F = F := by
  apply MvPolynomial.ext
  intro a
  simpa only [coeff_add_apply, coeff_lowP, coeff_highP] using lo_add_hi (s-a.degree) (F.coeff a)

theorem lowP_map (f : R →+* S) (F : MvPolynomial σ (W p s R)) :
    lowP s (MvPolynomial.map (W.map f) F) = MvPolynomial.map (W.map f) (lowP s F) := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_lowP, coeff_map, lo_map]

theorem highP_map (f : R →+* S) (F : MvPolynomial σ (W p s R)) :
    highP s (MvPolynomial.map (W.map f) F) = MvPolynomial.map (W.map f) (highP s F) := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_highP, coeff_map, hi_map]

def isShort (s : ℕ) (F : MvPolynomial σ (W p s R)) : Prop :=
  ∀ a, lo (s-a.degree) (F.coeff a) = F.coeff a

def isDeep (s : ℕ) (F : MvPolynomial σ (W p s R)) : Prop :=
  ∀ a, F.coeff a ∈ V p s R (s-a.degree)

theorem lowP_isShort (F : MvPolynomial σ (W p s R)) : isShort s (lowP s F) := by
  intro a
  simp only [coeff_lowP, lo_lo]

theorem highP_isDeep (F : MvPolynomial σ (W p s R)) : isDeep s (highP s F) := by
  intro a
  rw [coeff_highP]
  exact hi_mem_V _ _

theorem lowP_add_of_isDeep (F : MvPolynomial σ (W p s R))
    {G : MvPolynomial σ (W p s R)} (hG : isDeep s G) : lowP s (F+G) = lowP s F := by
  apply MvPolynomial.ext
  intro a
  simpa only [coeff_lowP, coeff_add_apply] using lo_add_of_mem_V (F.coeff a) (hG a)

theorem lowP_eq_of_isShort {F : MvPolynomial σ (W p s R)} (hF : isShort s F) :
    lowP s F = F := by
  apply MvPolynomial.ext
  intro a
  exact hF a

theorem V_zero : V p s R 0 = ⊤ := by
  ext w
  simp [mem_V]

theorem isDeep.translate [CharP R p] {F : MvPolynomial σ (W p s R)}
    (hF : isDeep s F) (h : σ → W p s R) (hh : ∀ i, h i ∈ V p s R 1) :
    isDeep s (translate h F) :=
  coeff_translate_mem_filtration _ V_zero V_mul_le V_antitone h hh s F hF

theorem isDeep.add {F G : MvPolynomial σ (W p s R)}
    (hF : isDeep s F) (hG : isDeep s G) : isDeep s (F+G) := by
  intro a
  rw [coeff_add_apply]
  exact Ideal.add_mem _ (hF a) (hG a)

theorem isDeep.sub {F G : MvPolynomial σ (W p s R)}
    (hF : isDeep s F) (hG : isDeep s G) : isDeep s (F-G) := by
  intro a
  simpa only [coeff_sub] using (Ideal.sub_mem _ (hF a) (hG a))

theorem lowP_eq_of_sub_isDeep {F G : MvPolynomial σ (W p s R)}
    (h : isDeep s (F-G)) : lowP s F = lowP s G := by
  apply MvPolynomial.ext
  intro a
  simpa only [coeff_lowP] using (lo_eq_of_sub_mem_V (by simpa only [coeff_sub] using h a) :
    lo (s-a.degree) (F.coeff a) = lo (s-a.degree) (G.coeff a))

end Singmaster.Growing.Graph
