import Singmaster.OrdSelectors
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

set_option autoImplicit false

noncomputable section
namespace Singmaster
open MvPolynomial
open scoped Classical

variable {σ K : Type*} [Field K] {α β : Type*}

def ordColumns (x : α → σ → K) (m : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ)) : Matrix (↥T) (α×β) K :=
  fun r a => (translate (x a.1) (h * monomial r.val 1)).coeff (m a.2)

private theorem ordinary_pairing (f h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ))
    (hT : f.support ⊆ T) (x : σ → K) (k : σ →₀ ℕ) :
    ∑ r : ↥T, f.coeff r.val * ((translate x (h * monomial r.val 1)).coeff k) =
      (translate x (h*f)).coeff k := by
  classical
  have he : f = ∑ r ∈ T, monomial r (f.coeff r) := by
    calc
      f = ∑ r ∈ f.support, monomial r (f.coeff r) := f.as_sum
      _ = _ := Finset.sum_subset hT (fun a _ ha => by
        have hz : f.coeff a = 0 := by
          by_contra hn
          exact ha (mem_support_iff.mpr hn)
        simp [hz])
  rw [Finset.sum_coe_sort T (fun r => f.coeff r *
    ((translate x (h * monomial r 1)).coeff k))]
  conv_rhs => rw [he,Finset.mul_sum,map_sum,coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  conv_rhs =>
    rw [← mul_one (f.coeff r), ← C_mul_monomial, ← mul_assoc,
      mul_comm h, mul_assoc,map_mul,translate_C,coeff_C_mul_apply]
 
private theorem coeff_mul_eq_of_coeff_le_degree {f g h : MvPolynomial σ K}
    (k : σ →₀ ℕ) (he : ∀ t, t.degree ≤ k.degree → f.coeff t = g.coeff t) :
    (h*f).coeff k = (h*g).coeff k := by
  classical
  calc
    _ = ∑ u ∈ Finset.antidiagonal k, h.coeff u.1 * f.coeff u.2 := coeff_mul h f k
    _ = ∑ u ∈ Finset.antidiagonal k, h.coeff u.1 * g.coeff u.2 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [he]
      have hh := congrArg (⇑(Finsupp.degree)) (Finset.mem_antidiagonal.mp hu)
      rw [map_add] at hh
      omega
    _ = _ := (coeff_mul h g k).symm

/-- Centered selectors through total order (J) imply independence of the
weighted probe columns, even for a non-downward-closed set of jet indices. -/
theorem ordColumns_col_linearIndependent (x : α → σ → K) (m : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ)) (J : ℕ)
    (hm : Function.Injective m) (hJ : ∀ i, (m i).degree ≤ J)
    (hh : ∀ a, eval (x a) h ≠ 0)
    (hsel : ∀ a i, ∃ f : MvPolynomial σ K, f.support ⊆ T ∧
      ∀ b k, k.degree ≤ J → (translate (x b) f).coeff k =
        (if b = a then (monomial (m i) 1 : MvPolynomial σ K) else 0).coeff k) :
    LinearIndependent K (ordColumns x m h T).col := by
  classical
  rw [linearIndependent_iff']
  intro S c hrel
  by_contra! hbad
  obtain ⟨z,hz,hcz⟩ := hbad
  let S' := S.filter (fun z => c z ≠ 0)
  have hn : S'.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,hcz⟩⟩
  obtain ⟨⟨a,i⟩,ha,hamax⟩ := Finset.exists_max_image S' (fun b => (m b.2).degree) hn
  obtain ⟨hai,hcai⟩ := Finset.mem_filter.mp ha
  obtain ⟨f,hfT,hf⟩ := hsel a i
  have hzero : ∑ b ∈ S, c b * (translate (x b.1) (h*f)).coeff (m b.2) = 0 := by
    simp_rw [← ordinary_pairing f h T hfT,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    have hr := congrFun hrel r
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col] at hr
    have hrr : ∑ b ∈ S, c b * ((translate (x b.1) (h * monomial r.val 1)).coeff (m b.2)) = 0 := hr
    simp_rw [mul_left_comm (c _) (f.coeff _)]
    rw [← Finset.mul_sum,hrr,mul_zero]
  have htest (b : α × β) :
      (translate (x b.1) (h*f)).coeff (m b.2) =
        (translate (x b.1) h * (if b.1 = a then (monomial (m i) 1 : MvPolynomial σ K) else 0)).coeff (m b.2) := by
    rw [map_mul]
    exact coeff_mul_eq_of_coeff_le_degree _ (fun k hk => hf b.1 k (hk.trans (hJ b.2)))
  rw [Finset.sum_eq_single (a,i)] at hzero
  · rw [htest,ite_eq_left rfl] at hzero
    have hdiag : (translate (x a) h * monomial (m i) 1).coeff (m i) = eval (x a) h := by
      have hmon := coeff_mul_monomial (0 : σ →₀ ℕ) (m i) 1 (translate (x a) h)
      simpa only [zero_add,mul_one,← constantCoeff_eq,constantCoeff_translate] using hmon
    change c (a,i) * (translate (x a) h * monomial (m i) 1).coeff (m i) = 0 at hzero
    rw [hdiag] at hzero
    exact (hh a) ((mul_eq_zero.mp hzero).resolve_left hcai)
  · rintro ⟨b,j⟩ hb hne
    by_cases hcz : c (b,j) = 0
    · simp [hcz]
    rw [htest]
    by_cases hba : b = a
    · subst b
      have hjmax : (m j).degree ≤ (m i).degree :=
        hamax (a,j) (Finset.mem_filter.mpr ⟨hb,hcz⟩)
      have hnot : ¬ m i ≤ m j := by
        intro hmono
        obtain ⟨k,hk⟩ := le_iff_exists_add.mp hmono
        have hh' : (m i).degree + k.degree = (m j).degree := by rw [hk,map_add]
        have hk0 : k = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
        have hji : j = i := hm (by simpa only [hk0,add_zero] using hk)
        exact hne (by simp [hji])
      have hmon := coeff_mul_monomial' (m j) (m i) 1 (translate (x a) h)
      have hmon' : (translate (x a) h * monomial (m i) 1).coeff (m j) = 0 := by
        simpa only [hnot,ite_false] using hmon
      change c (a,j) * (translate (x a) h *
        (if a = a then monomial (m i) 1 else 0)).coeff (m j) = 0
      rw [ite_eq_left rfl,hmon',mul_zero]
    · simp [hba]
  · exact fun h => False.elim (h hai)

theorem ordColumns_col_linearIndependent_of_ordJet (x : α → σ → K) (m : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ)) (J : ℕ)
    (hm : Function.Injective m) (hJ : ∀ i, (m i).degree ≤ J)
    (hh : ∀ a, eval (x a) h ≠ 0)
    (hsel : ∀ a i, ∃ f : MvPolynomial σ K, f.support ⊆ T ∧ ∀ b,
      OrdJet (x b) J f (if b = a then translate (-x a) (monomial (m i) 1) else 0)) :
    LinearIndependent K (ordColumns x m h T).col := by
  apply ordColumns_col_linearIndependent x m h T J hm hJ hh
  intro a i
  obtain ⟨f,hfT,hf⟩ := hsel a i
  refine ⟨f,hfT,?_⟩
  intro b k hk
  have h := hf b k hk
  rw [ordTranslate_eq_translate] at h
  by_cases hba : b=a
  · subst b
    simpa [translate_translate] using h
  · simpa [hba] using h

end Singmaster
