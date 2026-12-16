import Singmaster.WittBox
import Singmaster.WittComposition

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (D D_apply)
variable {σ R : Type*} [DecidableEq σ] [CommRing R] {p s : ℕ}
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s R}

/-- An ideal membership certificate with *both* the multiplier and
the derivative budgets included. This is an inductive presentation
of finite polynomial combinations, not their unbounded ideal closure. -/
inductive WRep (p : ℕ) [Fact p.Prime] (m : σ → ℕ) (d r : ℝ)
    (f : WP σ s R) : WP σ s R → Prop
  | zero : WRep p m d r f 0
  | add {g h : WP σ s R} : WRep p m d r f g → WRep p m d r f h → WRep p m d r f (g+h)
  | term {a : σ × Fin s →₀ ℕ} {u : WP σ s R} :
      WBox p m d u → Finsupp.weight (wt p) a ≤ r → WRep p m d r f (u * invDeriv p a f)

namespace WRep
variable [Fact p.Prime]

theorem mono (hf : WRep p m d r f g) (he : d ≤ e) (ht : r ≤ t) : WRep p m e t f g := by
  induction hf with
  | zero => exact zero
  | add _ _ hx hy => exact add hx hy
  | term hu ha => exact term (hu.mono he) (ha.trans ht)

theorem refl (hd : 0 ≤ d) (hr : 0 ≤ r) : WRep p m d r f f := by
  simpa only [one_mul, invDeriv_zero] using
    (term (f := f) (p := p) (m := m) (a := 0) (WBox.one hd) (by simpa using hr :
      Finsupp.weight (wt p) (0 : σ × Fin s →₀ ℕ) ≤ r))

theorem sum {ι : Type*} {u : Finset ι} {F : ι → WP σ s R}
    (hF : ∀ i ∈ u, WRep p m d r f (F i)) : WRep p m d r f (∑ i ∈ u, F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hF _ (Finset.mem_insert_self _ _)) (ih (fun j hj => hF _ (Finset.mem_insert_of_mem hj)))

theorem mul_left (hf : WRep p m d r f g) (hh : WBox p m e h) : WRep p m (e+d) r f (h*g) := by
  induction hf with
  | zero => rw [mul_zero]; exact zero
  | add _ _ hx hy => rw [mul_add]; exact add hx hy
  | term hu ha => rw [← mul_assoc]; exact term (hh.mul hu) ha

/-- A composition expands with no multiplier cost and exactly additive weight. -/
theorem comp_term {a : σ × Fin s →₀ ℕ} (b : σ × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ r) :
    WRep p m 0 (r + Finsupp.weight (wt p) b) f (invDeriv p b (invDeriv p a f)) := by
  rw [invDeriv_composition]
  apply sum
  intro u _
  by_cases hz : coeff b (invDeriv p a (monomial u (1:R))) = 0
  · rw [hz, map_zero, zero_mul]; exact zero
  · refine term (WBox.const _ le_rfl) ?_
    rw [invDeriv_structure_weight hz, add_comm]
    exact add_le_add_left ha _

theorem inv (hf : WRep p m d r f g) (b : σ × Fin s →₀ ℕ) :
    WRep p m d (r + Finsupp.weight (wt p) b) f (invDeriv p b g) := by
  induction hf with
  | zero => rw [map_zero]; exact zero
  | add _ _ hx hy => rw [map_add]; exact add hx hy
  | @term a u hu ha =>
    rw [invDeriv_mul]
    refine sum fun i hi => ?_
    have he := Finset.mem_antidiagonal.mp hi
    have hw : Finsupp.weight (wt p) i.2 ≤ Finsupp.weight (wt p) b := by
      rw [← he, map_add]
      exact le_add_of_nonneg_left (weight_nonneg (wt_nonneg p) _)
    exact ((comp_term (m := m) (f := f) i.2 ha).mul_left (hu.inv i.1)).mono
      (add_zero d).le (by gcongr)

theorem iter (hf : WRep p m d r f g) (i : σ) (k : Fin s) (n : ℕ) :
    WRep p m d (r+n*(p:ℝ)^k.val) f ((D p i k)^[n] g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', D_apply, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    simpa only [Finsupp.weight_single, one_smul, wt] using ih.inv (Finsupp.single (i,k) 1)

theorem trans (hf : WRep p m d r f g) (hg : WRep p m e t g h) :
    WRep p m (e+d) (r+t) f h := by
  induction hg with
  | zero => exact zero
  | add _ _ hx hy => exact add hx hy
  | @term a u hu ha => exact ((hf.inv a).mul_left hu).mono le_rfl (by gcongr)

theorem pth [CharP R p] (hf : WRep p m d r f g) :
    WRep p m (p*d) (p*r) (f^p) (g^p) := by
  induction hf with
  | zero => rw [zero_pow (Fact.out (p := p.Prime)).ne_zero]; exact zero
  | add _ _ hx hy => rw [add_pow_char]; exact add hx hy
  | @term a u hu ha =>
    rw [mul_pow, invDeriv_pth]
    refine term (hu.pow p) ?_
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left ha (by positivity)


/-- Recover a single family indexed by *all* derivatives of f
in its nonzero invariant support under the weight cutoff. -/
theorem coefficients (hf : WRep p m d r f g) :
    ∃ u : (σ × Fin s →₀ ℕ) → WP σ s R, (∀ a, WBox p m d (u a)) ∧
      g = ∑ a ∈ invSupport p f with Finsupp.weight (wt p) a ≤ r, u a * invDeriv p a f := by
  classical
  induction hf with
  | zero => exact ⟨fun _ => 0, fun _ => WBox.zero, by simp⟩
  | add _ _ hx hy =>
    obtain ⟨u, hu, eu⟩ := hx
    obtain ⟨v, hv, ev⟩ := hy
    exact ⟨fun a => u a + v a, fun a => (hu a).add (hv a),
      by simp only [add_mul, Finset.sum_add_distrib, eu, ev]⟩
  | @term a u hu ha =>
    by_cases h : invDeriv p a f = 0
    · exact ⟨fun _ => 0, fun _ => WBox.zero, by simp [h]⟩
    refine ⟨fun b => if b=a then u else 0, fun b => ?_, ?_⟩
    · dsimp only; split <;> first | exact hu | exact WBox.zero
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_filter.mpr ⟨mem_invSupport_iff.mpr h, ha⟩)]
      · simp
      · intro b _ hba; simp [hba]

/-- Expanding along column zero is essential: other columns contain
expensive top-slot derivatives that may enter only as multipliers. -/
theorem det_col {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) (WP σ s R)}
    (hM : ∀ i j, WBox p m d (M i j))
    (hcol : ∀ i, WRep p m d r f (M i 0)) :
    WRep p m ((n+1:ℝ)*d) r f M.det := by
  rw [Matrix.det_succ_column_zero, add_mul, one_mul]
  apply sum
  intro i _
  have hx := WBox.det (M := M.submatrix i.succAbove Fin.succ)
    (fun a b => hM (i.succAbove a) b.succ)
  have h := (hcol i).mul_left (hx.C_mul ((-1:R)^i.val))
  rw [map_pow, map_neg, map_one, mul_right_comm] at h
  exact h

end WRep
end Singmaster
