import OAI.NumberTheory.ABC.Witt.Expand
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {σ τ : Type*}

/-- The centered increment must have at least unit order in normalized
Witt weights; slot `j` thereby has ordinary weight at least `p^j`. -/
def WJetAdmissible (ζ : τ → W p s K) (H : W p s (WP τ s K)) : Prop :=
  WLow (wt p) 1 (W.map (shift ζ) H - W.map C (W.map (waeval ζ) H))

namespace WJetAdmissible

variable {ζ : τ → W p s K} {H G : W p s (WP τ s K)}

theorem expandW (ζ : τ → W p s K) (F : MvPolynomial τ (W p s K)) :
    WJetAdmissible ζ (Witt.expandW F) := by
  unfold WJetAdmissible
  rw [map_waeval_expandW_self]
  exact WLow.expandW_shift_sub F ζ

theorem wx (ζ : τ → W p s K) (i : τ) : WJetAdmissible ζ (Witt.wx i) := by
  simpa only [expandW_X] using expandW ζ (X i)

theorem const (ζ : τ → W p s K) (a : W p s K) : WJetAdmissible ζ (W.map C a) := by
  simpa only [expandW_C] using expandW ζ (C a)

theorem zero (ζ : τ → W p s K) : WJetAdmissible ζ 0 := by
  unfold WJetAdmissible
  simp only [map_zero,sub_self]
  exact WLow.zero

theorem one (ζ : τ → W p s K) : WJetAdmissible ζ 1 := by
  unfold WJetAdmissible
  simp only [map_one,sub_self]
  exact WLow.zero

theorem add (hH : WJetAdmissible ζ H) (hG : WJetAdmissible ζ G) :
    WJetAdmissible ζ (H+G) := by
  unfold WJetAdmissible at *
  simp only [map_add,add_sub_add_comm]
  exact hH.add hG

theorem mul (hH : WJetAdmissible ζ H) (hG : WJetAdmissible ζ G) :
    WJetAdmissible ζ (H*G) := by
  unfold WJetAdmissible at *
  simp only [map_mul]
  let H' := W.map (shift ζ) H
  let G' := W.map (shift ζ) G
  let H₀ : W p s (WP τ s K) := W.map C (W.map (waeval ζ) H)
  let G₀ : W p s (WP τ s K) := W.map C (W.map (waeval ζ) G)
  change WLow (wt p) 1 (H'*G' - H₀*G₀)
  rw [show H'*G' - H₀*G₀ = (H'-H₀)*G' + H₀*(G'-G₀) by ring]
  apply WLow.add
  · rw [← add_zero (1:ℝ)]
    exact hH.mul (WLow.any (wt_nonneg p))
  · rw [← zero_add (1:ℝ)]
    exact (WLow.any (wt_nonneg p)).mul hG

theorem pow (hH : WJetAdmissible ζ H) (n : ℕ) : WJetAdmissible ζ (H^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one ζ
  | succ n ih => rw [pow_succ]; exact ih.mul hH

theorem sum {ι : Type*} {S : Finset ι} {F : ι → W p s (WP τ s K)}
    (hF : ∀ i ∈ S, WJetAdmissible ζ (F i)) : WJetAdmissible ζ (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero ζ
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

/-- The ordinary positional digit polynomial uses only admissible axes. -/
theorem digitSum (ζ : τ → W p s K) {ι : Type*} (S : Finset ι) (θ : τ)
    (e : ι → ℕ) (d : ι → τ) :
    WJetAdmissible ζ (∑ j ∈ S, (Witt.wx θ)^e j * Witt.wx (d j)) :=
  sum fun j _ => ((wx ζ θ).pow (e j)).mul (wx ζ (d j))

end WJetAdmissible

/-- Jet congruence survives a substitution whenever each of its centered
increments passes the slotwise lower-weight test. -/
theorem jet_waeval_of_admissible {H : σ → W p s (WP τ s K)} {ζ : τ → W p s K}
    {r : ℝ} {f g : WP σ s K}
    (hH : ∀ i, WJetAdmissible ζ (H i))
    (h : Jet (fun i => W.map (waeval ζ) (H i)) r f g) :
    Jet ζ r (waeval H f) (waeval H g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => W.map (waeval ζ) (H i))]
  exact h.waeval_wt hH

/-- The centered-slot condition cannot be dropped: moving the base
variable into slot one lowers the weight of its pullback to one. -/
theorem exists_waeval_lowers_jet {K : Type*} [Field K] [CharP K p] :
    ∃ (H : Unit → W p 2 (WP Unit 2 K)) (f : WP Unit 2 K),
      (∀ i, W.map (waeval (0 : Unit → W p 2 K)) (H i) = 0) ∧
      Jet (0 : Unit → W p 2 K) 1 f 0 ∧
      ¬ Jet (0 : Unit → W p 2 K) 1 (waeval H f) (waeval (R := K) H 0) := by
  let H : Unit → W p 2 (WP Unit 2 K) :=
    fun _ => ⟨fun i => if i = 1 then X ((),(0:Fin 2)) else 0⟩
  refine ⟨H,X ((),(1:Fin 2)),?_,?_,?_⟩
  · intro i
    apply W.ext
    intro j
    rw [W.slot_map]
    change waeval (0 : Unit → W p 2 K) (if j = 1 then X ((),(0:Fin 2)) else 0) = _
    split <;> simp
  · simp only [Jet,sub_zero,shift_zero]
    apply High.X
    simpa [wt] using (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt : (1:ℝ) < p)
  · simp only [Jet,map_zero,sub_zero,shift_zero,waeval_X]
    change ¬ High (wt p) 1 (X ((),(0:Fin 2)) : WP Unit 2 K)
    intro h
    have hr := h (Finsupp.single ((),(0:Fin 2)) 1)
      (by simp [support_X])
    simp [Finsupp.weight_single,wt] at hr

end Singmaster
