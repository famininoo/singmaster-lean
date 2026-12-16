import Singmaster.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology

/-!
# Passing from the analytic statements to the finite reduction

The rational threshold 7/10 is 2/3+1/30, written using integer
powers of logarithms. The interior theorem and the outer exclusion
are explicit *arguments*, not assumptions introduced into Lean.
-/

set_option autoImplicit false
namespace Singmaster

def innerRange (t : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | (Real.log (x.1:ℝ)) ^ 7 ≤ (Real.log (x.2:ℝ)) ^ 10}

def PublishedInner : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, (innerRange t).ncard ≤ 2

def OuterAsymptotic : Prop :=
  ∀ (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ),
  (∀ n, u n ∈ half (t n)) → (∀ n, v n ∈ half (t n)) →
  (∀ n, (u n).2 < (v n).2) →
  Tendsto (fun n => (u n).2) atTop atTop →
  Tendsto (fun n => Real.log (t n:ℝ)) atTop atTop →
  Tendsto (fun n => ((v n).2:ℝ) * Real.log ((v n).2:ℝ) / Real.log (t n:ℝ))
    atTop (𝓝 0) → False

theorem log_power_range {a k d : ℕ} (hk : 1 ≤ k) (ha : 2 * k ≤ a)
    (h : a ≤ k ^ d) (hg : (d:ℝ)^7 + 1 ≤ Real.log (k:ℝ)) :
    (Real.log (a:ℝ)) ^ 7 ≤ (Real.log (k:ℝ)) ^ 10 := by
  have hl : 1 ≤ Real.log (k:ℝ) := by
    have hd : 0 ≤ (d:ℝ)^7 := by positivity
    linarith
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have h2 : (a:ℝ) ≤ (k:ℝ) ^ d := by exact_mod_cast h
  have h3 := Real.log_le_log (zero_lt_one.trans_le h1) h2
  rw [Real.log_pow] at h3
  have h4 : (d:ℝ)^7 ≤ (Real.log (k:ℝ))^3 :=
    (show (d:ℝ)^7 ≤ Real.log (k:ℝ) by linarith).trans
      (le_self_pow₀ hl (by decide))
  calc
    _ ≤ ((d:ℝ) * Real.log (k:ℝ))^7 :=
      pow_le_pow_left₀ (Real.log_nonneg h1) h3 7
    _ = (d:ℝ)^7 * (Real.log (k:ℝ))^7 := mul_pow _ _ _
    _ ≤ (Real.log (k:ℝ))^3 * (Real.log (k:ℝ))^7 :=
      mul_le_mul_of_nonneg_right h4 (pow_nonneg (zero_le_one.trans hl) _)
    _ = _ := (pow_add (Real.log (k:ℝ)) 3 7).symm

theorem interior_of_published (hi : PublishedInner) : Interior := by
  obtain ⟨T,hT⟩ := hi
  intro d
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp ((d:ℝ)^7+1))
  refine ⟨max T (B^(d*B)+1), ?_⟩
  intro t ht
  have hsub : inside t d ⊆ innerRange t := by
    rintro x ⟨hx,ha⟩
    have hk := hx.1
    have hb : B < x.2 := by
      by_contra! h
      have hub : t ≤ B^(d*B) := by
        calc
          t = x.1.choose x.2 := hx.2.2.symm
          _ ≤ x.1 ^ x.2 := Nat.choose_le_pow _ _
          _ ≤ (B^d)^x.2 := Nat.pow_le_pow_left
            (ha.trans (Nat.pow_le_pow_left h _)) _
          _ ≤ (B^d)^B := Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < B)) h
          _ = _ := (Nat.pow_mul B d B).symm
      omega
    apply And.intro hx
    apply log_power_range hk hx.2.1 ha
    have hle : Real.exp ((d:ℝ)^7+1) ≤ (x.2:ℝ) :=
      hB.le.trans (Nat.cast_le.mpr hb.le)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
  have hf : (innerRange t).Finite :=
    (half_finite_bound t).1.subset (fun _ hx => hx.1)
  exact (Set.ncard_le_ncard hsub hf).trans (hT t (by omega))

theorem conflict_ratio {m t : ℕ} {u v : ℕ × ℕ} (h : Conflict m t u v)
    (hm : 0 < m) :
    0 ≤ (v.2:ℝ) * Real.log (v.2:ℝ) / Real.log (t:ℝ) ∧
    (v.2:ℝ) * Real.log (v.2:ℝ) / Real.log (t:ℝ) ≤ 1 / (m:ℝ) := by
  obtain ⟨_,⟨hk,ha,ht⟩,_,_,hp⟩ := h
  have hrow := row_le_choose hk ha
  have hv : (1:ℝ) ≤ v.2 := by exact_mod_cast hk
  have ht' : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hp' : (v.2:ℝ)^(m*v.2) ≤ (t:ℝ) := by exact_mod_cast hp
  have hl := Real.log_le_log (pow_pos (zero_lt_one.trans_le hv) _) hp'
  rw [Real.log_pow, Nat.cast_mul] at hl
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hv))
      (Real.log_pos ht').le
  · rw [div_le_div_iff₀ (Real.log_pos ht') (Nat.cast_pos.mpr hm), one_mul]
    rw [mul_comm _ (m:ℝ), ←mul_assoc]
    exact hl

theorem conflict_convergence (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ)
    (h : ∀ n, Conflict n (t n) (u n) (v n)) :
    Tendsto (fun n => (u n).2) atTop atTop ∧
    Tendsto (fun n => Real.log (t n:ℝ)) atTop atTop ∧
    Tendsto (fun n => ((v n).2:ℝ) * Real.log ((v n).2:ℝ) / Real.log (t n:ℝ))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (u n).2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    have := (h n).2.2.1
    change n ≤ _
    omega
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono _ hu
    intro n
    obtain ⟨⟨hk,ha,ht'⟩,_⟩ := h n
    have := row_le_choose hk ha
    omega
  refine ⟨hu,Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht),?_⟩
  apply squeeze_zero' _ _ tendsto_one_div_atTop_nhds_zero_nat
  · exact (eventually_ge_atTop 1).mono (fun n hn => (conflict_ratio (h n) hn).1)
  · exact (eventually_ge_atTop 1).mono (fun n hn => (conflict_ratio (h n) hn).2)

theorem outer_of_asymptotic (ho : OuterAsymptotic) : Outer := by
  rintro ⟨t,u,v,h⟩
  obtain ⟨h₁,h₂,h₃⟩ := conflict_convergence t u v h
  exact ho t u v (fun n => (h n).1) (fun n => (h n).2.1)
    (fun n => (h n).2.2.2.1) h₁ h₂ h₃

/-- This is a conditional reduction, not a proof of either input. -/
theorem of_paper_inputs (ho : OuterAsymptotic) (hi : PublishedInner) : Statement :=
  of_regions (outer_of_asymptotic ho) (interior_of_published hi)

end Singmaster
