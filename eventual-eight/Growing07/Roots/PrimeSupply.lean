import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Simulation primes without the prime number theorem.  The central
binomial coefficient has sufficiently many distinct prime divisors, by
the exact factorization and the prime-power bound in Mathlib.  This
also avoids any distribution theorem for splitting primes. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open Finset Filter Real

theorem prime_count_upper {Z : ℕ} (hZ : 0 < Z) :
    (Z.primeFactors.card:ℝ) * log 2 ≤ log Z := by
  have hh : 2^Z.primeFactors.card ≤ Z := by
    calc
      _ = ∏ _p ∈ Z.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ Z.primeFactors, p :=
        prod_le_prod₀ (fun p _ => Nat.zero_le _) (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ Z := Nat.le_of_dvd hZ (Nat.prod_primeFactors_dvd Z)
  have h := log_le_log (by positivity : 0 < (2:ℝ)^Z.primeFactors.card)
    (by exact_mod_cast hh : (2:ℝ)^Z.primeFactors.card ≤ Z)
  rwa [Real.log_pow] at h

theorem central_bound {m : ℕ} (hm : 0 < m) :
    Nat.centralBinom m ≤ (2*m)^(Nat.centralBinom m).primeFactors.card := by
  calc
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero _)
    _ ≤ ∏ _p ∈ (Nat.centralBinom m).primeFactors, (2*m) :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ =>
        Nat.pow_factorization_choose_le (by omega : 0 < 2*m)
    _ = _ := by simp

theorem central_lower {m : ℕ} (hm : 4 ≤ m) :
    (m:ℝ)*log 4 < ((Nat.centralBinom m).primeFactors.card + (1:ℝ)) * log (2*m) := by
  have h : 4^m < (2*m)^((Nat.centralBinom m).primeFactors.card+1) := by
    rw [pow_succ']
    exact (Nat.four_pow_lt_mul_centralBinom _ hm).trans_le
      (Nat.mul_le_mul (by omega) (central_bound (by omega)))
  have hl := Real.log_lt_log (by positivity : 0 < (4:ℝ)^m)
    (by exact_mod_cast h : (4:ℝ)^m < (2*m)^((Nat.centralBinom m).primeFactors.card+1))
  rwa [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at hl

theorem power_eventually {a : ℝ} (ha : 0 < a) (C : ℝ) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, C*L^n ≤ exp (a*L) := by
  have he := (Real.tendsto_exp_div_pow_atTop n).comp
    (tendsto_id.const_mul_atTop ha)
  filter_upwards [he.eventually (eventually_ge_atTop (C / a^n)),eventually_gt_atTop 0]
    with L h hL
  change C/a^n ≤ exp (a*L)/(a*L)^n at h
  rw [mul_pow,le_div_iff₀ (by positivity),←mul_assoc,div_mul_cancel₀ _ (by positivity)] at h
  exact h

theorem prime_interval_gap {α β : ℝ} (hα : 0 < α) (hβ : α < β) (R : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 10 ≤ exp (β*L) ∧ L < exp (α*L) ∧
      (exp (α*L)+1 + L^3/log 2 + R + 1)*(β*L) ≤ exp (β*L)/4 * log 4 := by
  have hβ' := hα.trans hβ
  have ht := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβ')
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 < log 4 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 10),
    power_eventually hα 2 1,power_eventually hα (2+(R:ℝ)+1/log 2) 3,
    power_eventually (sub_pos.mpr hβ) (8*β/log 4) 1] with L hL ht' hh h h'
  have hLp := zero_lt_one.trans_le hL
  rw [pow_one] at hh h'
  refine ⟨hLp,ht',by linarith,?_⟩
  have hA : exp (α*L)+1 + L^3/log 2 + R + 1 ≤ 2 * exp (α*L) := by
    have hx := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hL) (by positivity : 0 ≤ 2 + (R:ℝ))
    rw [add_mul,div_mul_eq_mul_div,one_mul] at h
    linarith
  apply (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ β*L)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hl4] at h'
  have hB := mul_le_mul_of_nonneg_left h' (exp_pos (α*L)).le
  rw [←mul_assoc _ _ (log 4),←Real.exp_add,show α*L+(β-α)*L=β*L by ring] at hB
  linarith


theorem many_primes {α β : ℝ} (hα : 0 < α) (hβ : α < β) (R : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Z : ℕ, 0 < Z → log Z ≤ L^3 →
      ∃ ℓ : Fin R → ℕ, Function.Injective ℓ ∧ ∀ j, (ℓ j).Prime ∧
        α*L ≤ log (ℓ j) ∧ log (ℓ j) ≤ β*L ∧ L < (ℓ j:ℝ) ∧ ¬ ℓ j ∣ Z := by
  classical
  filter_upwards [prime_interval_gap hα hβ R] with L h
  obtain ⟨hL,h10,hL',hgap⟩ := h
  intro Z hZ hZ'
  let m := ⌊exp (β*L) / 2⌋₊
  have hm : (m:ℝ) ≤ exp (β*L)/2 := Nat.floor_le (by positivity)
  have hm' : exp (β*L)/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm4 : 4 ≤ m := by exact_mod_cast (show (4:ℝ) ≤ m by linarith)
  have hu : log (2*m) ≤ β*L :=
    (Real.log_le_iff_le_exp (by have : 0 < m := (by omega); positivity)).mpr (by linarith)
  let T := (Nat.centralBinom m).primeFactors
  let P := T.filter fun p : ℕ => α*L ≤ log p ∧ ¬ p ∣ Z
  have hcard : R ≤ P.card := by
    by_contra! hshort
    have hsub : T ⊆ range (⌊exp (α*L)⌋₊+1) ∪ Z.primeFactors ∪ P := by
      intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      by_cases hsmall : (p:ℝ) ≤ exp (α*L)
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_floor hsmall))))
      by_cases hd : p ∣ Z
      · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp,hd,hZ.ne'⟩))
      have hx : α*L ≤ log p := by
        have hx := Real.log_le_log (exp_pos (α*L)) (le_of_not_ge hsmall)
        rwa [Real.log_exp] at hx
      exact mem_union_right _ (mem_filter.mpr ⟨hp,hx,hd⟩)
    have hT := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_range] at hT
    have hT' : (T.card:ℝ) ≤ exp (α*L)+1 + L^3/log 2 + R := by
      have h₁ : (T.card:ℝ) ≤ (⌊exp (α*L)⌋₊:ℝ)+1 + (Z.primeFactors.card:ℝ) + P.card :=
        by exact_mod_cast hT
      have h₂ : (Z.primeFactors.card:ℝ) ≤ L^3/log 2 :=
        (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr ((prime_count_upper hZ).trans hZ')
      exact h₁.trans (add_le_add (add_le_add (add_le_add_left (Nat.floor_le (exp_pos _).le) _) h₂)
        (by exact_mod_cast hshort.le))
    have hlow : exp (β*L)/4 * log 4 ≤ (m:ℝ) * log 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by norm_num))
    have hhigh : ((T.card:ℝ)+1)*log (2*m) ≤ (exp (α*L)+1 + L^3/log 2 + R + 1)*(β*L) := by
      have hβ' := hα.trans hβ
      exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (T.card:ℝ)+1)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (not_le_of_gt (central_lower hm4)) (hhigh.trans (hgap.trans hlow))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin R) ≤ Fintype.card ↥P by simpa using hcard)
  refine ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective,?_⟩
  intro j
  obtain ⟨hp,hx,hd⟩ := mem_filter.mp (e j).property
  obtain ⟨hpp,hdiv,hnz⟩ := Nat.mem_primeFactors.mp hp
  have hlo : exp (α*L) ≤ ((e j).val:ℝ) :=
    (exp_le_exp.mpr hx).trans_eq (exp_log (by exact_mod_cast hpp.pos))
  have hie := Nat.le_two_mul_of_factorization_centralBinom_pos
    (hpp.factorization_pos_of_dvd hnz hdiv)
  exact ⟨hpp,hx,(log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hie)).trans hu,
    hL'.trans_le hlo,hd⟩

end Singmaster.Growing.Roots
