import Singmaster.SlotSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

def slotParameterA (p s q : ℕ) : ℕ := (200*q+s*(4*s+1))*p^(s-1)

def slotBudgetK : ℕ := 10000000000

/-- The scale hypothesis can be met by taking the number of Witt slots large. -/
theorem exists_slot_scale : ∃ s : ℕ, 2 ≤ s ∧
    120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2 := by
  let c : ℝ := 120*(slotBudgetK:ℝ)+1
  have hc : 0 < c := by positivity
  obtain ⟨s,hs⟩ := exists_nat_ge (max (2:ℝ) (Real.exp (100*c)))
  have hs2 : 2 ≤ s := by
    exact_mod_cast (le_max_left (2:ℝ) (Real.exp (100*c))).trans hs
  have hl := Real.log_le_log (Real.exp_pos (100*c)) ((le_max_right (2:ℝ) _).trans hs)
  rw [Real.log_exp] at hl
  have h1 : c ≤ (1/100:ℝ)*Real.log s := by linarith
  have h2 := pow_le_pow_left₀ hc.le h1 2
  refine ⟨s,hs2,?_⟩
  exact (show 120*(slotBudgetK:ℝ) ≤ c^2 by dsimp [c,slotBudgetK]; norm_num).trans h2

/-- Quantitative source selection with the parameter choices of the
rectangular two-column argument. -/
theorem exists_slot_source_parameters {K : Type*} [Field K]
    {p s q m n : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]
    {J : Type*} [Fintype J] (z : J → Fin 2 → W p s K)
    (hs : 2 ≤ s) (hq : 0 < q) (hm : 1200 ≤ m) (hn : 1200 ≤ n)
    (hsq : s*(4*s+1) ≤ 200*q) (hsq' : s^2 ≤ 200*q)
    (hJ : Fintype.card J ≤ 25*m*n)
    (hscale : 120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧
      Deg (energy p) ((1600*s*q*p^(s-1):ℕ):ℝ) f ∧
      Deg (Count.xWt p) ((2*q*m*p^(s-1):ℕ):ℝ) f ∧
      Deg (yWt p) ((2*q*n*p^(s-1):ℕ):ℝ) f ∧
      ∀ j, Low Count.xBase (slotParameterA p s q : ℝ)
        (wChart p (keep (slotWindow s (slotParameterA p s q)) (shift (z j) f))) := by
  let P : ℕ := p^(s-1)
  let A : ℕ := slotParameterA p s q
  let a : ℕ := q*m*P
  let b : ℕ := q*n*P
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < P := pow_pos hp _
  have hA : 0 < A := Nat.mul_pos (by omega) hP
  have hAup : A ≤ 400*q*P := Nat.mul_le_mul_right P (by omega)
  have hD : s^2 * P ≤ 4*A := by
    calc
      _ ≤ (200*q)*P := Nat.mul_le_mul_right P hsq'
      _ ≤ A := Nat.mul_le_mul_right P (by omega)
      _ ≤ _ := by omega
  obtain ⟨L,M,_,hL,hbud,hsmall⟩ := exists_slot_concentration hp hs
    (show (1:ℝ) ≤ (slotBudgetK:ℝ) by norm_num [slotBudgetK]) hscale hD
  let d := (badSlots p s (4*A) L).card
  let g := (Count.grid p s (4*A) L).card
  have hsmallN : slotBudgetK*d < g := by exact_mod_cast hsmall
  have hcount :
      Fintype.card J * (2*(d*(7*A)*(7*A))) < (g-d)*a*b := by
    have h7 : 7*A ≤ 7*(400*q*P) := Nat.mul_le_mul_left 7 hAup
    have hcost : Fintype.card J * (2*(d*(7*A)*(7*A))) ≤ 392000000*d*a*b := by
      calc
        _ ≤ (25*m*n) * (2*(d*(7*(400*q*P))*(7*(400*q*P)))) :=
          Nat.mul_le_mul hJ
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left d h7) h7))
        _ = _ := by dsimp [a,b]; ring
    have hcount' : 392000000*d < g-d := by
      unfold slotBudgetK at hsmallN
      omega
    exact hcost.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hcount' (by dsimp [a]; positivity))
      (by dsimp [b]; positivity))
  obtain ⟨f,hf,he,hx,hy,hwin⟩ := exists_slot_source_low_windows z hA hL hcount
  refine ⟨f,hf,?_,?_,?_,hwin⟩
  · refine he.mono (hL.trans ?_)
    have hup : s*(4*A) ≤ 1600*s*q*P := by
      calc
        _ ≤ s*(4*(400*q*P)) := Nat.mul_le_mul_left s (Nat.mul_le_mul_left 4 hAup)
        _ = _ := by ring
    exact_mod_cast hup
  · refine hx.mono ?_
    have hsmallA : 3*A ≤ a := by
      calc
        _ ≤ 3*(400*q*P) := Nat.mul_le_mul_left 3 hAup
        _ = 1200*q*P := by ring
        _ = (q*1200)*P := by ring
        _ ≤ a := Nat.mul_le_mul_right P (Nat.mul_le_mul_left q hm)
    have hsum : a+3*A ≤ 2*q*m*P := by
      calc
        _ ≤ a+a := Nat.add_le_add_left hsmallA a
        _ = _ := by dsimp [a]; ring
    exact_mod_cast hsum
  · refine hy.mono ?_
    have hsmallA : 3*A ≤ b := by
      calc
        _ ≤ 3*(400*q*P) := Nat.mul_le_mul_left 3 hAup
        _ = 1200*q*P := by ring
        _ = (q*1200)*P := by ring
        _ ≤ b := Nat.mul_le_mul_right P (Nat.mul_le_mul_left q hn)
    have hsum : b+3*A ≤ 2*q*n*P := by
      calc
        _ ≤ b+b := Nat.add_le_add_left hsmallA b
        _ = _ := by dsimp [b]; ring
    exact_mod_cast hsum

end Singmaster
