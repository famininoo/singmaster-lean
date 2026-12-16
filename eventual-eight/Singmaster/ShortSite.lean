import Singmaster.ShortSplit
import Singmaster.ShortGrid

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K]
variable {k p s j c T J : ℕ} {η : ℝ} {l : Fin 2 → ℕ}
local notation "P₀" => P p s
local notation "V" => tgt l η k
local notation "F₀" => WP (Vars k) s K

variable {d h E n : ℕ}
variable [Fact p.Prime] [NeZero s]
variable {ζ : Vars k → W p s K} {S : Set (Vars k → W p s K)}
local notation "Q" => baseG K p s k ^ (p^(s-1))
local notation "Pᵤ" => p^(s-1)
local notation "N" => ![d,n]


local notation "wt₀" => scaledWt p (V none)
variable {q t : ℕ}
local notation "M" => size ![d,n]
local notation "b" => 200*q
local notation "A" => wElimCost s q
local notation "C₀" => wProbeCost s q t
local notation "L" => t+wElimCost s q

local notation "Ω₀" => wCenters p s K sx sg sy ![d,n]

/-- Uniform fixed-parameter choices and the final size thresholds. -/
structure Site (d k E n : ℕ) (l : Fin 2 → ℕ) (η : ℝ) (p s q t : ℕ) : Prop extends
    Rates d k E n l η where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 10*cost (wElimCost s q) ≤ t
  dt : d ≤ t
  space : E = wReserve s q t
  first : d ≤ n
  next : 230 ≤ n
  many : wElimCost s q * d < n
  prime : 10*n^2 < p
  high : wElimCost s q < p

namespace Site
variable (u : Site d k E n l η p s q t)
include u
omit [Fact p.Prime] [NeZero s]

theorem lengths (i : Fin 2) : 2 ≤ N i := by
  fin_cases i
  · exact u.hd
  · exact u.hd.trans u.first

theorem pos (i : Fin 2) : 0 < N i := lt_of_lt_of_le (by decide) (u.lengths i)

theorem below (i : Fin 2) : N i ≤ p := by
  have hn : n ≤ p := by
    have := (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have := u.prime
    omega
  fin_cases i
  · exact u.first.trans hn
  · exact hn

theorem short : 0 < t-b := by have := u.ht; have := u.scale.hq; omega

theorem allows {m : ℕ}
    (hm : m ≤ 4*(1+t+200*q+wKeepCost s q t+wQuotCost s q+wElimCost s q)) :
    m*(d+5) ≤ E := by
  rw [u.space,wReserve]
  apply (Nat.mul_le_mul hm (show d+5 ≤ 25*(t+1) by have := u.dt; omega)).trans
  exact le_of_eq (by ring)

theorem spare : (L+2)*(d+5) ≤ E := u.allows (by omega)
theorem spare₀ : cost A*(d+5) ≤ E := u.allows (by unfold wKeepCost; omega)
theorem spare₁ : slotFactor s q*(d+5) ≤ E := u.allows (by unfold wKeepCost; omega)
theorem spare₂ : wQuotCost s q*(d+5) ≤ E := u.allows (by omega)
theorem spare₃ : (cost A + A + 2*t)*(d+5) ≤ E := u.allows (by unfold wKeepCost; omega)
theorem reserve : t ≤ E := by
  have h := (Nat.le_mul_of_pos_right t (show 0 < d+5 by omega)).trans (u.allows (by omega))
  exact h

theorem cost_le : 10*E ≤ C₀ := by rw [u.space]; unfold wProbeCost; omega

omit u in
theorem scaled {m : ℕ} (h : m*(d+5) ≤ E) : m*P₀*(d+5:ℝ) ≤ E*P₀ := by
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ P_nonneg
  exact_mod_cast h

theorem large_box : (9*E:ℝ)*P₀+b*P₀ ≤ C₀*P₀ := by
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ P_nonneg
  have hh : 9*E+200*q ≤ C₀ := by have := u.ht; have := u.reserve; have := u.cost_le; omega
  exact_mod_cast hh

omit u in
theorem big_price :
    (b:ℕ)*P₀ + ((t:ℝ)-1/2)*P₀ ≤ (((t+b:ℕ):ℝ)-1/2)*P₀ := by
  push_cast
  exact le_of_eq (by ring)

theorem direct_price :
    t*P₀ + 120*q*P₀ ≤ (((t+b:ℕ):ℝ)-1/2)*P₀ := by
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ P_nonneg
  have h : (1:ℝ) ≤ q := by exact_mod_cast u.scale.hq
  push_cast
  linarith

theorem correct_price :
    ((↑(t-b):ℝ)+10)*P₀+120*q*P₀ ≤ ((t:ℝ)-1/2)*P₀ := by
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ P_nonneg
  rw [Nat.cast_sub (show b ≤ t by have := u.ht; omega)]
  have h : (1:ℝ) ≤ q := by exact_mod_cast u.scale.hq
  push_cast
  linarith

theorem pull_bound :
    (∑ i : Fin 2, Extra.pull l d k i * (N i:ℝ)) ≤ 4 := by
  have hk : 2*(d:ℝ) ≤ k := by exact_mod_cast (show 2*d ≤ k by have := u.hk; omega)
  have hl : 0 < (l 1:ℝ) := Nat.cast_pos.mpr u.long_pos
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (u.pos 0)
  have h₀ : 2/(k:ℝ)*d ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr u.kpos),one_mul]
    exact hk
  have h₁ : 1/(l 1:ℝ)*n ≤ 2 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hl]
    exact_mod_cast u.hn
  simp only [Fin.sum_univ_two,Extra.pull,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [add_mul,div_mul_cancel₀ _ hd.ne']
  linarith

end Site

end Singmaster.Probes
