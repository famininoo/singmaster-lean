import Growing07.ProbeCoords
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Probes

def allow₁ (l : Fin 2 → ℕ) (k j c T : ℕ) (i : Test) : ℝ :=
  if i = none then ((j:ℝ)-1/4)*T else 2*broad l k j c i*T

def allow₂ (l : Fin 2 → ℕ) (k j c T : ℕ) (i : Test) : ℝ :=
  2*broad l k j c i*T

def extra (U l : Fin 2 → ℕ) (η : ℝ) (k J : ℕ) (i : Test) : ℝ :=
  (U 0:ℝ)*(J+1:ℕ)*tgt l η k i (x 0) +
    (U 1:ℝ)*(J+1:ℕ)*tgt l η k i (x 1)

theorem one_le_unitCost {l : Fin 2 → ℕ} {k : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) (i : Test) : 1 ≤ unitCost l k i := by
  rcases i with _ | ((a|a)|b)
  · simp [unitCost]
  · change (1:ℝ) ≤ l a
    exact_mod_cast (show 1 ≤ l a from hl a)
  · simp [unitCost]
  · cases b
    · change (1:ℝ) ≤ k
      exact_mod_cast (show 1 ≤ k from hk)
    · simp [unitCost]

theorem src_sg_nonneg_le_unitCost (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) (i : Test) :
    0 ≤ src l η k i sg ∧ src l η k i sg ≤ unitCost l k i := by
  rcases i with _ | ((a|a)|b)
  · simp [sg,src,rate,unitCost]
  · simp [sg,src,unitCost]
  · simp [sg,src,unitCost]
  · cases b <;> simp [sg,src,unitCost]

theorem extra_le (U l : Fin 2 → ℕ) (η : ℝ) (k J : ℕ)
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (i : Test) :
    extra U l η k J i ≤ 2*((J:ℝ)+1)*unitCost l k i := by
  have h0 (a : Fin 2) : (U a:ℝ) ≤ l a := by exact_mod_cast hU a
  have hpos (a : Fin 2) : (0:ℝ) < l a := by exact_mod_cast hl a
  have hdiv (a : Fin 2) : (U a:ℝ) * (l a:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (hpos a),one_mul]
    exact h0 a
  rcases i with _ | ((a|a)|b)
  · simp only [extra,tgt,x,rate,unitCost,Sum.elim_inl,Nat.cast_add,Nat.cast_one,mul_one]
    have h₀ := mul_le_mul_of_nonneg_right (hdiv 0) (show 0 ≤ (J:ℝ)+1 by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (hdiv 1) (show 0 ≤ (J:ℝ)+1 by positivity)
    nlinarith only [h₀,h₁]
  · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp [extra,tgt,x,unitCost]
      have hh := mul_le_mul_of_nonneg_right (h0 0) (show 0 ≤ (J:ℝ)+1 by positivity)
      nlinarith only [hh,mul_nonneg (show 0 ≤ (J:ℝ)+1 by positivity) (hpos 0).le]
    · simp [extra,tgt,x,unitCost]
      have hh := mul_le_mul_of_nonneg_right (h0 1) (show 0 ≤ (J:ℝ)+1 by positivity)
      nlinarith only [hh,mul_nonneg (show 0 ≤ (J:ℝ)+1 by positivity) (hpos 1).le]
  · simp [extra,tgt,x,unitCost]; positivity
  · cases b
    · simp [extra,tgt,x,theta,unitCost]; positivity
    · simp [extra,tgt,x,unitCost]; positivity

private theorem broad_ge_unitCost {l : Fin 2 → ℕ} {k j c : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) (i : Test) :
    unitCost l k i ≤ broad l k j c i := by
  exact le_mul_of_one_le_left ((one_le_unitCost hl hk i).trans' zero_le_one)
    (by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c])

theorem extra_add_order_le {U l : Fin 2 → ℕ} {η : ℝ} {k j c J : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J) (i : Test) :
    extra U l η k J i + J ≤ 5*(J:ℝ)*broad l k j c i := by
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have huc := one_le_unitCost hl hk i
  have hE := extra_le U l η k J hl hU i
  have hJE := mul_le_mul_of_nonneg_left huc (Nat.cast_nonneg (α:=ℝ) J)
  have h4 := mul_le_mul_of_nonneg_right hJ' (huc.trans' zero_le_one)
  have h5 := mul_le_mul_of_nonneg_left (broad_ge_unitCost (j:=j) (c:=c) hl hk i)
    (show 0 ≤ 5*(J:ℝ) by positivity)
  nlinarith only [hE,hJE,h4,h5]

private theorem time_ge_seven {j c J T : ℕ} (hT : 40*(J:ℝ)*budget j c ≤ T) :
    7*(J:ℝ) ≤ T := by
  have hB : 1 ≤ budget j c := by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c]
  have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 40*(J:ℝ) by positivity)
  linarith only [h,hT,Nat.cast_nonneg (α:=ℝ) J]

theorem wFirst_add_extra_le_allow₁ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    wFirst T J (narrow l k j c) (broad l k j c) i + J + extra U l η k J i ≤
      allow₁ l k j c T i := by
  have hE := extra_add_order_le (j:=j) (c:=c) (η:=η) hl hU hk hJ i
  by_cases hi : i = none
  · subst i
    simp only [wFirst,narrow,allow₁,ite_true,broad,unitCost,mul_one] at hE ⊢
    have hN : 0 ≤ (J:ℝ)*budget j c := by unfold budget; positivity
    nlinarith only [hE,hT,hN]
  · simp only [wFirst,narrow,allow₁,hi,ite_false]
    have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
      ((one_le_unitCost hl hk i).trans' zero_le_one)
    have hprod := mul_le_mul_of_nonneg_right (time_ge_seven hT) hb
    nlinarith only [hE,hprod]

theorem wSecond_add_extra_le_allow₂ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    wSecond T J j sg (src l η k) (broad l k j c) i + J + extra U l η k J i ≤
      allow₂ l k j c T i := by
  have hE := extra_add_order_le (j:=j) (c:=c) (η:=η) hl hU hk hJ i
  have huc := one_le_unitCost hl hk i
  have hB : (j:ℝ) ≤ budget j c := by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c]
  have hsrc := src_sg_nonneg_le_unitCost l η k i
  have hjsrc : (j:ℝ)*src l η k i sg ≤ broad l k j c i :=
    mul_le_mul hB hsrc.2 hsrc.1 (by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c])
  have hder := mul_le_mul_of_nonneg_right hjsrc (show 0 ≤ 2*(J:ℝ) by positivity)
  have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
    (huc.trans' zero_le_one)
  have hprod := mul_le_mul_of_nonneg_right (time_ge_seven hT) hb
  simp only [wSecond,allow₂,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hE,hder,hprod]

theorem extra_add_order_le_allow₁ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hj : 0 < j) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    extra U l η k J i + J ≤ allow₁ l k j c T i := by
  have h := wFirst_add_extra_le_allow₁ (η:=η) hl hU hk hJ hT i
  have h0 : 0 ≤ wFirst T J (narrow l k j c) (broad l k j c) i := by
    have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
      ((one_le_unitCost hl hk i).trans' zero_le_one)
    have hn : 0 ≤ narrow l k j c i := by
      unfold narrow
      have h' : (1:ℝ) ≤ j := by exact_mod_cast hj
      split <;> linarith
    unfold wFirst
    positivity
  linarith

theorem extra_add_order_le_allow₂ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    extra U l η k J i + J ≤ allow₂ l k j c T i := by
  have h := wSecond_add_extra_le_allow₂ (η:=η) hl hU hk hJ hT i
  have h0 : 0 ≤ wSecond T J j sg (src l η k) (broad l k j c) i := by
    have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
      ((one_le_unitCost hl hk i).trans' zero_le_one)
    have hs := (src_sg_nonneg_le_unitCost l η k i).1
    unfold wSecond
    positivity
  linarith

end Singmaster.Growing.Probes
