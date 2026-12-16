import Singmaster.ShortEq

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
local notation "Z" => X (@theta k,(0:Fin s)) ^ (p^(s-1))

theorem digit_lim {m c : ℕ} (hk : 0 < k) (hc : 1 ≤ c) (hm : m ≤ c*k)
    (i : Test) (g : Fin m → Fin (data k)) (u : Fin m) :
    (u.val:ℝ)*V i theta+V i (digit (g u)) ≤ c * unitCost l k i := by
  have h : ((u.val:ℝ)+1) ≤ c*(k:ℝ) := by exact_mod_cast u.isLt.trans_le hm
  have h' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  rcases i with _|((i|i)|b)
  · simp only [tgt,theta,digit,Sum.elim_inr,unitCost,mul_one]
    rw [← add_one_mul, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ)<k)).mpr h
  · simp [tgt,theta,digit,unitCost]; positivity
  · simp [tgt,theta,digit,unitCost]
  · cases b
    · simp [tgt,theta,digit,unitCost]; linarith
    · simp [tgt,theta,digit,unitCost,h']

omit [Fact p.Prime] in
theorem box_num {m c : ℕ} (hk : 0 < k) (hc : 1 ≤ c) (hm : m ≤ c*k) (g : Fin m → Fin (data k)) :
    RBox p l η (c:ℝ) (num K s g) := by
  unfold num
  apply RBox.sum
  intro i _
  have h (w : Vars k × Fin s → ℝ) :
      Deg w ((i.val:ℝ)*w (theta,0)+w (digit (g i),0))
        (X (theta,(0:Fin s))^i.val*X (digit (g i),(0:Fin s)) : F₀) :=
    ((Deg.X le_rfl).pow _).mul (Deg.X le_rfl)
  constructor
  · exact (h _).mono (by simp [energy])
  · intro j
    exact (h _).mono (by simpa [scaledWt,wt] using digit_lim (l:=l) (η:=η) hk hc hm j g i)

omit [Fact p.Prime] in
theorem box_digit (hk : 0 < k) (g : Fin (data k)) :
    RBox p l η 1 ((X (digit g,(0:Fin s))) : F₀) := by
  have h := box_num (K:=K) (s:=s) (l:=l) (η:=η) (p:=p) hk (c:=1) (by decide)
      (m:=1) (by omega) (fun _ => g)
  simpa [num] using h

namespace Extra
variable (D : Extra d k E h)
local notation "H" => D.reg K p s

omit [Fact p.Prime] in
theorem box_rem (r : Rates d k E n l η) (hh : 1 ≤ h)
    (e : Fin (E+1)) (i : Fin (E*k+1)) :
    RBox p l η (h*P₀) ((D.rem K s e i)^Pᵤ) := by
  have h₁ := box_num (K:=K) (s:=s) (l:=l) (η:=η) (p:=p) r.kpos hh le_rfl (D.v e i)
  have h₂ := (box_digit (K:=K) (s:=s) (l:=l) (η:=η) (p:=p) r.kpos (D.neg e i)).mono
    (show 1 ≤ (h:ℝ) by exact_mod_cast hh)
  simpa only [rem,Nat.cast_pow,P,mul_comm] using (h₁.sub h₂).pow (p^(s-1))

omit [Fact p.Prime] in
theorem box_quo (r : Rates d k E n l η)
    (e : Fin (E+1)) (i : Fin (E*k+1)) :
    RBox p l η ((2*E+2:ℝ)*P₀) ((num K s (D.w e i))^Pᵤ) := by
  have h₁ := box_num (K:=K) (s:=s) (l:=l) (η:=η) (p:=p) r.kpos
    (c:=2*E+2) (by omega) (m:=2*E*k+2) (by rw [add_mul]; have := r.kpos; omega) (D.w e i)
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,P,mul_comm] using
    h₁.pow (p^(s-1))

def gy (K : Type*) [Field K] (p s : ℕ) [Fact p.Prime] [NeZero s] (i : Fin 2) :
    WP (Vars k) s K := (W.base (D.reg K p s (sy i)))^(p^(s-1))

variable [CharP K p]

theorem box_gy (r : Rates d k E n l η) (i : Fin 2) :
    RBox p l η P₀ (D.gy K p s i) := by
  have h₀ : RBox p l η 1 (W.base (D.reg K p s (sy i))) := by
    constructor
    · have hx := D.reg_energy (p:=p) (s:=s) (K:=K) (sy i) 0
      rw [W.base_apply]
      exact hx.mono (by simp)
    · intro j
      simpa [W.base_apply,sy,price] using D.reg_scaled (p:=p) (s:=s) (K:=K) r j (sy i) 0
  simpa [gy,P] using h₀.pow (p^(s-1))

omit [CharP K p] in
theorem cost_gy (r : Rates d k E n l η) (i : Fin 2) :
    Deg (scaledWt p (V none)) ((2*η+1/(k:ℝ))*P₀) (D.gy K p s i) := by
  have h₀ : Deg (scaledWt p (V none)) (2*η+1/(k:ℝ)) (W.base (D.reg K p s (sy i))) := by
    fin_cases i
    · change Deg _ _ (W.base (wx (digit D.y) : W p s F₀))
      rw [base_wx]
      apply Deg.X
      simp only [scaledWt,wt,tgt,digit,Sum.elim_inr,Fin.val_zero,pow_zero,mul_one,one_div]
      linarith [r.hη]
    · change Deg _ _ (W.base (wx (Probes.y 1) : W p s F₀))
      rw [base_wx]
      apply Deg.X
      simp only [scaledWt,wt,tgt,Probes.y,rate,Sum.elim_inl,Fin.val_zero,pow_zero,mul_one]
      exact le_add_of_nonneg_right (by positivity)
  simpa only [gy,Nat.cast_pow,P,mul_comm] using h₀.pow (p^(s-1))

theorem chunk (hz : D.Domain n ζ) (i : Fin 2) :
    Jet ζ (P₀/2) (D.embed K p s (wAxisChunk K s i (N i) Pᵤ))
      (Q * D.gy K p s i) := by
  rw [embed_eq,wAxisChunk_waeval_prime_power]
  have hj := wFalling_base_pow_jet (sx i) sg (sy i) (N i) (wThrough H ζ) (hz.1 i)
  rw [Nat.cast_pow] at hj
  have hj' := jet_waeval_of_admissible (D.reg_admissible ζ) hj
  simp only [map_mul,map_pow,waeval_X] at hj'
  exact hj'

end Extra
end Singmaster.Probes
