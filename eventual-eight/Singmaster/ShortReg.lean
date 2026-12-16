import Singmaster.ShortRaw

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

structure Rates (d k E n : ℕ) (l : Fin 2 → ℕ) (η : ℝ) : Prop where
  hd : 2 ≤ d
  hE : 1 ≤ E
  hk : 2*(d+230) ≤ k
  hkE : 100*E ≤ k
  hn : n ≤ 2*l 1
  hlong : 230 ≤ l 1
  hbig : E ≤ l 1
  hη : 0 ≤ η
  hη' : η ≤ 1/2
  hfit : η*E ≤ 1/8

namespace Rates
variable (r : Rates d k E n l η)
include r

theorem kpos : 0 < k := by have := r.hk; omega
theorem long_pos : 0 < l 1 := by have := r.hlong; omega
theorem digits : k/d+2 ≤ k := by
  have h₀ := (Nat.mul_le_mul_left (k/d) r.hd).trans (Nat.div_mul_le_self k d)
  have := r.hk
  omega

theorem aCost : ((k/d+2:ℕ):ℝ)/k ≤ 1/(d:ℝ)+2/k := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from by have := r.hd; omega)
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr r.kpos
  rw [Nat.cast_add,Nat.cast_ofNat,add_div]
  apply add_le_add_left
  rw [div_le_div_iff₀ hk hd,one_mul]
  exact_mod_cast Nat.div_mul_le_self k d

end Rates

def price (l : Fin 2 → ℕ) (k : ℕ) (i : Test) : Source → ℝ
  | some (.inl j) => if j=1 then unitCost l k i / l 1 else unitCost l k i
  | _ => unitCost l k i

theorem price_nn (l : Fin 2 → ℕ) (k : ℕ) (i : Test) (r : Source) :
    0 ≤ price l k i r := by
  rcases r with _|(j|j) <;> simp only [price]
  · exact unit_nn l k i
  · split
    · exact div_nonneg (unit_nn l k i) (Nat.cast_nonneg _)
    · exact unit_nn l k i
  · exact unit_nn l k i

theorem price_sum (hn : n ≤ 2*l 1) (i : Test) :
    (∑ r, price l k i r * (size ![d,n] r:ℝ)) ≤ (d+5:ℝ)*unitCost l k i := by
  have h : (n:ℝ) ≤ 2*(l 1:ℝ) := by exact_mod_cast hn
  have hn' : unitCost l k i / (l 1:ℝ) * n ≤ 2*unitCost l k i := by
    rcases (Nat.cast_nonneg (α:=ℝ) (l 1)).eq_or_lt with hz|hz
    · rw [←hz,div_zero,zero_mul]
      exact mul_nonneg (by norm_num) (unit_nn l k i)
    · have hu := mul_le_mul_of_nonneg_left h (div_nonneg (unit_nn l k i) hz.le)
      simpa only [mul_left_comm (unitCost l k i / (l 1:ℝ)), div_mul_cancel₀ _ hz.ne'] using hu
  simp only [Source,Pair,Fintype.sum_option,Fintype.sum_sum_type,Fin.sum_univ_two,
    price,size,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.zero_ne_one,ite_true,ite_false,
    Nat.cast_one,mul_one]
  linarith only [hn']

variable [Fact p.Prime] [NeZero s]

def Extra.reg (D : Extra d k E h) (K : Type*) [Field K] (p s : ℕ) [Fact p.Prime] :
    Source → W p s (WP (Vars k) s K)
  | none => wDigits K p s theta prefixDigit
  | some (.inl j) => if j=0 then wDigits K p s theta (digit ∘ D.a) else wx (x 1)
  | some (.inr j) => if j=0 then wx (digit D.y) else wx (Probes.y 1)

namespace Extra
variable (D : Extra d k E h)
local notation "H" => D.reg K p s

omit [NeZero s] in
theorem reg_admissible (z : Vars k → W p s K) (r : Source) :
    WJetAdmissible z (H r) := by
  rcases r with _|(i|i)
  · exact WJetAdmissible.digitSum z Finset.univ _ Fin.val _
  · simp only [reg]
    split
    · exact WJetAdmissible.digitSum z Finset.univ _ Fin.val _
    · exact WJetAdmissible.wx _ _
  · simp only [reg]
    split <;> exact WJetAdmissible.wx _ _

omit [NeZero s] in
theorem reg_energy [CharP K p] (r : Source) : WEnergy (energy p) (H r) := by
  rcases r with _|(i|i)
  · exact wDigits_energy _ _
  · simp only [reg]
    split
    · exact wDigits_energy _ _
    · exact WEnergy.wx
  · simp only [reg]
    split <;> exact WEnergy.wx

theorem digit_cost {u : ℕ} (hk : 0 < k) (hu : u ≤ k)
    (i : Test) (g : Fin u → Fin (data k)) (a : Fin u) :
    (a.val:ℝ)*V i theta+V i (digit (g a)) ≤ unitCost l k i := by
  have h := digit_price l η hk i (⟨a.val,a.isLt.trans_le hu⟩ : Fin k)
  have hh : V i (prefixDigit ⟨a.val,a.isLt.trans_le hu⟩) = V i (digit (g a)) := by
    rcases i with _|((i|i)|b)
    all_goals try cases b
    all_goals simp [tgt,prefixDigit,digit,theta]
  rwa [hh] at h

omit [NeZero s] in
theorem reg_scaled (r : Rates d k E n l η) (i : Test) (v : Source) :
    WDeg (scaledWt p (V i)) (price l k i v) (H v) := by
  rcases v with _|(j|j)
  · exact wDigits_wDeg theta prefixDigit _ (digit_price l η r.kpos i)
  · fin_cases j
    · exact wDigits_wDeg theta (digit ∘ D.a) _ (digit_cost r.kpos r.digits i D.a)
    · apply WDeg.wx_scaled.mono
      change V i (x 1) ≤ unitCost l k i / (l 1:ℝ)
      have hl : 0 < (l 1:ℝ) := Nat.cast_pos.mpr r.long_pos
      rcases i with _|((j|j)|b)
      · simp [tgt,x,rate,unitCost]
      · by_cases hj : j=1
        · subst j; simp [tgt,x,unitCost,hl.ne']
        · simp [tgt,x,unitCost,Ne.symm hj]; positivity
      · simp [tgt,x,unitCost]
      · cases b <;> simp [tgt,x,theta,unitCost]; positivity
  · fin_cases j
    · apply WDeg.wx_scaled.mono
      change V i (digit D.y) ≤ unitCost l k i
      simpa using digit_cost (l:=l) (η:=η) r.kpos r.kpos i (fun _ => D.y) (0:Fin 1)
    · apply WDeg.wx_scaled.mono
      change V i (Probes.y 1) ≤ unitCost l k i
      rcases i with _|((j|j)|b)
      · simp [tgt,Probes.y,rate,unitCost]; linarith [r.hη']
      · simp [tgt,Probes.y,unitCost]
      · simp [tgt,Probes.y,unitCost]; split <;> norm_num
      · cases b <;> simp [tgt,Probes.y,theta,unitCost]

def embed (K : Type*) [Field K] (p s : ℕ) [Fact p.Prime]
    : WP (Fin 2) s K →ₐ[K] WP (Vars k) s K := waeval (fun i => D.reg K p s (sx i))

omit [NeZero s] in
theorem embed_eq (F : WP (Fin 2) s K) :
    D.embed K p s F = waeval H (waeval (p:=p) (fun i => wx (R:=K) (s:=s) (sx i)) F) := by
  rw [embed,waeval_waeval_wx]
  rfl

omit [NeZero s] in
theorem box_reg [CharP K p] (r : Rates d k E n l η) {a : ℝ}
    (ha : 0 ≤ a) {F : WP Source s K} (hf : WBox p (size ![d,n]) a F) :
    RBox p l η (a*(d+5:ℝ)) (waeval H F) := by
  refine ⟨(hf.deg_energy_waeval H D.reg_energy).mono (le_mul_of_one_le_right ha ?_),?_⟩
  · linarith [Nat.cast_nonneg (α:=ℝ) d]
  · intro i
    rw [mul_assoc]
    exact (hf.deg_waeval_scaledWt_of_rates (price l k i) (price_nn l k i) _ H
      (D.reg_scaled r i)).mono (mul_le_mul_of_nonneg_left (price_sum r.hn i) ha)

omit [NeZero s] in
theorem box_embed [CharP K p] (r : Rates d k E n l η) {a : ℝ}
    (ha : 0 ≤ a) {F : WP (Fin 2) s K} (hf : WBox p ![d,n] a F) :
    RBox p l η (a*(d+5:ℝ)) (D.embed K p s F) := by
  rw [embed_eq]
  have hx : Function.Injective sx := by intro i j h; simpa [sx] using h
  exact D.box_reg r ha (hf.waeval_axes ha hx (fun _ => le_rfl))

def pull (l : Fin 2 → ℕ) (d k : ℕ) : Fin 2 → ℝ :=
  ![1/(d:ℝ)+2/(k:ℝ),1/(l 1:ℝ)]

omit [NeZero s] in
theorem reg_rate (r : Rates d k E n l η) (i : Fin 2) :
    WDeg (scaledWt p (V none)) (pull l d k i) (H (sx i)) := by
  fin_cases i
  · apply wDigits_wDeg
    intro j
    change (j.val:ℝ)*(k:ℝ)⁻¹+(k:ℝ)⁻¹ ≤ 1/(d:ℝ)+2/k
    rw [←add_one_mul,←div_eq_mul_inv]
    apply le_trans _ r.aCost
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le.mpr j.isLt : ((j.val+1:ℕ):ℝ) ≤ ((k/d+2:ℕ):ℝ))
  · apply WDeg.wx_scaled.mono
    simp [pull,tgt,x,rate]

def cutPrice (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) : Vars k → ℝ :=
  Sum.elim (fun i => rate l η (some i)) (fun _ => 0)

omit [NeZero s] in
theorem reg_cut (i : Fin 2) :
    WDeg (scaledWt p (cutPrice l η k)) (![0,1/(l 1:ℝ)] i) (H (sx i)) := by
  fin_cases i
  · apply wDigits_wDeg
    intro j
    simp [cutPrice,theta,digit]
  · apply WDeg.wx_scaled.mono
    simp [cutPrice,x,rate]

end Extra
end Singmaster.Probes
