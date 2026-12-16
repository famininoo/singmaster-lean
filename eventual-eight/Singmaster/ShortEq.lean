import Singmaster.ShortReg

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

/-- Decode a block of nonnegative digits in the zeroth Witt slot. -/
def num {m : ℕ} (K : Type*) [Field K] (s : ℕ) [NeZero s]
    (g : Fin m → Fin (data k)) : WP (Vars k) s K :=
  ∑ i, X (@theta k,(0:Fin s))^i.val * X (digit (g i),(0:Fin s))

theorem num_eq (p : ℕ) [Fact p.Prime] {m : ℕ} (g : Fin m → Fin (data k)) :
    num K s g = W.base (wDigits K p s theta (digit ∘ g)) := by
  simp only [num,wDigits,map_sum,map_mul,map_pow,base_wx,Function.comp_apply]

namespace Extra
variable (D : Extra d k E h)
local notation "H" => D.reg K p s
local notation "Ω" => wCenters p s K sx sg sy ![d,n]

def rem (K : Type*) [Field K] (s : ℕ) [NeZero s] (e : Fin (E+1)) (i : Fin (E*k+1)) :
    WP (Vars k) s K :=
  num K s (D.v e i) - X (digit (D.neg e i),(0:Fin s))

/-- The fixed-axis data are natural even at auxiliary centers. No digit
inequality is required there; exact congruence identities suffice. -/
def Domain (n : ℕ) (ζ : Vars k → W p s K) : Prop :=
  wThrough (D.reg K p s) ζ ∈ wCenters p s K sx sg sy ![d,n] ∧
    ∀ e : Fin (E+1), ∀ i : Fin (E*k+1),
      (wThrough (D.reg K p s) ζ sg)^e.val * ζ theta ^ i.val =
      ((∑ j, ζ theta ^ j.val * ζ (digit (D.v e i j))) - ζ (digit (D.neg e i))) +
      (wThrough (D.reg K p s) ζ sg)^h * (∑ j, ζ theta ^ j.val * ζ (digit (D.w e i j)))

omit [NeZero s] in
theorem point_regX {X Y : Fin 2 → W p s K} (θ : ℕ) (b : Fin (data k) → ℕ) :
    wThrough H (point X Y θ (fun i => (b i : W p s K))) (sx 0) =
    ((∑ j, θ^j.val*b (D.a j) : ℕ) : W p s K) := by
  simp only [wThrough,sx,reg,ite_true,map_waeval_wDigits,point_theta,Function.comp_apply,
    point_digit,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

omit [NeZero s] in
theorem point_regG {X Y : Fin 2 → W p s K} (θ : ℕ) (b : Fin (data k) → ℕ)
    (G : ℕ) (hg : ∑ j, θ^j.val*b (front j) = G) :
    wThrough H (point X Y θ (fun i => (b i : W p s K))) sg = (G : W p s K) := by
  rw [← hg]
  simp only [wThrough,sg,reg,map_waeval_wDigits,point_theta,prefixDigit,point_digit,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

omit [NeZero s] in
theorem domain_point (X Y : Fin 2 → W p s K) (θ G : ℕ) (b : Fin (data k) → ℕ)
    (hg : ∑ j, θ^j.val*b (front j) = G)
    (hd : D.Ready θ G b)
    (hL : (∏ i : Fin n, (X 1 - (i.val:W p s K))) = (G:W p s K)*Y 1) :
    D.Domain n (point X Y θ (fun i => (b i : W p s K))) := by
  constructor
  · intro j
    rw [point_regG D θ b G hg]
    revert j
    rw [Fin.forall_fin_two]
    constructor
    · rw [point_regX]
      change (∏ j : Fin d, (((∑ i, θ^i.val*b (D.a i) : ℕ) : W p s K) - (j.val:W p s K))) =
        (G:W p s K) * W.map (waeval (R:=K) (point X Y θ (fun i => (b i : W p s K)))) (wx (digit D.y))
      rw [map_waeval_wx,point_digit,← Nat.cast_mul,← hd.2.1,
        Nat.descFactorial_eq_prod_range,Nat.cast_prod,
        Fin.prod_univ_eq_prod_range (fun j : ℕ =>
          ((∑ i, θ^i.val*b (D.a i) : ℕ) : W p s K) - (j:W p s K))]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hd.1)]
    · change (∏ i : Fin n, ((W.map (waeval (R:=K) (point X Y θ (fun i => (b i : W p s K)))) (wx (x 1))) - (i.val:W p s K))) =
        (G:W p s K) * W.map (waeval (R:=K) (point X Y θ (fun i => (b i : W p s K)))) (wx (Probes.y 1))
      simpa only [map_waeval_wx,point_x,point_y] using hL
  · intro e i
    rw [point_regG D θ b G hg,point_theta]
    simp only [point_digit]
    have hh := congrArg (fun a : ℕ => (a:W p s K)) (hd.2.2 e i)
    simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_pow,Nat.cast_mul] at hh
    rw [sub_add_eq_add_sub]
    exact eq_sub_of_add_eq hh

variable [CharP K p]

theorem euclid (hz : D.Domain n ζ) (e : Fin (E+1)) (i : Fin (E*k+1)) :
    Jet ζ (P₀/2) (Q^e.val * Z^i.val)
      ((D.rem K s e i)^Pᵤ + Q^h * (num K s (D.w e i))^Pᵤ) := by
  let U : MvPolynomial (Vars k) (W p s K) := digitPoly _ theta prefixDigit
  let V₁ : MvPolynomial (Vars k) (W p s K) := digitPoly _ theta (digit ∘ D.v e i)
  let V₂ : MvPolynomial (Vars k) (W p s K) := digitPoly _ theta (digit ∘ D.w e i)
  let A := U^e.val * X theta^i.val
  let B := (V₁-X (digit (D.neg e i))) + U^h * V₂
  have he : eval ζ (A-B) = 0 := by
    have h := hz.2 e i
    simpa only [map_sub,map_add,sub_eq_zero,A,B,U,V₁,V₂,digitPoly,map_mul,map_sum,map_pow,eval_X,
      Function.comp_apply,wThrough,reg,sg,map_waeval_wDigits] using h
  have h₀ := (WLow.expandW_shift he).slot_zero
  have h₁ : Low (wt p) 1 (shift ζ
      (baseG K p s k ^ e.val * X (theta,(0:Fin s))^i.val -
        (D.rem K s e i + baseG K p s k ^ h * num K s (D.w e i)))) := by
    simpa only [← W.base_apply,W.base_map,map_sub,map_mul,map_add,map_pow,map_sum,
      A,B,U,V₁,V₂,digitPoly,baseG,wDigits,rem,num,expandW_X,base_wx,Function.comp_apply] using h₀
  have h₂ := h₁.pow (p^(s-1))
  rw [← map_pow,sub_pow_char_pow,mul_pow,add_pow_char_pow,mul_pow,
    pow_right_comm (baseG K p s k) e.val,pow_right_comm (X (theta,(0:Fin s))) i.val,
    pow_right_comm (baseG K p s k) h,Nat.cast_pow,mul_one] at h₂
  exact h₂.high (by change P₀/2 < P₀; linarith [P_pos (p:=p) (s:=s)])

end Extra
end Singmaster.Probes
