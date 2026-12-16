import Singmaster.Roots.Breadth
import Singmaster.Price.JetStack

/-! Common rectangular support for products and all two-factor
subproducts; explicit dimension ratios on the scaled probe window. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}

abbrev Corner (U l : Fin 2 → ℕ) (η : ℝ) (k r B C₀ T : ℕ) :=
  Rect U k r × Rect U k r × Rect U k r × Probe l η k B C₀ T

def commonBox (l : Fin 2 → ℕ) (k B C₀ T : ℕ) :=
  rect l k (4 * (boxRate k B C₀*T))

def dimCost (k B C₀ : ℕ) (η ρ : ℝ) :=
  ⌈2/η⌉₊^2 * ((4*boxRate k B C₀+1)*⌈2/ρ⌉₊*(2*(data k+5)))^(data k+5)

def orderCost (k : ℕ) := (2*(data k+5))^(data k+5)


theorem pair_support {P Q : MvPolynomial (Vars k) R}
    (hl : ∀ i, 0 < l i) (hp : FitsRect l (boxRate k B C₀*T) P)
    (hq : FitsRect l (boxRate k B C₀*T) Q) :
    (P * Q).support ⊆ commonBox l k B C₀ T :=
  ((hp.mul hq).mono (show _ ≤ 4 * (boxRate k B C₀*T) by omega)).support hl

theorem corners_support (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i)
    (hr : r ≤ T) (ht : 0 < T)
    {P : Probe l η k B C₀ T → MvPolynomial (Vars k) R}
    (hp : ∀ u, FitsRect l (boxRate k B C₀*T) (P u)) (a : Corner U l η k r B C₀ T) :
    (Price.corners rectPoly rectPoly rectPoly P a).support ⊆ commonBox l k B C₀ T := by
  have hv := fun b : Rect U k r => fits_v (R:=R) (B:=B) (C₀:=C₀) b hU hr ht
  refine (( (hv a.1).mul ((hv a.2.1).mul ((hv a.2.2.1).mul (hp a.2.2.2))) ).mono
    (show _ ≤ 4 * (boxRate k B C₀*T) by omega)).support hl

theorem diff_support (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i)
    (hr : r ≤ T) (ht : 0 < T) (a : Corner U l η k r B C₀ T) :
    (Price.corners rectPoly rectPoly rectPoly (probe₁ (R:=R) - probe₂ J) a).support ⊆
      commonBox l k B C₀ T :=
  corners_support hl hU hr ht (fun u => (fits_probe₁ u).sub (fits_probe₂ hl u)) a

theorem card_commonBox (l : Fin 2 → ℕ) (k B C₀ T : ℕ) :
    (commonBox l k B C₀ T).card = l 0*l 1*(4*(boxRate k B C₀*T)+1)^(data k+5) := by
  unfold commonBox
  rw [← Fintype.card_coe,card_rect,card_dir]

theorem support_card_le (hl : ∀ i, 0 < l i) :
    Fintype.card (Probe l η k B C₀ T) ≤ 2*(commonBox l k B C₀ T).card := by
  have sub {a : Vars k →₀ ℕ} (ha : ∀ v, a v ≤ supportWidth l k B C₀ T v) :
      a ∈ commonBox l k B C₀ T := by
    have p : FitsRect l (probeRadius k B C₀*T) (monomial a (1:ℤ)) :=
      fits_monomial fun v => (ha v).trans (width_le ..)
    have hb : probeRadius k B C₀ ≤ boxRate k B C₀ := by unfold boxRate; omega
    have hc := (p.mono ((Nat.mul_le_mul_right T hb).trans
      (Nat.le_mul_of_pos_left _ (show 0<4 by decide)))).support hl
    apply hc
    simp
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,two_mul]
  exact Nat.add_le_add
    (card_le_card fun _ ha => sub (supp₁_width ha))
    (card_le_card fun _ ha => sub (supp₂_width ha))

private theorem scale {δ : ℝ} {a b : ℕ} (hδ : 0 < δ) (ha : δ*a/2 ≤ b) :
    a ≤ ⌈2/δ⌉₊*b := by
  have h : (a:ℝ) ≤ 2/δ*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg b))

theorem order_width (k J : ℕ) :
    J+1 ≤ 2*(data k+5)*(sideOrder k J+1) := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(data k+5))).mp (Nat.lt_succ_self _)

theorem order_card_le (k J : ℕ) :
    (J+1)^(data k+5) ≤ orderCost k*(sideOrder k J+1)^(data k+5) := by
  unfold orderCost
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (order_width k J) _

theorem scaled_card {ρ : ℝ} (W : Probes.Window B C₀ k T ρ)
    (hη : 0 < η) (hU : ∀ i, η*l i/2 ≤ U i) :
    (commonBox l k B C₀ T).card ≤
      dimCost k B C₀ η ρ * Fintype.card (Dir U k (sideOrder k (order ρ T))) := by
  have hρ : 0 < ρ := pos_of_mul_pos_left (by linarith [W.large] : 0 < ρ*T) (by positivity)
  have ht := W.dim
  have hT := scale (a:=T) (b:=order ρ T) hρ (by linarith [W.margin])
  have hdim : 4*(boxRate k B C₀*T)+1 ≤
      (4*boxRate k B C₀+1)*⌈2/ρ⌉₊*(2*(data k+5))*(sideOrder k (order ρ T)+1) := by
    rw [Nat.mul_assoc _ (2*(data k+5)),Nat.mul_assoc (4*boxRate k B C₀+1)]
    refine (show _ ≤ (4*boxRate k B C₀+1)*T by nlinarith).trans (Nat.mul_le_mul_left _ ?_)
    exact hT.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (order_width ..)))
  rw [card_commonBox,card_dir,dimCost]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (scale hη (hU 0)) (scale hη (hU 1)))
    (Nat.pow_le_pow_left hdim (data k+5))).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end Singmaster.Roots
