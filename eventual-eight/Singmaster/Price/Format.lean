import Singmaster.Price.Case

set_option autoImplicit false
noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq l G τ logC e : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
variable {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "d₀" => Fintype.card (Dir D.U k r₀)
local notation "w₀" => width (sites l G τ)
local notation "lc₀" => (1+300*(w₀+1)/(zeta q t/2))
local notation "z₀" => truePoint (𝓞 K) D.a D.l D.U D.θ D.d
local notation "u₀" => auxSheet η r₀ B₀ C₀ T₀ J₀ D
local notation "c₁" => trueSheet η r₀ B₀ C₀ T₀ J₀ D
local notation "c₂" => perfectSheet r₀ J₀ D
local notation "F₀" => Fmt η r₀ B₀ C₀ T₀ J₀ D K α E δ

/-- A nonnegative logarithmic upper bound; unlike log-product equalities,
the bound remains valid for empty auxiliary summands. -/
private structure Fit (H : ℝ) (x : ℕ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  val : (x:ℝ) ≤ exp (a*H)

namespace Fit
variable {x y : ℕ} {H a b : ℝ}

private lemma mono (h : Fit H x a) (hle : y ≤ x) : Fit H y a :=
  ⟨h.nn,(Nat.cast_le.mpr hle).trans h.val⟩

private lemma of_log (ha : 0 ≤ a) (h : log x ≤ a*H) : Fit H x a := by
  refine ⟨ha,?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.cast_zero]; exact (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity)).mp h

private lemma of_const_log (hH : 1 ≤ H) (h : log x ≤ a) : Fit H x a :=
  let ha := (log_natCast_nonneg x).trans h
  of_log ha (h.trans (le_mul_of_one_le_right ha hH))

private lemma const (hH : 1 ≤ H) (x : ℕ) : Fit H x x := by
  exact ⟨Nat.cast_nonneg _,(le_mul_of_one_le_right (Nat.cast_nonneg _) hH).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))⟩

private lemma time (hH : 1 ≤ H) : Fit H (top H) 1 := by
  refine ⟨zero_le_one,?_⟩
  rw [one_mul,top]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hH)).le.trans (add_one_le_exp H)

private lemma base (_hH : 1 ≤ H) : Fit H 1 0 :=
  ⟨le_rfl,by simp⟩

private lemma mul (hx : Fit H x a) (hy : Fit H y b) : Fit H (x*y) (a+b) := by
  refine ⟨add_nonneg hx.nn hy.nn,?_⟩
  rw [Nat.cast_mul,add_mul,exp_add]
  exact mul_le_mul hx.val hy.val (Nat.cast_nonneg _) (exp_pos _).le

private lemma pow (hx : Fit H x a) (m : ℕ) : Fit H (x^m) (m*a) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hx.nn,?_⟩
  rw [Nat.cast_pow,mul_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hx.val m

private lemma add (hx : Fit H x a) (hy : Fit H y b) (hH : 1 ≤ H) :
    Fit H (x+y) (a+b+1) := by
  have h₀ := zero_le_one.trans hH
  have ha : a*H ≤ (a+b)*H :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy.nn) h₀
  have hb : b*H ≤ (a+b)*H :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx.nn) h₀
  refine ⟨add_nonneg (add_nonneg hx.nn hy.nn) zero_le_one,?_⟩
  rw [Nat.cast_add,add_mul,one_mul,exp_add]
  refine (add_le_add (hx.val.trans (exp_le_exp.mpr ha))
    (hy.val.trans (exp_le_exp.mpr hb))).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp H]) (exp_pos _).le

private lemma result (hx : Fit H x a) (hH : 1 ≤ H) : log x ≤ a*H := by
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · rw [Nat.cast_zero, log_zero]
    exact mul_nonneg hx.nn (zero_le_one.trans hH)
  exact (log_le_iff_le_exp (by positivity)).mpr hx.val

end Fit

private def dirSlope (k : ℕ) : ℝ :=
  (1+1) + (↑(data k+5:ℕ):ℝ)*(1+0+1)

private def tagSlope (k : ℕ) (X : ℝ) : ℝ :=
  ((↑(count X) + ((↑(9:ℕ):ℝ) + (1+1))) + (↑(data k+5:ℕ):ℝ)*(1+0+1) +
    dirSlope k + 1) + 0 + 1

private def probeSlope (k h c : ℕ) : ℝ :=
  let a := (↑(data k+5:ℕ):ℝ) * ((↑(2*10*(h+c+1):ℕ):ℝ) + 1 + 0 + 1) + (k:ℝ) + 1 + 1
  a + a + 1

/-- One coarse slope for the entire marked word format. It is chosen
before the height and the field; no lower bound on individual cardinalities
or uniformity in the already frozen channel count is required. -/
def fmtSlope (k h c : ℕ) (X G C' : ℝ) : ℝ :=
  tagSlope k X +
    ((X + (C' + (C' + G/2*X))) +
      (dirSlope k + (dirSlope k + (dirSlope k + probeSlope k h c))))

variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

private lemma length_fit (i : Fin 2) : Fit D.L (D.l i) 1 := by
  let j : Fin (count x₀) := ⟨0,count_pos x₀⟩
  have hl : ∀ i, D.l i ≤ D.K :=
    Fin.forall_fin_two.mpr ⟨u.window.sorted,le_rfl⟩
  refine Fit.mono (x:=D.ℓ j) (Fit.of_log zero_le_one ?_)
    ((hl i).trans (u.window.large j).le)
  refine (u.window.interval j).2.trans (mul_le_mul_of_nonneg_right ?_ u.Hpos.le)
  unfold high
  exact Real.exp_le_one_iff.mpr (by linarith only [u.bulk.hX])

private lemma extra_fit (i : Fin 2) : Fit D.L (D.U i) 1 :=
  (length_fit u i).mono (u.window.shape.extra_le i)

private lemma dir_fit : Fit D.L d₀ (dirSlope k) := by
  rw [card_dir]
  exact ((extra_fit u 0).mul (extra_fit u 1)).mul
    ((((Fit.time u.window.big).mono u.r_le).add (Fit.base u.window.big) u.window.big).pow _)

private lemma tag_fit :
    Fit D.L (Fintype.card (Tag (D.Label K × ↥(Cuts.orders k J₀)) (Dir D.U k r₀)))
      (tagSlope k x₀) := by
  have hH := u.window.big
  have hc := D.card_le K
  rw [Fintype.card_fin] at hc
  have hl := ((Fit.const hH (count x₀)).mul ((Fit.const hH 9).mul
    ((extra_fit u 0).mul (extra_fit u 1)))).mono hc
  have hj : J₀ ≤ T₀ := by have := u.plan.order; omega
  have ho := ((((Fit.time hH).mono hj).add (Fit.base hH) hH).pow (data k+5)).mono (Cuts.card_orders k J₀)
  simpa only [tagSlope,Tag,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] using
    (((hl.mul ho).add (dir_fit u) hH).add (Fit.base hH) hH)

private lemma probe_fit :
    Fit D.L (Fintype.card (Probe D.l η k B₀ C₀ T₀)) (probeSlope k B₀ C₀) := by
  have hH := u.window.big
  have hs : ∀ i, 0 < D.l i := fun i => (D.hU i).trans_le (u.window.shape.extra_le i)
  have hk := u.bulk.setup.hk
  have ht := ((Fit.const hH (2*10*(B₀+C₀+1))).mul (Fit.time hH)).add (Fit.base hH) hH
  have hp := ((((ht.pow (data k+5)).mul (Fit.const hH k)).mul (length_fit u 0)).mul (length_fit u 1))
  simp only [Probe,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  exact (hp.mono (card_support₁_le hs hk)).add (hp.mono (card_support₂_le hs hk)) hH

theorem format_linear [Finite α] [Finite E] [Finite δ] {C' : ℝ}
    (hx : log (Nat.card α) ≤ x₀) (hy : log (Nat.card δ) ≤ G/2*x₀)
    (hE : log (Nat.card E) ≤ C'*D.L) :
    log (Nat.card F₀) ≤ fmtSlope k B₀ C₀ x₀ G C'*D.L := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite δ
  let _ := Fintype.ofFinite E
  have hH := u.window.big
  have hc : 0 ≤ C' := nonneg_of_mul_nonneg_left ((log_natCast_nonneg _).trans hE) u.Hpos
  rw [Nat.card_eq_fintype_card] at hx hy hE ⊢
  have ha := Fit.of_const_log hH hx
  have hb := Fit.of_const_log hH hy
  have he := Fit.of_log hc hE
  have hd := dir_fit u
  have hp := probe_fit u
  have ht := tag_fit (K:=K) u
  apply Fit.result _ hH
  simpa only [fmtSlope,Fmt,Sheet,Fintype.card_prod,card_rect] using
    ht.mul ((ha.mul (he.mul (he.mul hb))).mul (hd.mul (hd.mul (hd.mul hp))))

end Singmaster.Price
