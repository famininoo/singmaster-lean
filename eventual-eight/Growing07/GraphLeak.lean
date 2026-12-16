import Growing07.GraphCartier
import OAI.NumberTheory.ABC.Transport.HermiteLeakage

/-! Application of the general Line.rank_bound from OpenAI/math
ABC/Transport/HermiteLeakage (Apache-2.0; see OAI-LICENSE.txt).
We allow arbitrary Witt masks and any polynomial axis degree. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport
open scoped Classical Matrix
variable {σ : Type} {p s E D ν m q : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable {d d' ε a ω : ℝ}
local notation "P" => (p:ℝ)^(s-1)
local notation "V" => largeMonomials σ s p ((D:ℝ)*P)
local notation "B" => smallMonomials σ s p (d*P)
local notation "B'" => smallMonomials σ s p (d'*P)
variable {u : ZMod p → G σ s (W p s (ZMod p))}

omit [NeZero s] [Fact p.Prime] [Fintype σ] in
theorem small_power_bound {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (h : 2*n*t ≤ 1) :
    (1+t)^n ≤ 1+2*n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at h ⊢
    have hx : 2*n*t ≤ 1 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hx) (by positivity : 0 ≤ 1+t)).trans
    linarith only [mul_le_mul_of_nonneg_right hx ht]

omit [NeZero s] in
theorem small_incl (h : d ≤ d') :
    smallMonomials σ s p (d*P) ⊆ smallMonomials σ s p (d'*P) :=
  fun _ hm => mem_smallMonomials.mpr ((mem_smallMonomials.mp hm).trans
    (mul_le_mul_of_nonneg_right h (by positivity)))

theorem raw_line_rank (H : Path E u) (hE : 0 < E)
    (hν : d + ν ≤ d') (hD : s*d' ≤ D)
    (hg : ((B').card:ℝ) ≤ (1+ε)*(B).card) (hm : m ≤ p) (z : ZMod p) :
    ((discrepancy (fun j : Hermite.Slot m ν => frame V B (u j.1.val))
      (fun i => frame V B (u (z + i.1.val))) (Hermite.matrix z)).rank : ℝ) ≤
      (2*ε*(m*ν : ℝ) + (E:ℝ)*D) * ((B).card:ℝ) := by
  have ht : B' ⊆ V := tests_subset (by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hD (by positivity))
  have hsmall : B ⊆ B' := small_incl ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hν)
  have hw (i : ↥B) :
      Extends E d u (0:ℤ) ((frame V B (u ((0:ℤ):ZMod p))).col i) := by
    apply H.interpolate hE
    rw [←frame_range]
    exact ⟨_, Matrix.mulVec_single_one _ i⟩
  choose w wd we ws using hw
  let L : Hermite.Line (ZMod p) (↥V) (↥B) ν (E*D) ε :=
    { F := fun x => frame V B (u x)
      π := tests V B (ZMod p)
      left_inv := fun _ => tests_frame (hsmall.trans ht) _
      plus := fun x => packetSpan V B' (u x)
      sub := fun x => by rw [frame_range]; exact packetSpan_mono hsmall V (u x)
      size := fun x => by rw [finrank_packetSpan ht,Fintype.card_coe]; exact hg
      w := w
      degree := wd
      constantCoeff := fun i v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero,Matrix.col_apply] using we i v
      samples := fun i x j hj => by
        have hj' : (j:ℝ)+1 ≤ ν := by exact_mod_cast hj
        exact packetSpan_mono (small_incl (by linarith only [hν,hj'])) _ _ (ws i x j) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro i j e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at hv
    exact Fin.ext hv
  simpa only [L,Int.cast_natCast,Int.cast_add,ZMod.natCast_zmod_val,Nat.cast_mul,
    Fintype.card_coe] using L.rank_bound m (z.val:ℤ) hinj

local notation "W₀" => Fintype.card (Slot σ s)

theorem aperture_growth (ha : 0 < a) (hq : 0 < q) (hω : 0 ≤ ω)
    (hs : 4*W₀*ω ≤ a) (hb : (W₀:ℝ) ≤ ω*q) :
    ((smallMonomials σ s p ((a+ω)*q*P)).card:ℝ) ≤
      (1+4*W₀*ω/a) * (smallMonomials σ s p (a*q*P)).card := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hm : (W₀:ℝ)/q ≤ ω := (div_le_iff₀ hq').mpr hb
  have ht : 0 ≤ (ω+(W₀:ℝ)/q)/a := by positivity
  have h' : 2*W₀*((ω+(W₀:ℝ)/q)/a) ≤ 4*W₀*ω/a := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ha.le
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) W₀)]
  have hy := h'.trans ((div_le_one ha).mpr hs)
  have hL : 0 < ((smallMonomials σ s p (a*q*P)).card:ℝ) := by
    exact_mod_cast smallMonomials_card_pos (σ:=σ) (s:=s) (p:=p) (d:=a*q*P) (by positivity)
  rw [←div_le_iff₀ hL]
  exact (smallMonomials_card_growth ha hq' hω).trans
    ((small_power_bound W₀ ht hy).trans (by gcongr))

local notation "M" => (4 * s^2 * q : ℕ)
local notation "V₁" => largeMonomials σ s p ((M:ℝ)*P)
local notation "B₁" => smallMonomials σ s p (a*q*P)

theorem primitive_rank (H : Path E u) (hE : 0 < E) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hq : 0 < q) (hω : 0 ≤ ω) (hs : 4*W₀*ω ≤ a) (hb : (W₀:ℝ) ≤ ω*q)
    (hm : m ≤ p) (hν : (ν:ℝ) ≤ ω*q) (he : E*(M:ℝ) ≤ ω*(m*ν))
    (z : ZMod p) :
    ((discrepancy (fun j : Hermite.Slot m ν => frame V₁ B₁ (u j.1.val))
      (fun i => frame V₁ B₁ (u (z + i.1.val))) (Hermite.matrix z)).rank : ℝ) ≤
      (8*W₀*ω/a+ω)*(m*ν)*(B₁).card := by
  have hW : (1:ℝ) ≤ W₀ := by exact_mod_cast (slot_card_pos (σ:=σ) (s:=s) : 1 ≤ W₀)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)
  have hω' : ω ≤ 1/4 := by
    linarith only [hs,ha',hω,mul_le_mul_of_nonneg_right hW hω]
  have hD : s*((a+ω)*q) ≤ (M:ℝ) := by
    push_cast
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha' hω') (Nat.cast_nonneg s)]
  have hi := raw_line_rank (m:=m) (ν:=ν) (ε:=4*W₀*ω/a) H hE (d:=a*q) (d':=(a+ω)*q) (D:=M)
    (by linarith only [hν]) hD (aperture_growth (p:=p) (σ:=σ) (s:=s) ha hq hω hs hb) hm z
  refine hi.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (add_le_add_right he _).trans (le_of_eq (by ring))

end Singmaster.Growing.Graph
