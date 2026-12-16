import Growing07.Price.Finite
import Growing07.Price.Lift
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y] {H : ColdPrice K}
open Real

/-!
Local transfer for the stack `U'` of comparison.tex. Temperatures are
chosen by an algebraic majorant for the exponential tail, avoiding any
asymptotic log subtraction. This incurs a factor m² within a margin of
exp(490 X); it also handles the prospective zero U in the same argument.
-/
variable {L : Layout Plane X} {M : Layout Plane Y} {s : Finset Plane}
  {U : X → K} {T V : Y → K} {a t d ε : ℝ} {v : FinPlace K}

/-- At one finite place the lift V need not be integral away from v.
In particular all maps live in K rather than a chosen completion. -/
lemma sample_transfer (P : H.Sample (RingHom.id K) t v)
    (ht : 0 < t) (ha : 0 ≤ a)
    (hs : s.Nonempty) (hM : M.supp ⊆ s) (hw : 0 < Flat.width s)
    (he : Flat.width s * exp (-(t * a - d) / Flat.width s) ≤ ε)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hn : T ≠ 0)
    (hV : L.Res U M V) (hE : M.Res T M (T - V))
    (herr : ∀ x, v.abv (T x - V x) ≤ exp (-a))
    (hu : H.val L U ≤ ↑(H.real M T - d)) :
    P.price.real M T - H.real M T ≤ ε - d := by
  have hv (x : Y) : P.av (V x) ≤ 1 := by
    have h := v.isNonarchimedean (T x) (-(T x - V x))
    rw [← sub_eq_add_neg, sub_sub_cancel, map_neg_eq_map] at h
    have h1 : v.abv (V x) ≤ 1 := h.trans (max_le (v.abv_le_one ⟨T x, hi x⟩)
      ((herr x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr ha))))
    rw [av_eq]
    exact Real.rpow_le_one (by positivity) h1 ht.le
  have hV' := (P.upper M hv).trans ((H.val_le_of_res hV).trans hu)
  have hE' := (sample_bound P ht M (T := T - V) herr).trans
    (add_le_add (H.val_le_of_res hE) le_rfl)
  rw [H.val_eq_real _ hn, ← WithBot.coe_add, show H.real M T + t * -a =
    H.real M T - d - (t * a - d) by ring] at hE'
  have h := val_add_small P.price hs hM hw hV' hE' he
  rw [add_sub_cancel, P.price.val_eq_real _ hn, WithBot.coe_le_coe] at h
  linarith

/-- Product-formula transfer over *all* places above each selected prime. -/
theorem Coherent.transfer (hH : Coherent H) {S : Finset Nat.Primes}
    (ht : 0 < t) (ha : 0 ≤ a)
    (hs : s.Nonempty) (hM : M.supp ⊆ s) (hw : 0 < Flat.width s)
    (he : Flat.width s * exp (-(t * a - d) / Flat.width s) ≤ ε)
    (hgap : t * Price.arch T < S.card * (d - ε))
    (hi : ∀ x, IsIntegral ℤ (T x)) (hn : T ≠ 0)
    (hm : ∀ v : FinPlace K, v.resPrime ∈ S → ∃ V : Y → K,
      L.Res U M V ∧ M.Res T M (T - V) ∧ ∀ x, v.abv (T x - V x) ≤ exp (-a)) :
    U ≠ 0 ∧ H.real M T - H.real L U < d := by
  have hlt : ↑(H.real M T - d) < H.val L U := by
    by_contra! hu
    obtain ⟨P, hP⟩ := hH.product M hn hi (above K S) ht
    change 0 ≤ ∑ v : ↥(above K S), v.val.place.weight *
      ((P v).price.real M T - H.real M T) + t * Price.arch T at hP
    have hb : ∑ v : ↥(above K S), v.val.place.weight *
        ((P v).price.real M T - H.real M T) ≤ S.card * (ε - d) := by
      rw [← sum_weight_above K S, ← Finset.sum_coe_sort (above K S), Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.place.weight_pos.le
      obtain ⟨V,hV,hE,herr⟩ := hm v.val (mem_above.mp v.property)
      exact sample_transfer (P v) ht ha hs hM hw he hi hn hV hE herr hu
    linarith only [hP,hb,hgap]
  have hnU : U ≠ 0 := by
    rintro rfl
    rw [H.val_zero] at hlt
    exact (not_lt_of_ge bot_le) hlt
  rw [H.val_eq_real _ hnU, WithBot.coe_lt_coe] at hlt
  exact ⟨hnU, by linarith⟩


/-- Explicit small loss for m copies (m real in this statement).
Only an archimedean upper bound via the displayed scalar inequality is
required; neither a prior positivity claim on log norms nor U ≠ 0. -/
theorem Coherent.cheap_extra (hH : Coherent H) {S : Finset Nat.Primes} {m : ℝ}
    (hm : 1 ≤ m) (ha : 0 < a)
    (hs : s.Nonempty) (hM : M.supp ⊆ s) (hw : 0 < Flat.width s)
    (hgap : 2 * m^2 * (2 * Flat.width s ^ 2 + 1) * Price.arch T < a * S.card)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hn : T ≠ 0)
    (hr : ∀ v : FinPlace K, v.resPrime ∈ S → ∃ V : Y → K,
      L.Res U M V ∧ M.Res T M (T - V) ∧ ∀ x, v.abv (T x - V x) ≤ exp (-a)) :
    U ≠ 0 ∧ m * (H.real M T - H.real L U) < 1 := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  let w := Flat.width s
  let t := m * (2 * w ^ 2 + 1) / a
  have ht : 0 < t := by unfold t; positivity
  have h1 : 2 * m * w ^ 2 ≤ t * a - 1 / m := by
    unfold t
    rw [div_mul_cancel₀ _ ha.ne']
    linarith only [hm, one_div_le_one_div_of_le zero_lt_one hm]
  have hd : 0 < t * a - 1 / m := lt_of_lt_of_le (by unfold w; positivity) h1
  have he : w * exp (-(t * a - 1 / m) / w) ≤ 1 / (2 * m) := by
    apply exp_tail_le hw hd le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    change w^2 ≤ _
    exact le_of_eq (by field_simp)
  have hgap' : t * Price.arch T < S.card * (1 / m - 1 / (2 * m)) := by
    unfold t w
    field_simp
    linarith only [hgap]
  obtain ⟨hu,h⟩ := hH.transfer ht ha.le hs hM hw he hgap' hi hn hr
  exact ⟨hu,(lt_div_iff₀' hp).mp h⟩


/-- Scalar constants of assembly.tex imply the comparison budget once X
is large compared with the (fixed) geometric width. -/
lemma local_gap {w B X₀ Λ m R : ℝ}
    (hB : 0 < B) (hX : 0 ≤ X₀)
    (hwide : 80 * (2 * w^2 + 1) < exp (290 * X₀))
    (hm : 0 ≤ m) (hm' : m ≤ exp (100 * X₀) + 1)
    (hr : exp (900 * X₀) ≤ R) (hΛ : Λ ≤ 5 * B) :
    2 * m^2 * (2 * w^2 + 1) * Λ < exp (-410 * X₀) * B / 2 * R := by
  have h : m ≤ 2 * exp (100 * X₀) := by
    linarith only [hm', one_le_exp_iff.mpr (show 0 ≤ 100 * X₀ by positivity)]
  calc
    _ ≤ 2 * m^2 * (2 * w^2 + 1) * (5 * B) :=
      mul_le_mul_of_nonneg_left hΛ (by positivity)
    _ ≤ 2 * (2 * exp (100 * X₀)) ^ 2 * (2 * w^2 + 1) * (5 * B) := by gcongr
    _ = 80 * (2 * w^2 + 1) * (exp (100 * X₀)^2 * B / 2) := by ring
    _ < exp (290 * X₀) * (exp (100 * X₀)^2 * B / 2) :=
      mul_lt_mul_of_pos_right hwide (by positivity)
    _ = exp (-410 * X₀) * B / 2 * exp (900 * X₀) := by
      rw [← mul_div_assoc, ← mul_assoc, sq, ← exp_add, ← exp_add,
        div_mul_eq_mul_div, mul_right_comm (exp _) B _, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

end Singmaster.Growing.Price
