import Growing07.Price.Recovery

/-!
# Scalar hypotheses for local and word comparison

Here TH means T * log N and Ξ the rescaled height; ζ * Ξ is a small
fraction of TH. The fixed C bounds both transported *differences* in units
of TH. logN is the log of the actual common integer divisor, e.g.
log (N ^ (D₀ * (T - 3*J))). logFmt is for one letter, before marking.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real

structure Budget (w X TH Ξ ζ C α β logN logFmt : ℝ) (m₀ R : ℕ) : Prop where
  hx : 0 ≤ X
  ht : 0 < TH
  hw : 0 < w
  hc : 1 ≤ C
  hz : 0 < ζ
  hz' : ζ ≤ 1
  hzT : ζ * Ξ ≤ TH
  hΞ : 16 ≤ ζ/2 * Ξ
  hwide : 16 * (2*w^2+1) * (C+1) < exp (290*X)
  hm : 1 ≤ m₀
  hm' : (m₀:ℝ) ≤ 2 * exp (100*X)
  hr : exp (900*X) ≤ R
  hsize : m₀ * (1 + logFmt) ≤ ζ/2 * Ξ / 8
  hα : 0 ≤ α
  hα' : α ≤ C * TH
  hβ : β + m₀ * α ≤ 10 * Ξ
  havg : β - logN + m₀ * α ≤ -ζ * Ξ / 2

variable {w X TH Ξ ζ C α β logN logFmt : ℝ} {m₀ R : ℕ}

lemma size_of_linear {H X' C' : ℝ} {T : ℕ}
    (h : 1 ≤ H) (hsize : X' ≤ C' * H)
    (ht : 1600 * m₀ * (1+C') ≤ T) (he : ζ * Ξ = T * H / 100) :
    m₀ * (1+X') ≤ ζ/2 * Ξ / 8 := by
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one h
  have hm₀ := mul_le_mul_of_nonneg_left (add_le_add h hsize) (Nat.cast_nonneg (α:=ℝ) m₀)
  have ht' := mul_le_mul_of_nonneg_right ht hp.le
  linarith only [he,hm₀,ht']

lemma precision_of_bits {H T ℓ : ℝ} {bits : ℕ}
    (hH : 0 < H)
    (hb : exp (-10*X) * T / 2 ≤ bits)
    (hl : exp (-400*X) * H ≤ ℓ) :
    exp (-410*X) * (T*H) / 2 ≤ bits * ℓ := by
  refine le_trans ?_ (mul_le_mul hb hl (by positivity) (by positivity))
  rw [show -410 * X = -10*X + -400*X by ring, exp_add]
  exact le_of_eq (by ring)

theorem Budget.localGap (b : Budget w X TH Ξ ζ C α β logN logFmt m₀ R)
    {Λ : ℝ} (hΛ : Λ ≤ (C+1)*TH) :
    2 * (m₀:ℝ)^2 * (2*w^2+1) * Λ < exp (-410*X) * TH / 2 * R := by
  have h := b.ht
  have hc : 0 ≤ C := zero_le_one.trans b.hc
  have hm := b.hm'
  calc
    _ ≤ 2 * (m₀:ℝ)^2 * (2*w^2+1) * ((C+1)*TH) :=
      mul_le_mul_of_nonneg_left hΛ (by positivity)
    _ ≤ 2 * (2 * exp (100*X))^2 * (2*w^2+1) * ((C+1)*TH) := by gcongr
    _ = 16 * (2*w^2+1) * (C+1) * (exp (100*X)^2 * TH / 2) := by ring
    _ < exp (290*X) * (exp (100*X)^2 * TH / 2) :=
      mul_lt_mul_of_pos_right b.hwide (by positivity)
    _ = exp (-410*X) * TH / 2 * exp (900*X) := by
      rw [← mul_div_assoc, ← mul_assoc, sq, ← exp_add, ← exp_add,
        div_mul_eq_mul_div, mul_right_comm (exp _) TH _, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left b.hr (by positivity)

variable {K Y A B : Type} [Field K] [NumberField K] [Finite Y] [Finite A] [Finite B]

theorem Budget.arch (b : Budget w X TH Ξ ζ C α β logN (log (Nat.card (Tag A B × Y))) m₀ R)
    {u : A → Y → K} {d : B → Y → K} (hd : d ≠ 0)
    (hu : ∀ v : InfinitePlace K, ∀ i x, v (u i x) ≤ exp α)
    (hv : ∀ v : InfinitePlace K, ∀ j x, v (d j x) ≤ exp (C*TH)) :
    Price.arch (stack u d) ≤ (C+1)*TH := by
  have hh : ∀ v : InfinitePlace K, ∀ x, v (stack u d x) ≤ exp (C*TH) := by
    rintro v ⟨_|(i|j),x⟩
    · simpa [stack] using (exp_pos (C*TH)).le
    · exact (hu v _ _).trans (exp_le_exp.mpr b.hα')
    · exact hv v j x
  have hlog := log_natCast_nonneg (Nat.card (Tag A B × Y))
  have hm : 1 ≤ (m₀:ℝ) := by exact_mod_cast b.hm
  have ht := b.ht
  have hsz := (le_mul_of_one_le_left (by linarith only [hlog] :
    0 ≤ 1 + log (Nat.card (Tag A B × Y))) hm).trans b.hsize
  refine le_trans (arch_bound (stack_ne_zero u hd) hh) ?_
  linarith only [hsz,b.hzT,ht]

lemma Budget.wordSize {Y : Type} [Finite Y] [Nonempty Y] {m : ℕ}
    (b : Budget w X TH Ξ ζ C α β logN (log (Nat.card Y)) m₀ R)
    (h : 0 < m) (hm : m ≤ m₀) :
    log (Nat.card (Fin m × (Fin m → Y))) ≤ ζ/2 * Ξ / 8 := by
  rw [word_size Y h]
  refine le_trans ?_ b.hsize
  have hm' : (m:ℝ) ≤ m₀ := by exact_mod_cast hm
  calc
    _ ≤ m * (1 + log (Nat.card Y)) := by
      have hp := log_le_sub_one_of_pos (by positivity : 0 < (m : ℝ))
      linarith only [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (add_nonneg zero_le_one (log_natCast_nonneg _))

end Singmaster.Growing.Price
