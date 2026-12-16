import Growing07.Price.Stacks
import Growing07.Price.Arch

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real

variable {X A B K : Type} [Field K] [NumberField K] [Finite X]
  [Fintype A] [Finite B] {L : Layout Plane X} {M : Plane}
  {u : A → X → K} {c e : B → X → K} {s : Finset Plane}
  {H : ColdPrice K}

lemma word_size (X : Type) [Nonempty X] [Finite X] {m : ℕ} (hm : 0 < m) :
    log (Nat.card (Fin m × (Fin m → X))) = log m + m * log (Nat.card X) := by
  have hx : (Nat.card X : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_pow,
    log_mul (by positivity) (pow_ne_zero _ hx), log_pow]

omit [Finite X] [Fintype A] [Finite B] in
lemma word_entries {v : Place K} {α γ : ℝ}
    (hα : 0 ≤ α) (hu : ∀ i x, v.abv (u i x) ≤ exp α)
    (hc : ∀ j x, v.abv (c j x) ≤ exp γ) (m : ℕ) :
    ∀ z, v.abv (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c) z)
        ≤ exp (γ + m * α) :=
  markedTensor_abv m hα
    (fun _ => stack_bound hu (fun _ _ => by simpa using (exp_pos α).le))
    (fun _ => stack_bound (fun _ _ => by simpa using (exp_pos γ).le) hc)

/-- Use a place-dependent choice of the entire first or second true
block; choices are not made per component or per distinguished position.
The quantity α is the **per-letter** archimedean cost of U, including the
transport; g includes the true transport. -/
theorem Coherent.word (hH : Coherent H) {m : ℕ} {ζ h α γ : ℝ} {g : Place K → ℝ}
    (hL : L.supp ⊆ s) (hM : M ∈ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hb : 16 ≤ ζ * h)
    (hn : log (Nat.card (Fin m × (Fin m → (Tag A B × X)))) ≤ ζ * h / 8)
    (hα : 0 ≤ α) (hγ : γ + m * α ≤ 10 * h)
    (hu : ∀ v : Place K, ∀ i x, v.abv (u i x) ≤ exp (Gauge.arch v α))
    (hc : ∀ v : Place K, ∀ j x, v.abv (c j x) ≤ exp (Gauge.arch v γ))
    (hg : Gauge.Light g) (havg : Gauge.mean g + m * α ≤ -ζ * h / 2)
    (hsmall : ∀ v : Place K,
       (∀ j x, v.abv (c j x) ≤ exp (g v)) ∨ (∀ j x, v.abv (e j x) ≤ exp (g v)))
    (hprice : m * (H.real (stackL L M A B) (stack u (c - e)) -
      H.real (stackL L M A B) (stack u 0)) ≤ 1) :
    H.val (wave (stackL L M A B) M m)
      (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c)) ≤
      ↑(m * H.real (stackL L M A B) (stack u 0) + (1 + 300 * (Flat.width s + 1) / ζ)) := by
  have had := hg.add (Gauge.light_arch (P := Place K) ((m:ℝ) * α))
  have hav : Gauge.mean (fun v => g v + Gauge.arch v ((m:ℝ) * α)) ≤ -ζ * h / 2 := by
    rw [Gauge.mean_add hg (Gauge.light_arch _), Gauge.mean_arch]
    exact havg
  rw [← add_assoc, mul_comm 300]
  refine hH.menu ⟨M,hM⟩ (wave_supp _ (stackL_supp A B hL hM) hM)
    hζ hζ' hb hn had hav ?_ ?_
  · intro v z
    refine (word_entries (Gauge.arch_nonneg v hα) (hu v) (hc v) m z).trans
      (exp_le_exp.mpr ?_)
    rw [← Gauge.arch_const_mul, ← Gauge.arch_add]
    exact Gauge.arch_mono _ hγ
  intro v
  obtain ⟨r, hr, hE⟩ : ∃ r : B → X → K, (c = r ∨ c - r = c - e) ∧
      ∀ j x, v.abv (r j x) ≤ exp (g v) := by
    rcases hsmall v with h|h
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨e, Or.inr rfl, h⟩
  refine ⟨markedTensor m (stack u 0) (stack 0 c - stack 0 r), ?_, ?_⟩
  · exact (marked_stack_diff H m hr).trans (WithBot.coe_le_coe.mpr (by
      simpa only [mul_sub, sub_le_iff_le_add', add_comm] using hprice))
  · rw [markedTensor_sub, sub_sub_cancel, Gauge.arch_const_mul]
    exact word_entries (Gauge.arch_nonneg v hα) (hu v) hE m


omit [Finite X] [Fintype A] [Finite B] in
/-- A concrete two-option menu. Use the *first* probe at infinity and
the *second* one everywhere finite; the required place average is
exactly the difference of the two stated real numbers. No nonvanishing
or arbitrary maximum selection on arrays is needed. -/
theorem two_probe_menu {N : ℕ} (hn : N ≠ 0) {β : ℝ}
    (hc : ∀ v : InfinitePlace K, ∀ j x, v (c j x) ≤ exp β)
    (he : ∀ j x, ∃ z : 𝓞 K, e j x = (N : K) * z) :
    ∃ g : Place K → ℝ, Gauge.Light g ∧ Gauge.mean g = β - log N ∧
      ∀ v : Place K, (∀ j x, v.abv (c j x) ≤ exp (g v)) ∨
        (∀ j x, v.abv (e j x) ≤ exp (g v)) := by
  have hlog : Gauge.Light (fun v : Place K => log (v.abv (N : K))) :=
    Place.hasFiniteSupport_log _
  refine ⟨fun v => log (v.abv (N : K)) + Gauge.arch v (β - log N),
    hlog.add (Gauge.light_arch _), ?_, ?_⟩
  · rw [Gauge.mean_add hlog (Gauge.light_arch _), Gauge.mean_arch, Gauge.mean_place,
      Place.product_formula, zero_add]
  dsimp only
  rintro (v|v)
  · left
    intro j x
    rw [Gauge.arch_eq ((Gauge.isArch_place _).mpr (Place.isInf_inf _)),
      show (Place.inf v).abv (N : K) = N from v.map_natCast _, add_sub_cancel]
    exact hc v j x
  right
  intro j x
  obtain ⟨z,hz⟩ := he j x
  have hp : 0 < (Place.fin v).abv (N : K) :=
    (Place.fin v).abv.pos (Nat.cast_ne_zero.mpr hn)
  rw [hz, map_mul, Gauge.arch_eq_zero ((Gauge.isArch_place _).not.mpr
    (Place.not_isInf_fin _)), add_zero, exp_log hp]
  exact mul_le_of_le_one_right hp.le (v.abv_le_one _)

/-- Direct characteristic-zero estimate with the exact assembly data.
The main budget is β - log N, after including the true transport;
there are at most m₀ auxiliary letters across every word. -/
theorem Coherent.word_of_divisible (hH : Coherent H) {m m₀ N : ℕ}
    {ζ h α β : ℝ} (hm : m ≤ m₀)
    (hL : L.supp ⊆ s) (hM : M ∈ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hb : 16 ≤ ζ * h)
    (hn : log (Nat.card (Fin m × (Fin m → (Tag A B × X)))) ≤ ζ * h / 8)
    (hα : 0 ≤ α) (hβ : β + m₀ * α ≤ 10 * h)
    (hi : ∀ i x, IsIntegral ℤ (u i x)) (hj : ∀ j x, IsIntegral ℤ (c j x))
    (hu : ∀ v : InfinitePlace K, ∀ i x, v (u i x) ≤ exp α)
    (hc : ∀ v : InfinitePlace K, ∀ j x, v (c j x) ≤ exp β)
    (hnz : N ≠ 0) (he : ∀ j x, ∃ z : 𝓞 K, e j x = (N : K) * z)
    (havg : β - log N + m₀ * α ≤ -ζ * h / 2)
    (hprice : m₀ * (H.real (stackL L M A B) (stack u (c - e)) -
      H.real (stackL L M A B) (stack u 0)) < 1) :
    H.val (wave (stackL L M A B) M m)
      (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c)) ≤
      ↑(m * H.real (stackL L M A B) (stack u 0) + (1 + 300 * (Flat.width s + 1) / ζ)) := by
  obtain ⟨g,hg,hmean,hsmall⟩ := two_probe_menu hnz hc he
  have hm' : (m:ℝ) ≤ m₀ := by exact_mod_cast hm
  have hcost := mul_le_mul_of_nonneg_right hm' hα
  refine hH.word hL hM hζ hζ' hb hn hα ((add_le_add le_rfl hcost).trans hβ)
    ?_ ?_ hg (by rw [hmean]; exact (add_le_add le_rfl hcost).trans havg) hsmall ?_
  · exact fun v i => arch_all_places (hi i) (fun w => hu w i) v
  · exact fun v j => arch_all_places (hj j) (fun w => hc w j) v
  · by_cases h : 0 ≤ H.real (stackL L M A B) (stack u (c - e)) -
        H.real (stackL L M A B) (stack u 0)
    · exact (mul_le_mul_of_nonneg_right hm' h).trans hprice.le
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp h).le).trans zero_le_one

end Singmaster.Growing.Price
