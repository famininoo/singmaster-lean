module
public import Growing07.Price.Agree
import all OAI.NumberTheory.ABC.Cost.UpperRecovery
import all OAI.NumberTheory.ABC.Cost.UpperLift
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {X K : Type} [Field K] [NumberField K] {H : ColdPrice K}

/-!
Effective comparison between any two integral lifts. The error may be
chosen arbitrarily small. The cost associated with the kernel of the
residue map has a margin δ beyond the whole log-format cost. We use actual
`ABC.Cost.Lift.upperPrice` certificates; intermediate restriction/wire
formats do not incur size bounds. Parts of the error and wire calculations
are adapted from openai/math, d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/ABC/Cost/UpperLift.lean (Apache-2.0), with an explicit
small-error margin and a new arbitrary-weight joint Jensen rule.
-/

open Real
variable {F : Type} [Field F] {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
  {w δ ε : ℝ} {n : ℕ}

public lemma exp_tail_le {r : ℝ} (hr : 0 < r) (hd : 0 < δ) (hw : r ≤ w)
    (h : w ^ 2 ≤ ε * δ) : r * exp (-δ / r) ≤ ε := by
  have h₁ : 0 < δ / r := div_pos hd hr
  rw [neg_div, exp_neg, ← div_eq_mul_inv]
  calc
    _ ≤ r / (δ / r) := div_le_div_of_nonneg_left hr.le h₁
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    _ = r ^ 2 / δ := by rw [div_div_eq_mul_div, pow_two]
    _ ≤ ε := (div_le_iff₀ hd).mpr ((pow_le_pow_left₀ hr.le hw 2).trans h)

variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)
  (unit : ∀ x, red x ≠ 0 → P.av (ιₐ K x) = 1)
  (small : ∀ x, red x = 0 → logBot (P.av (ιₐ K x)) ≤ ↑(-(w * log n) - δ))
  (hw : 0 ≤ w) (hd : 0 < δ) (hε : 0 ≤ ε) (h : w ^ 2 ≤ ε * δ)

include small hw in
private lemma sub_cost [Finite X] {L : Layout Plane X} {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hsw : Flat.width s ≤ w) (hn : Nat.card X ≤ n)
    {T U : X → 𝓞 K} (he : red ∘ T = red ∘ U) :
    P.price.val L ((ιₐ K ∘ T) - (ιₐ K ∘ U)) ≤ ↑(-δ) := by
  have hlog : log (Nat.card X) ≤ log n := by
    by_cases hz : Nat.card X = 0
    · rw [hz, Nat.cast_zero, log_zero]; exact log_natCast_nonneg _
    exact log_le_log (by positivity) (by exact_mod_cast hn)
  refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w * log n) - δ)) hs hL ?_) ?_
  · intro x
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub]
    exact small _ (by rw [map_sub, sub_eq_zero]; exact congrFun he x)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [mul_le_mul hsw hlog (log_natCast_nonneg _) hw]

include unit small hw hd hε h in
private lemma lift_cost [Finite X] {L : Layout Plane X} {s : Finset Plane}
    {c : ℝ} {T : X → 𝓞 K} (hnz : red ∘ T ≠ 0)
    (hc : (Lift.upperPrice P surj).Cheap L (red ∘ T) c)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hsw : Flat.width s ≤ w) (hn : Nat.card X ≤ n) :
    P.price.val L (ιₐ K ∘ T) ≤ ↑(c + ε) := by
  obtain ⟨U, he, hu⟩ := hc
  have hu₀ := Lift.val_nonneg P unit L (he.symm ▸ hnz : red ∘ U ≠ 0)
  have h₀ : 0 ≤ c := WithBot.coe_le_coe.mp (hu₀.trans hu)
  have herr := sub_cost P small hw hs hL hsw hn he.symm
  rw [← sub_add_cancel (ιₐ K ∘ T) (ιₐ K ∘ U), add_comm]
  rcases (P.price.width_nonneg s hs).eq_or_lt with hz|hp
  · refine le_trans (P.price.val_add_le hs hL _ _) ?_
    rw [← hz, zero_mul, WithBot.coe_zero, add_zero]
    exact max_le (hu.trans (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hε)))
      (herr.trans (WithBot.coe_le_coe.mpr (by linarith only [hd,h₀,hε])))
  · exact val_add_small P.price hs hL hp hu
      (herr.trans (WithBot.coe_le_coe.mpr (by linarith only [h₀])))
      (exp_tail_le hp hd hsw h)


/-- Approximate joint Jensen rule for arbitrary finite sets of placements,
including the non-dyadic coefficients in the four cuts. Only the endpoint
supports, not the union of their convex hulls, are charged. -/
@[expose] public def Barycentric (R : UpperPrice F) (w : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {X I J : Type} [Finite X] [Fintype J] {L : Layout I X} {Y : X → F}
    {z : J → I → Plane} {c b : J → ℝ} {S : J → Finset Plane},
    (∀ j, 0 ≤ c j) → (∑ j, c j) = 1 →
    (∀ j, R.Cheap (L.map (z j)) Y (b j)) →
    (∀ j, (S j).Nonempty) → (∀ j, (L.map (z j)).supp ⊆ S j) →
    (∀ j, Flat.width (S j) ≤ w) → Nat.card X ≤ n →
    R.Cheap (L.map (∑ j, c j • z j)) Y ((∑ j, c j * b j) + ε)

/-- Recovery for a fixed focus tensor, tensored with any varying wire. -/
@[expose] public def RecoversWire (R : UpperPrice F) (w : ℝ) (n : ℕ) (ε : ℝ)
    (H : ColdPrice K) (red : 𝓞 K →+* F) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ} {s : Finset Plane},
    R.Cheap (L.prod (Layout.wire a b Y)) (tmul (red ∘ T) (wire Y F)) c →
    s.Nonempty → L.supp ⊆ s → a ∈ s → b ∈ s →
    Flat.width s ≤ w → Nat.card X * (Nat.card Y)^2 ≤ n →
    H.val L (ιₐ K ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ) ≤ ↑(c + ε)

/-- A single price for all reductions, placements and fixed focus tensors.
The exact upper rules for products, wires, sums, and restrictions are
already fields of `UpperPrice`; their application costs no ε. -/
public structure Simultaneous (R : UpperPrice F) (w : ℝ) (n : ℕ) (ε : ℝ)
    (H : ColdPrice K) (red : 𝓞 K →+* F) {I : Type} {X : I → Type}
    [∀ i, Finite (X i)] (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → 𝓞 K) : Prop where
  bary : Barycentric R w n ε
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M (ιₐ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover (i : I) : RecoversWire R w n ε H red (L i) (T i)

include unit small hw hd hε h in
private lemma bary_lift : Barycentric (Lift.upperPrice P surj) w n ε := by
  intro X I J _ _ L Y z c b S hc hc₁ hb hs hL hsw hn
  rcases eq_or_ne Y 0 with rfl|hy
  · exact (Lift.upperPrice P surj).zero ..
  choose T hT using fun x => surj (Y x)
  have he : red ∘ T = Y := funext hT
  subst Y
  refine ⟨T, rfl, ?_⟩
  rcases eq_or_ne (ιₐ K ∘ T) 0 with hz|hz
  · simp [hz]
  rw [P.price.val_eq_real _ hz, WithBot.coe_le_coe]
  refine le_trans ((P.price.convexOn_real L (ιₐ K ∘ T)).map_sum_le
    (fun i _ => hc i) hc₁ (fun j _ => Set.mem_univ (z j))) ?_
  calc
    _ ≤ ∑ j, c j * (b j + ε) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)
      have hu := lift_cost P surj unit small hw hd hε h hy (hb j) (hs j) (hL j) (hsw j) hn
      rwa [P.price.val_eq_real _ hz, WithBot.coe_le_coe] at hu
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc₁, one_mul]

include unit small hw hd hε h in
private lemma recover_lift [Finite X] {L : Layout Plane X} {T : X → 𝓞 K}
    (hnz : ιₐ K ∘ T ≠ 0 → red ∘ T ≠ 0)
    (close : H.val L (ιₐ K ∘ T) ≤ P.price.val L (ιₐ K ∘ T) + ↑ε) :
    RecoversWire (Lift.upperPrice P surj) w n (ε + ε) H red L T := by
  intro Y _ _ a b c s hc hs hL ha hb hsw hn
  by_cases hz : ιₐ K ∘ T = 0
  · simp [hz]
  have hwire : tmul (red ∘ T) (wire Y F) ≠ 0 := by
    refine tmul_ne_zero (hnz hz) ?_
    exact Function.ne_iff.mpr ⟨(Classical.ofNonempty, Classical.ofNonempty), by simp [wire]⟩
  have hsup : (L.prod (Layout.wire a b Y)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hL <|
      (Layout.supp_prod ..).trans <| Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
  rw [← Lift.comp_wire red, ← Lift.comp_tmul] at hc hwire
  have hv := lift_cost P surj unit small hw hd hε h hwire hc hs hsup hsw
    (by simpa [Nat.card_prod, sq] using hn)
  rw [Lift.comp_tmul, Lift.comp_wire, P.price.val_tmul, price_val_wire] at hv
  refine le_trans (add_le_add close le_rfl) ?_
  rw [add_right_comm, ← add_assoc c, WithBot.coe_add (c + ε) ε]
  exact add_le_add hv le_rfl


include unit small hw hd hε h surj in
private lemma simultaneous_lift {I : Type} {Y : I → Type} [∀ i, Finite (Y i)]
    (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)
    (hnz : ∀ i, ιₐ K ∘ T i ≠ 0 → red ∘ T i ≠ 0)
    (close : ∀ i, H.val (L i) (ιₐ K ∘ T i) ≤ P.price.val (L i) (ιₐ K ∘ T i) + ↑ε) :
    ∃ R, Simultaneous R w n (ε + ε) H red L T := by
  refine ⟨Lift.upperPrice P surj, ?_, ?_, fun i =>
    recover_lift P surj unit small hw hd hε h (hnz i) (close i)⟩
  · intro X J J' _ _ M Y z c b S hc hc₁ hb hs hL hsw hn
    exact (bary_lift P surj unit small hw hd hε h hc hc₁ hb hs hL hsw hn).mono
      (add_le_add le_rfl (le_add_of_nonneg_right hε))
  · intro Z _ M U c hc
    exact ⟨U, rfl, (P.upper M (fun _ => Lift.av_le_one P _)).trans hc⟩


section Transfer

variable {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
  (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)

/-- Residue comparison, uniformly over all large rational primes and
all degree-one reductions. The format cap is `p^D`; all endpoint widths
at which Jensen/recovery is invoked must be at most `w`. -/
public theorem Coherent.eventually_simultaneous (hH : Coherent H)
    {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p),
      ∃ R, Simultaneous R w (p^D) ε H ρ L T := by
  let t := (w * D + 1) * (Module.finrank ℚ K : ℝ)
  have htemp : 0 < w * D + 1 := by positivity
  have ht : 0 < t := mul_pos htemp (by exact_mod_cast Module.finrank_pos)
  have he : 0 < ε / 2 := by positivity
  have hevent := (hH.cofinite_sample_list L T ht he).and
    (eventually_all.mpr (fun i => eventually_unit_entry (T i)))
  have hall := hevent.filter_mono (comap_cofinite_le fun v => v.resPrime.val)
  have hfin := eventually_comap.mp hall
  rw [Nat.cofinite_eq_atTop] at hfin
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (w ^ 2 / (ε / 2)))
  filter_upwards [hfin, eventually_ge_atTop N] with p hp hpN _ ρ
  have hprime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker ρ := by simp
  have hbot : RingHom.ker ρ ≠ ⊥ := by
    intro heq
    rw [heq, Ideal.mem_bot] at pmem
    exact hprime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime ρ, hbot⟩
  have hres : v.resPrime.val = p := (v.prime_mem_iff _ hprime).mp pmem
  have ker (x) : ρ x = 0 ↔ x ∈ v.asIdeal := Iff.rfl
  obtain ⟨⟨P, hP⟩, hu⟩ := hp v hres
  have hd : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hprime.one_lt)
  have hsq : w ^ 2 ≤ ε / 2 * log p := by
    apply (div_le_iff₀' he).mp
    exact (le_log_iff_exp_le (by exact_mod_cast hprime.pos)).mpr
      (hN.le.trans (by exact_mod_cast hpN))
  have hnz (i) (h : ιₐ K ∘ T i ≠ 0) : ρ ∘ T i ≠ 0 := by
    obtain ⟨x, hx⟩ := hu i h
    exact Function.ne_iff.mpr ⟨x, (ker _).not.mpr hx⟩
  rw [← add_halves ε]
  refine simultaneous_lift P (ZMod.ringHom_surjective ρ) ?_ ?_ hw hd he.le hsq L T hnz hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((ker x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    have hdeg : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    have hh : (w * D + 1) * (1:ℕ) * v.e ≤ t := by
      rw [Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) htemp.le
    have hsmall := log_av_le H P ht (D := 1) (w := w * D + 1) hh x ((ker x).mp hx)
    rw [hres, pow_one] at hsmall
    rw [Nat.cast_pow, log_pow]
    convert hsmall using 2
    ring

end Transfer

end Singmaster.Growing.Price
