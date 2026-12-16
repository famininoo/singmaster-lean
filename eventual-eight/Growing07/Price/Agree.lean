module
public import Growing07.Price.Geom
import all OAI.NumberTheory.ABC.Cost.UpperRecovery
import all OAI.NumberTheory.ABC.Cost.UpperLift
/-!
One sample for the entire finite list, with an arbitrary prescribed positive
error rather than the additive unit in `ABC.Cost.eventually_close`.
We first take powers of one product; all deficits in that same sample are
nonnegative. `import all` is needed only for the upstream internal lemmas.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {X K : Type} [Field K] [NumberField K] {H : ColdPrice K}

variable {t ε : ℝ}

/-- An arbitrary prescribed tolerance at a fixed temperature. -/
public theorem Coherent.cofinite_sample (hH : Coherent H) [Finite X]
    (L : Layout Plane X) (T : X → K) (hi : ∀ x, IsIntegral ℤ (T x))
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + ↑ε := by
  rcases eq_or_ne T 0 with rfl|hn
  · exact .of_forall fun v => ⟨(ColdPrice.ProductFormulaAt.sample_nonempty hH.product ht v).some, by simp⟩
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / ε)
  have hn'' : 1 < (n:ℝ) * ε := (div_lt_iff₀ hε).mp hn'
  have hn₀ := (one_div_pos.mpr hε).trans hn'
  have hip : ∀ x, IsIntegral ℤ (tpow T n x) := fun x => IsIntegral.prod _ (fun i _ => hi _)
  filter_upwards [eventually_close H hH.product (L.pow n) hip ht] with v hv
  obtain ⟨P, hp⟩ := hv
  refine ⟨P, ?_⟩
  rw [H.val_tpow, P.price.val_tpow, H.val_eq_real L hn, P.price.val_eq_real L hn,
    ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_one, ← WithBot.coe_add,
    WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at hp
  rw [H.val_eq_real L hn, P.price.val_eq_real L hn, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (mul_le_mul_iff_right₀ hn₀).mp (by rw [mul_add]; exact hp.trans (by gcongr))

variable {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
  (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)

private theorem close_list_nz (hH : Coherent H)
    (hn : ∀ i, ιₐ K ∘ T i ≠ 0) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v, ∀ i,
      H.val (L i) (ιₐ K ∘ T i) ≤ P.price.val (L i) (ιₐ K ∘ T i) + ↑ε := by
  let A := fun i => (ιₐ K) ∘ T i
  have hi : ∀ x, IsIntegral ℤ (tpi A x) :=
    fun x => IsIntegral.prod _ (fun i _ => (T i (x i)).property)
  filter_upwards [hH.cofinite_sample (Layout.pi L) (tpi A) hi ht hε] with v hv
  obtain ⟨P, hp⟩ := hv
  rw [H.val_eq_real _ (tpi_ne_zero hn), P.price.val_eq_real _ (tpi_ne_zero hn),
    H.real_tpi _ hn, P.price.real_tpi _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hp
  let d (i) := H.real (L i) (A i) - P.price.real (L i) (A i)
  have hd (i) : 0 ≤ d i := by
    have hu := P.upper (L i) (T := A i) (fun x => Lift.av_le_one P _)
    rw [H.val_eq_real _ (hn i), P.price.val_eq_real _ (hn i), WithBot.coe_le_coe] at hu
    exact sub_nonneg.mpr hu
  have hd₁ : (∑ i, d i) ≤ ε := by
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_le_iff_le_add'.mpr hp
  refine ⟨P, fun i => ?_⟩
  rw [H.val_eq_real _ (hn i), P.price.val_eq_real _ (hn i), ← WithBot.coe_add,
    WithBot.coe_le_coe]
  exact sub_le_iff_le_add'.mp ((Finset.single_le_sum (f := d) (fun i _ => hd i)
    (Finset.mem_univ i)).trans hd₁)

/-- The placements and index types may vary across tests; zero tests do not
invalidate the product argument because they are removed before the test. -/
public theorem Coherent.cofinite_sample_list (hH : Coherent H)
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v, ∀ i,
      H.val (L i) (ιₐ K ∘ T i) ≤ P.price.val (L i) (ιₐ K ∘ T i) + ↑ε := by
  classical
  let J := {i // ιₐ K ∘ T i ≠ 0}
  filter_upwards [close_list_nz (Y := fun j : J => Y j.val)
    (fun j => L j.val) (fun j => T j.val) hH (fun j => j.property) ht hε] with v hv
  obtain ⟨P, hp⟩ := hv
  refine ⟨P, fun i => ?_⟩
  rcases eq_or_ne (ιₐ K ∘ T i) 0 with hz|hn
  · simp [hz]
  exact hp ⟨i, hn⟩

end Singmaster.Growing.Price
