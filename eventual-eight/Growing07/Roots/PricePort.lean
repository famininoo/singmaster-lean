import Growing07.Roots.TrueArch
import Growing07.Roots.AuxArch

/-! Convenience forms for Price.Coherent.word_of_divisible.
The transport matrices are arbitrary integral matrices with pointwise
archimedean bounds; constraints on them belong to the transport arm. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]


variable {X Y E F A I W : Type} {δ γ ξ : ℝ}
variable (f : E → X) (g : F → Y)

omit [NumberField K] in
theorem mask_bound (M : Matrix F E (𝓞 K)) (v : InfinitePlace K)
    (hM : ∀ i j, v (↑(M i j) : K) ≤ exp δ) (x : X × E × F × Y) :
    v (↑(maskCarrier f g M x) : K) ≤ exp δ := by
  unfold maskCarrier
  split
  · exact hM _ _
  · simp [le_of_lt (exp_pos δ)]

omit [NumberField K] in
theorem jet_bound (M : A → Matrix F E (𝓞 K)) (v : InfinitePlace K)
    (hM : ∀ a i j, v (↑(M a i j) : K) ≤ exp δ)
    (z : A → Vars k → 𝓞 K) (ord : I → Vars k →₀ ℕ)
    (P : W → MvPolynomial (Vars k) (𝓞 K))
    (hP : ∀ a u m, v (↑((translate (z a) (P u)).coeff m) : K) ≤ exp γ)
    (i : A × I) (x : (X × E × F × Y) × W) :
    v (castRows (maskJet z ord f g M P) i x) ≤ exp (δ+γ) := by
  change v ((algebraMap (𝓞 K) K) (maskCarrier f g (M i.1) x.1 *
    (translate (z i.1) (P x.2)).coeff (ord i.2))) ≤ _
  rw [map_mul,map_mul,exp_add]
  exact mul_le_mul (mask_bound f g (M i.1) v (hM i.1) x.1)
    (hP i.1 x.2 (ord i.2)) (by rw [←v.norm_embedding_eq]; exact norm_nonneg _) (exp_pos _).le

variable (D)
local notation "Z₀" => truePoint (𝓞 K) D.a D.l D.U D.θ D.d
local notation "V" => Corner D.U D.l η k r B C₀ T
local notation "H" => (X × E × F × Y) × V

omit [NumberField K] in
theorem second_mask (hr : r ≤ sideOrder k J)
    (M : Labels D.U → Matrix F E (𝓞 K)) (i : Dir D.U k r) (x : H) :
    ∃ z : 𝓞 K, castRows (maskJet Z₀ multi f g M
      (corners rectPoly rectPoly rectPoly (probe₂ J))) i x =
      ((D.N^(B*(T-3*J)):ℕ):K)*z := by
  obtain ⟨z,hz⟩ := jet_divisible (a:=D.a) D.hd hr f g M i x
  refine ⟨z,?_⟩
  rw [castRows,hz]
  simp

theorem second_log :
    log ((D.N^(B*(T-3*J)):ℕ):ℝ) = ((B*(T-3*J):ℕ):ℝ)*D.L := by
  rw [Nat.cast_pow,log_pow]; rfl


/-- Numeric discharge of the average saving and the absolute upper
budget. Here δ is the *entire* true transport cost and ξ is the
*entire* auxiliary cost per letter including transport. -/
theorem price_budgets {ζ Ξ : ℝ} {m₀ : ℕ} (hL : 0 ≤ D.L) (hζ : 0 ≤ ζ*Ξ)
    (hs : δ + m₀*ξ + ζ*Ξ/2 ≤ T*D.L/5) (hB : B*T*D.L ≤ 10*Ξ) :
    δ + ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*D.L) + m₀*ξ ≤ 10*Ξ ∧
    δ + ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*D.L) -
      log ((D.N^(B*(T-3*J)):ℕ):ℝ) + m₀*ξ ≤ -ζ*Ξ/2 := by
  have h₁ : ((B*(T-3*J):ℕ):ℝ) ≤ (B:ℝ)*T :=
    by exact_mod_cast Nat.mul_le_mul_left B (Nat.sub_le T (3*J))
  rw [second_log]
  constructor
  · linarith only [hζ,hs,hB,mul_le_mul_of_nonneg_right h₁ hL]
  · linarith only [hs]

namespace Window
variable {D}
variable (h : Window s q t c₀ η α β ε D)
include h

theorem true_mask (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100)
    (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (v : InfinitePlace K) (i : Dir D.U k r) (x : H) :
    v (castRows (maskJet Z₀ multi f g M
      (corners rectPoly rectPoly rectPoly probe₁)) i x) ≤
      exp (δ + ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*D.L)) :=
  jet_bound f g M v (hM v) Z₀ multi _ (h.true_arch_place hP hr hε hεη hsmall v) i x

theorem aux_mask (hr : r ≤ T) (ht : 0 < T)
    (ord : I → Vars k →₀ ℕ) (M : D.Label K → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp γ)
    (v : InfinitePlace K) (i : D.Label K × I) (x : H) :
    v (castRows (maskJet D.point ord f g M
      (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J))) i x) ≤
      exp (γ + auxFactor k B C₀*T*(auxLoss k D.r η β ε * D.L)) :=
  jet_bound f g M v (hM v) D.point ord _ (h.aux_arch_place (J:=J) hr ht v) i x

end Window

end Singmaster.Growing.Roots
