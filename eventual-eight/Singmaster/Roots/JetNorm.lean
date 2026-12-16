import Singmaster.Roots.Divisibility
import Singmaster.Roots.L1

/-! Translation is bounded directly in the coefficient 1-norm over ℂ.
No factors depending on the number of polynomial coefficients occur. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin (data k) → ℕ} {N θ : ℕ}
local notation "Z" => truePoint R a l U θ d
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

section Translation

variable {σ : Type} {z : σ → ℂ} {P Q : MvPolynomial σ ℂ} {a b : ℝ}

def AtCost (z : σ → ℂ) (P : MvPolynomial σ ℂ) (a : ℝ) : Prop :=
  ‖translate z P‖ ≤ exp a

theorem AtCost.mono (hp : AtCost z P a) (hab : a ≤ b) : AtCost z P b :=
  LE.le.trans hp (exp_le_exp.mpr hab)

theorem AtCost.mul (hp : AtCost z P a) (hq : AtCost z Q b) :
    AtCost z (P*Q) (a+b) := by
  rw [AtCost,map_mul,exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hp hq (norm_nonneg _) (exp_pos _).le)

theorem AtCost.pow (hp : AtCost z P a) (n : ℕ) : AtCost z (P^n) (n*a) := by
  rw [AtCost,map_pow,exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hp n)

theorem AtCost.zero : AtCost z 0 a := by
  simp only [AtCost,map_zero,norm_zero]
  exact (exp_pos a).le

theorem AtCost.neg (hp : AtCost z P a) : AtCost z (-P) a := by
  rwa [AtCost,map_neg,norm_neg]

theorem AtCost.coeff (hp : AtCost z P a) (u : σ →₀ ℕ) :
    ‖(translate z P).coeff u‖ ≤ exp a := (norm_coeff_le ..).trans hp

theorem AtCost.variable (i : σ) (hi : log (1+‖z i‖) ≤ a) : AtCost z (X i) a := by
  rw [AtCost,translate_X]
  refine (norm_add_le ..).trans ?_
  rw [norm_C,norm_X,add_comm]
  exact (log_le_iff_le_exp (by positivity)).mp hi

theorem AtCost.monomial [Fintype σ] (m : σ →₀ ℕ) {w : σ → ℝ} {L : ℝ}
    (hz : ∀ i, log (1+‖z i‖) ≤ w i*L) :
    AtCost z (MvPolynomial.monomial m 1) (Finsupp.weight w m * L) := by
  rw [AtCost,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_one,one_mul,map_prod,Finsupp.weight_eq_sum,sum_mul,exp_sum]
  refine (Finset.norm_prod_le ..).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro i _
  rw [nsmul_eq_mul,mul_assoc]
  exact (AtCost.variable i (hz i)).pow (m i)

theorem AtCost.embedding {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)
    {u : σ → 𝓞 K} {P : MvPolynomial σ (𝓞 K)}
    (hp : AtCost ((v.embedding.comp (algebraMap (𝓞 K) K)) ∘ u)
      (MvPolynomial.map (v.embedding.comp (algebraMap (𝓞 K) K)) P) a) (m : σ →₀ ℕ) :
    v (↑((translate u P).coeff m) : K) ≤ exp a := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 K) K)) ((translate u P).coeff m)‖ ≤ _
  rw [← coeff_map,map_translate]
  exact hp.coeff m

end Translation

def light (l : Fin 2 → ℕ) {k : ℕ} (v : Vars k) : ℝ := (stretch l v : ℝ)⁻¹

theorem light_width (hl : ∀ i, 0 < l i) {n : ℕ} {m : Vars k →₀ ℕ}
    (hm : ∀ v, m v ≤ n * stretch l v) :
    Finsupp.weight (light l) m ≤ (data k+5:ℝ)*n := by
  rw [Finsupp.weight_eq_sum]
  refine (sum_le_card_nsmul univ _ (n:ℝ) ?_).trans_eq ?_
  · intro v _
    rw [nsmul_eq_mul,light,← div_eq_mul_inv,div_le_iff₀]
    · exact_mod_cast hm v
    · exact_mod_cast stretch_pos hl v
  · rw [nsmul_eq_mul,card_univ,card_vars]
    push_cast; rfl

theorem light_cost {z : Vars k → ℂ} {L : ℝ}
    (hl : ∀ i, 0 < l i) (hL : 0 ≤ L) (hz : ∀ v, log (1+‖z v‖) ≤ light l v*L)
    {n : ℕ} {m : Vars k →₀ ℕ} (hm : ∀ v, m v ≤ n * stretch l v) :
    AtCost z (monomial m 1) ((data k+5:ℝ)*n*L) :=
  (AtCost.monomial m hz).mono (mul_le_mul_of_nonneg_right (light_width hl hm) hL)

theorem digit_cost {z : Vars k → ℂ} {L : ℝ} (hL : 0 ≤ L) (hk : (k:ℝ) ≤ exp L)
    (hz : ∀ v, log (1+‖z v‖) ≤ L) :
    AtCost z (digitPoly ℂ theta prefixDigit) (((k:ℝ)+1)*L) := by
  simp only [AtCost,digitPoly,map_sum]
  refine (norm_sum_le ..).trans ?_
  have h (i : Fin k) (_ : i ∈ univ) :
      ‖translate z (X theta ^ i.val * X (prefixDigit i))‖ ≤ exp (k*L) := by
    refine (((AtCost.variable theta (hz theta)).pow i.val).mul
      (AtCost.variable (prefixDigit i) (hz (prefixDigit i)))).mono ?_
    have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    linarith [mul_le_mul_of_nonneg_right hi hL]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,one_mul,exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left hk (exp_pos _).le

end Singmaster.Roots
