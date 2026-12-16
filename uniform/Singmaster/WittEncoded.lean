/- This weighted adaptation of the Split.Encode argument uses the Apache-2.0
OpenAI/math source at d8a83e95f2784780115951f4e26343f0de305676; see OAI-LICENSE.txt. -/
import Singmaster.WittQuotient
import OAI.NumberTheory.ABC.Split.Displacement
import OAI.NumberTheory.ABC.Residual.HassePower

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open Finsupp (weight)

variable {σ K ι : Type*} [Field K] {p s : ℕ}
variable {v : ι → σ → ℝ} {td : ι → ℝ} {d wd : ℝ} {J : ℕ}
variable {h a : MvPolynomial σ K}
variable {Φ Ψ : Mixed σ s K}

/-- Ordinary-variable support bounds can be imposed simultaneously for an
arbitrary family of nonnegative gradings. -/
def WEncoded (p : ℕ) [Fact p.Prime] [NeZero s] (d : ℝ) (J : ℕ)
    (h : MvPolynomial σ K) (wd : ℝ) (v : ι → σ → ℝ) (td : ι → ℝ)
    (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ (∀ i, Deg (v i) (td i) B) ∧
    ∀ z : σ → W p s K, Rect z d J
      (ordShift (center z) (ordinary h * B)) (ordShift (center z) Φ)

theorem wDeg_ordinary {f : MvPolynomial σ K} {w : σ → ℝ} (hf : Deg w d f) :
    Deg w d (ordinary f : Mixed σ s K) :=
  fun k hk => hf k (support_map_subset _ _ hk)

theorem wDeg_disp (U : σ → WP σ s K) {w : σ → ℝ} (h : ∀ i, 0 ≤ w i)
    (k : σ →₀ ℕ) :
    Deg w (weight w k) (disp U k) := by
  simp only [disp,Finsupp.prod,Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact Deg.prod (fun i _ => ((Deg.C (h i)).sub (Deg.X le_rfl)).pow _)

variable [Fact p.Prime] [NeZero s]

namespace WEncoded

theorem of_zero
    (hΦ : ∀ z : σ → W p s K, Rect z d J (ordShift (center z) Φ) 0) :
    WEncoded p d J h wd v td Φ := by
  refine ⟨0,WittDeg.zero,fun _ => Deg.zero,?_⟩
  intro z
  rw [mul_zero,map_zero]
  exact (hΦ z).symm

theorem zero : WEncoded p d J h wd v td (0 : Mixed σ s K) :=
  of_zero (fun _ => by rw [map_zero])

theorem add (hΦ : WEncoded p d J h wd v td Φ) (hΨ : WEncoded p d J h wd v td Ψ) :
    WEncoded p d J h wd v td (Φ+Ψ) := by
  obtain ⟨B,hB,hb,hu⟩ := hΦ
  obtain ⟨A,hA,ha,hv⟩ := hΨ
  refine ⟨B+A,hB.add hA,fun i => (hb i).add (ha i),fun z => ?_⟩
  rw [mul_add,map_add,map_add]
  exact (hu z).add (hv z)

theorem sum {τ : Type*} {t : Finset τ} {a : τ → Mixed σ s K}
    (ha : ∀ i ∈ t, WEncoded p d J h wd v td (a i)) :
    WEncoded p d J h wd v td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero ha

end WEncoded

omit [Fact p.Prime] [NeZero s] in
theorem wDiv_hasse_power (g r : MvPolynomial σ K) (j T : ℕ) (hj : 0 < j) (hT : 2*J ≤ T)
    (k : σ →₀ ℕ) (hk : k.degree ≤ 2*J) :
    g^(j*(T-2*J)) ∣ hasse k (g^(j*(T-2*J)) * g^(j*(2*J)) * r) := by
  have hd := Residual.dvd_hasse_prod_pow_mul ({()} : Finset Unit) (fun _ => g)
    (fun _ => j*T) r k hk
  simp only [Finset.prod_singleton] at hd
  rw [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hT]
  apply dvd_trans _ hd
  apply pow_dvd_pow
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ hj) _


variable [CharP K p]

/-- A displaced term with a simultaneous rate bound. Low displacement
orders keep their common factor; higher orders are zero on the product jet. -/
theorem wEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hd : d < P p s * (J + 1))
    (hm : Deg (wt p) w m)
    (hw : w + P p s * (2 * J) ≤ wd)
    (hv : ∀ i j, 0 ≤ v i j)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ 2*J → ∃ b,
      hasse k (h*r) = h*b ∧ ∀ i, Deg (v i) (td i - weight (v i) k) b) :
    WEncoded p d J h wd v td (C (m * aeval (basePow p s) (h*r))) := by
  rw [map_mul,taylor,Finset.mul_sum]
  apply WEncoded.sum
  intro k _
  rw [← mul_assoc]
  by_cases hk : k.degree ≤ 2*J
  · obtain ⟨b,hb,he⟩ := hdiv k hk
    rw [hb,map_mul,mul_left_comm,mul_assoc]
    refine ⟨_,?_,?_,fun _ => Rect.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary b)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      exact le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) P_nonneg)) hw
    · intro i
      have hc : Deg (v i) 0 (C m) := Deg.C le_rfl
      have hh := (hc.mul (wDeg_ordinary (s:=s) (he i))).mul
        (wDeg_disp (basePow p s) (hv i) k)
      rwa [zero_add,sub_add_cancel] at hh
  · apply WEncoded.of_zero
    intro z
    rw [map_mul]
    refine ((rect_displacement z hd (lt_of_not_ge hk)).mul_left _).trans ?_
    rw [mul_zero]

end Singmaster
