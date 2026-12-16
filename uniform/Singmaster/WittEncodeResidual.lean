/- This weighted adaptation of the Split.Encode argument uses the Apache-2.0
OpenAI/math source at d8a83e95f2784780115951f4e26343f0de305676; see OAI-LICENSE.txt. -/
import Singmaster.WittEncoded
import Singmaster.WittHasse

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open Finsupp (weight)

variable {σ K ι : Type*} [Field K] {p s : ℕ}
variable {v : ι → σ → ℝ} {td : ι → ℝ} {d wd : ℝ} {J : ℕ}
variable {h a : MvPolynomial σ K}
variable {Φ Ψ : Mixed σ s K}
variable [Fact p.Prime] [NeZero s] [CharP K p] [Fintype σ]
variable {E : ℝ} {M : ι → ℝ} {R : WP σ s K}

/-- Replace the ordinary base powers by displaced Taylor polynomials.
The same representative achieves every rate bound in the family. -/
theorem wEncoded_residual
    (hd : d < P p s * (J+1))
    (hE : Deg (energy p) E R)
    (hv : ∀ i j, 0 ≤ v i j)
    (hM : ∀ i, Deg (scaledWt p (v i)) (M i * P p s) R)
    (ht : ∀ i, Deg (v i) (td i - M i) a)
    (hw : E + Fintype.card σ * P p s + P p s * (2*J) ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ 2*J →
      h ∣ hasse k (h*a*q)) :
    WEncoded p d J h wd v td (C (aeval (basePow p s) (h*a) * R)) := by
  by_cases hh : h = 0
  · rw [hh,zero_mul,map_zero,zero_mul,map_zero]
    exact WEncoded.zero
  rw [R.as_sum,Finset.mul_sum,map_sum]
  apply WEncoded.sum
  intro m hm
  rw [monomial_eq_base_rem_mul_quot (p^(s-1))]
  change WEncoded _ _ _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm,← map_mul,mul_assoc h]
  refine wEncoded_term hd (Deg.monomial ?_) hw hv ?_
  · have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
    refine (weight_wt_baseRemExps_le p _ hP m).trans (add_le_add (hE m hm) ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold P
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · intro k hk
    obtain ⟨b,hb⟩ := hdiv (monomial (baseQuotExps (p^(s-1)) m) 1) k hk
    rw [mul_assoc h] at hb
    refine ⟨b,hb,fun i => deg_hasse_quot hb hh ?_⟩
    have hQ : weight (v i) (baseQuotExps (p^(s-1)) m) ≤ M i := by
      apply le_of_mul_le_mul_left _ (P_pos (p:=p) (s:=s))
      rw [mul_comm _ (M i)]
      have hl := weight_baseQuotExps_scaledWt p (p^(s-1)) m (v i) (hv i)
      rw [Nat.cast_pow] at hl
      exact hl.trans (hM i m hm)
    have he := (ht i).mul (Deg.monomial (r:=(1:K)) hQ)
    rwa [sub_add_cancel] at he

/-- The unfactored block. -/
theorem wEncoded_first
    (hd : d < P p s * (J+1))
    (hE : Deg (energy p) E R)
    (hv : ∀ i j, 0 ≤ v i j)
    (hM : ∀ i, Deg (scaledWt p (v i)) (td i * P p s) R)
    (hw : E + Fintype.card σ * P p s + P p s * (2*J) ≤ wd) :
    WEncoded p d J 1 wd v td (C R) := by
  have ht : ∀ i, Deg (v i) (td i - td i) (1 : MvPolynomial σ K) :=
    fun _ => Deg.one (by rw [sub_self])
  simpa only [one_mul,map_one] using wEncoded_residual (h:=1) hd hE hv hM ht hw
    (fun _ _ _ => one_dvd _)


/-- The prescribed factor can survive with loss of only 2J powers, even
when we keep a whole family of degree bounds. -/
theorem wEncoded_second {g : MvPolynomial σ K} {j T : ℕ}
    (hj : 0 < j) (hT : 2*J ≤ T)
    (hd : d < P p s * (J+1))
    (hE : Deg (energy p) E R)
    (hv : ∀ i l, 0 ≤ v i l)
    (hM : ∀ i, Deg (scaledWt p (v i)) (M i * P p s) R)
    (ht : ∀ i, Deg (v i) (td i - M i) (g^(j*(2*J))))
    (hw : E + Fintype.card σ * P p s + P p s * (2*J) ≤ wd) :
    WEncoded p d J (g^(j*(T-2*J))) wd v td
      (C (aeval (basePow p s) (g^(j*T)) * R)) := by
  have he := wEncoded_residual (h:=g^(j*(T-2*J))) hd hE hv hM ht hw
    (fun q => wDiv_hasse_power g q j T hj hT)
  rwa [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hT] at he

end Singmaster
