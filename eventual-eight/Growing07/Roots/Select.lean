import Growing07.Roots.Scalars
import Growing07.Roots.PrimeSupply

/-! Pick the rational simulation primes *after* forming both integer
tables; the exclusion bound does not use any auxiliary root. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open Real Filter

variable {ι : Type*} {s q t k R c₀ : ℕ} {η α β ε : ℝ}

namespace Plan

def fill (D : Plan ι k) (ℓ : Fin R → ℕ) (hp : ∀ j, (ℓ j).Prime)
    (avoid : ∀ j, ¬ ℓ j ∣ D.forbidden c₀) : Plan (Fin R) k where
  a := D.a
  l := D.l
  U := D.U
  S := D.S
  N := D.N
  r := D.r
  θ := D.θ
  d := D.d
  ℓ := ℓ
  hr := D.hr
  hU := D.hU
  hm := D.hm
  ha := D.ha
  hchoose := D.hchoose
  hd := D.hd
  hp := hp
  hN := by
    intro j hd
    apply avoid j
    unfold forbidden
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _
  hbad := by
    intro j i hd
    apply avoid j
    unfold forbidden
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    · exact dvd_mul_of_dvd_right hd _

theorem Large.to_window {D : Plan (Fin R) k} (h : D.Large s q t η)
    (hprec : D.r = 2*s-1) (hf : ∀ i, D.U i = ⌊η*D.l i⌋₊)
    (hθ : D.θ = Expansion.radix D.N k) (hd : D.d = Expansion.digit D.N k)
    (hL : 1 ≤ D.L) (hK : (D.K:ℝ) ≤ D.L)
    (he : 20*D.friction ≤ ε*D.L) (hinj : Function.Injective D.ℓ)
    (hp : ∀ j, α*D.L ≤ log (D.ℓ j) ∧ log (D.ℓ j) ≤ β*D.L ∧
        D.L < (D.ℓ j:ℝ) ∧ ¬ D.ℓ j ∣ D.forbidden c₀) : Window s q t c₀ η α β ε D := by
  refine ⟨h.shape,hprec,hf,h.lower,hL,h.shape.strict,hinj,fun j => ⟨(hp j).1,(hp j).2.1⟩,
    fun j => by exact_mod_cast (hK.trans_lt (hp j).2.2.1),fun j => (hp j).2.2.2,
    by linarith [h.positive],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [le_div_iff₀ (by exact_mod_cast h.shape.positive i : 0 < (D.l i:ℝ))]
    linarith [h.row i,h.positive]
  · rw [hθ]
    apply (Expansion.log_radix h.shape.value_pos).trans
    rw [add_mul,one_div,inv_mul_eq_div]
    change log 4 + D.L / k ≤ _
    linarith [h.log4_le,h.positive]
  · intro b
    rw [hd]
    apply (Expansion.log_digit h.shape.value_pos _).trans
    rw [add_mul,one_div,inv_mul_eq_div]
    change log 4 + D.L / k ≤ _
    linarith [h.log4_le,h.positive]
  · intro i u hu
    linarith [h.ordinate i hu,h.positive]
  · intro i; linarith [h.common i,h.positive]
  · intro i; linarith [h.truth i,h.positive]
  · intro j i; linarith [h.auxiliary j i]

theorem select {D : Plan ι k} (h : D.Large s q t η)
    (hprec : D.r = 2*s-1) (hf : ∀ i, D.U i = ⌊η*D.l i⌋₊)
    (hθ : D.θ = Expansion.radix D.N k) (hd : D.d = Expansion.digit D.N k)
    (hc₀ : 0 < c₀) (hc : log c₀ ≤ D.L) (hL : 50 ≤ D.L) (hsmall : 32*D.friction ≤ D.L)
    (he : 20*D.friction ≤ ε*D.L)
    (hp : ∀ Z : ℕ, 0 < Z → log Z ≤ D.L^3 →
      ∃ ℓ : Fin R → ℕ, Function.Injective ℓ ∧ ∀ j, (ℓ j).Prime ∧
        α*D.L ≤ log (ℓ j) ∧ log (ℓ j) ≤ β*D.L ∧ D.L < (ℓ j:ℝ) ∧ ¬ ℓ j ∣ Z) :
    ∃ E : Plan (Fin R) k, E.a = D.a ∧ E.l = D.l ∧ E.N = D.N ∧ Window s q t c₀ η α β ε E := by
  obtain ⟨ℓ,hinj,hprim⟩ := hp (D.forbidden c₀) (h.forbidden_pos hc₀)
    (h.forbidden_bound hc₀ hc hL hsmall)
  let E := D.fill ℓ (fun j => (hprim j).1) (c₀:=c₀) (fun j => (hprim j).2.2.2.2)
  have he' : E.Large s q t η := ⟨h.shape,h.hη,h.lower,h.cut,h.digits⟩
  have hn : (D.K:ℝ) ≤ D.L := by linarith [h.K_le,h.positive]
  exact ⟨E,rfl,rfl,rfl,he'.to_window hprec hf hθ hd
    (show 1 ≤ D.L by linarith) hn he hinj (fun j => (hprim j).2)⟩

end Plan

end Singmaster.Growing.Roots
