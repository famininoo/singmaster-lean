import Growing07.Transport.Rates

/-!
# Summing a sequence of shuttles with shared exponential budgets
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport Real Finset

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {ω T Y δ L A Z : ℝ} {Gm : Geometry σ s} {n : ℕ}

def Passage (C : Routing (Γ σ s) (ℝ × ℝ)) (L Z : ℝ) (h : ℝ × ℝ) (r d : ℝ) : Prop :=
  ∃ m : ℕ, log m ≤ d ∧ C.Shuttle (box : Level σ s L → Γ σ s)
    (box : Level σ s Z → Γ σ s) h r m

def cardRate (σ : Type) [Fintype σ] (s : ℕ) :=
  2*(W₀ σ s:ℝ) + cardCoeff σ s * extent s + (32*(s:ℝ))^2
def feeRate (Gm : Geometry σ s) (A : ℝ) :=
  feeCoeff Gm / headroom s A * extent s
def packet (s : ℕ) (A δ : ℝ) (n : ℕ) :=
  headroom s A * (2*extent s) + n*δ

theorem feeRate_nonneg (Gm : Geometry σ s) (A : ℝ) : 0 ≤ feeRate Gm A :=
  mul_nonneg (div_nonneg (feeCoeff_nonneg _) (exp_pos _).le) (extent_pos _).le

theorem cardRate_nonneg (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] :
    0 ≤ cardRate σ s := by
  have := extent_pos s
  have := cardCoeff_nonneg σ s
  unfold cardRate; positivity

namespace Passage
variable {C : Routing (Γ σ s) (ℝ × ℝ)} {h k : ℝ × ℝ} {r t d f : ℝ}

theorem mono (u : Passage C L Y h r d) (hh : h ≤ k) (hr : r ≤ t) (hd : d ≤ f) :
    Passage C L Y k t f := by
  obtain ⟨m,hm,h₀⟩ := u
  exact ⟨m,hm.trans hd,h₀.mono hh hr⟩

theorem trans (u : Passage C L Y h r d) (v : Passage C Y Z k t f) :
    Passage C L Z (h+k) (r+t) (d+f) := by
  obtain ⟨m,hm,h₀⟩ := u
  obtain ⟨n,hn,h₁⟩ := v
  exact ⟨m*n,(log_prod_nat h₀.pos h₁.pos).trans_le (add_le_add hm hn),h₀.trans h₁⟩

theorem refl (C : Routing (Γ σ s) (ℝ × ℝ)) (hL : 0 ≤ L) :
    Passage C L L 0 0 (W₀ σ s * (1+L)) :=
  ⟨_,log_card_level hL,Routing.Shuttle.refl C _⟩

theorem chain (hL : 0 ≤ L) (a b c d : ℕ → ℝ)
    (u : ∀ i < n, Passage C (level s L i) (growth s (level s L i))
      (a i,b i) (c i) (d i)) :
    Passage C L (level s L n) (∑ i ∈ range n, a i,∑ i ∈ range n, b i)
      (∑ i ∈ range n, c i) (W₀ σ s*(1+L) + ∑ i ∈ range n, d i) := by
  induction n with
  | zero =>
    simp only [level_zero,range_zero,sum_empty,add_zero]
    exact refl C hL
  | succ n ih =>
    have hv := (ih fun i hi => u i (by omega)).trans (u n (by omega))
    simp only [level_growth,sum_range_succ,← add_assoc]
    exact hv

end Passage

namespace Account
variable (h : Account Gm P A L δ n)
include h

theorem entropy :
    W₀ σ s * (1+L) + ∑ i ∈ range n, (cardCoeff σ s * level s L i + log P.q) ≤
      cardRate σ s * level s L n + P.q := by
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left
    (show 1+L ≤ 2*level s L n by linarith only [h.one,le_level (s:=s) h.nonneg n])
    (Nat.cast_nonneg (W₀ σ s))
  have h₂ := mul_le_mul_of_nonneg_left (level_total (s:=s) h.nonneg n) (cardCoeff_nonneg σ s)
  have h₃ := log_count (s:=s) h.one n (show (0:ℝ) < P.q by exact_mod_cast q_ge P)
  unfold cardRate
  linarith only [h₁,h₂,h₃]

theorem fees :
    ∑ i ∈ range n, feeCoeff Gm * P.q * (level s L i / weight s A δ n i) ≤
      feeRate Gm A * P.q * level s L n := by
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (reciprocal_total (s:=s) (A:=A) h.pos h.nonneg n)
    (mul_nonneg (feeCoeff_nonneg _) (Nat.cast_nonneg P.q))).trans
  unfold feeRate; apply le_of_eq; ring

theorem trek {C : Routing (Γ σ s) (ℝ × ℝ)} {F G E : ℝ} (hE : 0 ≤ E)
    (walk : ∀ i < n,
      Passage C (level s L i) (growth s (level s L i))
        (feeCoeff Gm * P.q * (level s L i / weight s A δ n i) + F, G)
        (E * weight s A δ n i) (cardCoeff σ s * level s L i + log P.q)) :
    Passage C L (level s L n) (feeRate Gm A * P.q * level s L n + n * F, n * G)
      (E * packet s A δ n) (cardRate σ s * level s L n + P.q) := by
  have v := Passage.chain h.nonneg _ _ _ _ walk
  refine v.mono ⟨?_,?_⟩ ?_ h.entropy
  · simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    exact add_le_add_left h.fees _
  · simp only [sum_const,card_range,nsmul_eq_mul,le_refl]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (weight_sum s A δ n) hE

theorem ordinary {R : Type} [CommRing R] [IsDomain R] [CharZero R] :
    Passage (simple R P) L (level s L n) (feeRate Gm A * P.q * level s L n,0)
      (lossCoeff Gm P.a * packet s A δ n) (cardRate σ s * level s L n + P.q) := by
  have t : ∀ i < n, Passage (simple R P) (level s L i) (growth s (level s L i))
      (feeCoeff Gm * P.q * (level s L i / weight s A δ n i) + 0, 0)
      (lossCoeff Gm P.a * weight s A δ n i)
      (cardCoeff σ s * level s L i + log P.q) := by
    intro i hi
    let f := h.funded hi
    have v := Geometry.simple_step (Gm:=Gm) (m:=f.toThin.mesh) (R:=R)
      f.nonneg f.node_margin (f.toThin.nodes f.nonneg f.floor) f.drive_pos f.node_drive f.step_drive
    refine ⟨_,f.log_length,v.mono ⟨?_,?_⟩ f.err⟩
    · simp only [Geometry.stepH,Prod.smul_fst,add_zero]
      simpa only [nsmul_eq_mul] using f.fee
    · simp [Geometry.stepH]
  simpa only [mul_zero,add_zero] using h.trek (lossCoeff_nonneg Gm P.pos) t

end Account
end Singmaster.Growing.Transport.Schedule
