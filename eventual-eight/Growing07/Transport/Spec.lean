import Growing07.Transport.Frame

/-!
# Quantifiers and constants for the Singmaster transportation budget

The number of channels, number of labels, and graph index type never
contribute to the geometric constants. Numerical inputs are real unless
they index actual finite sets or precision exponents.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Filter

def ratio (s : ℕ) := 1 + 1/(8*(s:ℝ))
def lambda (σ : Type) [Fintype σ] (s : ℕ) := 1/(1000*(s:ℝ)*W₀ σ s)
def lo (σ : Type) [Fintype σ] (s : ℕ) (B : ℝ) := B/(2*W₀ σ s)
def hi (σ : Type) [Fintype σ] (s j : ℕ) (B : ℝ) := ratio s^j * lo σ s B

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j : ℕ} [NeZero s]
  {B : ℝ}

theorem ratio_gt (s : ℕ) [NeZero s] : 1 < ratio s := by
  have := NeZero.pos s
  exact lt_add_of_pos_right _ (by positivity)

theorem lambda_pos (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] : 0 < lambda σ s := by
  have := NeZero.pos s
  have := slot_card_pos (σ:=σ) (s:=s)
  unfold lambda W₀
  positivity

omit [DecidableEq σ] in
theorem lo_ge (h : 2*(W₀ σ s:ℝ) ≤ B) : 1 ≤ lo σ s B := by
  have : 0 < W₀ σ s := slot_card_pos
  exact (one_le_div (by positivity)).mpr h

theorem alphabet (h : 2*(W₀ σ s:ℝ) ≤ B) (j : ℕ) :
    log (Fintype.card (Level σ s (lo σ s B))) ≤ B ∧
    log (Fintype.card (Level σ s (hi σ s j B))) ≤ ratio s^j * B := by
  have hw : (0:ℝ) < W₀ σ s := by exact_mod_cast (slot_card_pos (σ:=σ) (s:=s))
  have hu : 2*(W₀ σ s:ℝ)*lo σ s B = B := by
    unfold lo; field_simp
  refine ⟨log_alphabet (lo_ge h) hu.le,log_alphabet ?_ ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (ratio_gt s).le) (lo_ge h)
  · unfold hi
    rw [mul_left_comm,show 2*↑(Fintype.card (Slot σ s))*lo σ s B = B from hu]

def Available (Gm : Geometry σ s) (a κ : ℝ) (j : ℕ) (B C μ X Aq C' H : ℝ) : Prop :=
  ∀ (P : Profile σ s), P.a = a → H / Aq ≤ P.q → (P.q:ℝ) ≤ Aq * H →
  ∀ b : ℕ, 0 < b → (b:ℝ) ≤ exp (-9*X) * P.q →
  ∀ (R D I : Type) [CommRing R] [IsDomain R] [CharZero R] [Fintype D] [Nonempty D]
    (L : I → ℕ), (∀ i, 0 < L i) → (∀ i, (L i).Coprime Gm.c₀) →
    (∀ i, log (L i) ≤ exp (-399*X) * H) →
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U),
      log (Fintype.card U) ≤ C' * H + log (Fintype.card D) ∧
      Nonempty (Frame R P D U L b (lo σ s B) (hi σ s j B)
        (μ * H / 2) (radius (exp (-380 * X) * H))
        (exp (-200*X) * P.q * H) (exp (-lambda σ s * B))
        (C * μ * P.q * H, exp (-200*X) * P.q * H) (exp (-κ*B)/4))

def Ready (Gm : Geometry σ s) (a κ : ℝ) (j : ℕ) (B C : ℝ) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ᶠ X : ℝ in atTop,
    ∀ Aq : ℝ, 1 ≤ Aq → ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ H : ℝ in atTop,
      Available Gm a κ j B C μ X Aq C' H

end Singmaster.Growing.Transport.Schedule
