import Growing07.Transport.Spec

/-!
# Combining budgets and recording their common length
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport Filter Real

variable {σ I D E U R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
  {s b K : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype U] {L : I → ℕ}
  {lo hi Y hp ep e hp' ep' e' : ℝ} {h h' : ℝ × ℝ}

def Jacket.enlarge {x : D → G σ s ℤ} {y : U → G σ s ℤ}
    (c : Jacket R P y x hp ep) (hh : hp ≤ hp') (he : ep ≤ ep') :
    Jacket R P y x hp' ep' where
  run := c.run
  design hm := (c.design hm).mono (by gcongr)
  sends := by
    filter_upwards [c.sends] with p h
    intro _ f g z M t hm
    exact (h f g z M t hm).mono (by gcongr)

def Encloses.enlarge {x : D → G σ s ℤ} {y : U → G σ s ℤ} {u : I → D → G σ s ℤ}
    (c : Encloses R P y L b x u h e) (hh : h ≤ h') (he : e ≤ e') :
    Encloses R P y L b x u h' e' where
  actual := c.actual.enlarge hh.1 he
  proxy i := (c.proxy i).enlarge hh.2 he
  sim i := c.sim i

def Frame.enlarge (F : Frame R P D U L b lo hi Y K hp ep h e)
    (hhp : hp ≤ hp') (hep : ep ≤ ep') (hh : h ≤ h') (he : e ≤ e') :
    Frame R P D U L b lo hi Y K hp' ep' h' e' where
  source := F.source
  target := F.target
  source_even := F.source_even
  target_even := F.target_even
  pre := F.pre
  pre_works := F.pre_works.mono hhp hep
  enclose hx := (F.enclose hx).map fun c => c.enlarge hh he

theorem log_card_prod (D E : Type) [Fintype D] [Fintype E] [Nonempty D] [Nonempty E] :
    log (Fintype.card (D × E)) = log (Fintype.card D) + log (Fintype.card E) := by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact log_mul (by positivity) (by positivity)

theorem log_prod_nat {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    log ((m*n:ℕ):ℝ) = log m + log n := by
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

namespace Window
variable [CharZero R] {w : Window P} {T Z : ℝ} {d₀ d₁ d₂ : ℕ}
  {h₀ h₁ v : ℝ × ℝ} {r₀ r₁ r : ℝ}

theorem budget (D : Type) [Fintype D] [Nonempty D]
    (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z)
    (a : (simple R P).Shuttle (box : Level σ s lo → Γ σ s)
      (box : Level σ s hi → Γ σ s) h₀ r₀ d₀)
    (b₀ : (simple R P).Shuttle (box : Level σ s hi → Γ σ s)
      (box : w.H → Γ σ s) h₁ r₁ d₁)
    (c : (w.route R L).Shuttle (box : Level σ s T → Γ σ s)
      (box : Level σ s Z → Γ σ s) v r d₂)
    {limit : ℝ} (hd : log d₀ + log d₁ + log d₂ + log (Fintype.card w.Pad) ≤ limit)
    (hhp : h₀.1 ≤ hp) (hep : r₀ ≤ ep) (hh : w.price h₁.1 v ≤ h) (he : w.leak r₁ T Y Z r ≤ e) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U),
      log (Fintype.card U) ≤ limit + log (Fintype.card D) ∧
      Nonempty (Frame R P D U L w.b lo hi Y K hp ep h e) := by
  let E := Fin (d₀*d₁*d₂)
  have hd₁ : 0 < d₀*d₁ := Nat.mul_pos a.pos b₀.pos
  have hd₂ : 0 < d₀*d₁*d₂ := Nat.mul_pos hd₁ c.pos
  let : NeZero (d₀*d₁*d₂) := ⟨hd₂.ne'⟩
  refine ⟨Deck E D w.Pad, inferInstance, inferInstance, ?_, ?_⟩
  · unfold Deck E
    rw [log_card_prod, log_card_prod, Fintype.card_fin,log_prod_nat hd₁ c.pos,
      log_prod_nat a.pos b₀.pos]
    linarith
  · refine (make_frame D hr ht ht' hs hy hy' a b₀ c (E:=E) ?_ ?_ ?_).map
      (fun F => F.enlarge hhp hep hh he)
    · simp only [Deck,E,Fintype.card_prod,Fintype.card_fin]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    · simp only [Deck,E,Fintype.card_prod,Fintype.card_fin]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _
    · rw [show Fintype.card E = d₀*d₁*d₂ from Fintype.card_fin _]
      exact dvd_mul_left ..

end Window
end Singmaster.Growing.Transport
