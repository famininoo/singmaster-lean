import Growing07.WittProbeCombine
import Singmaster.GridFinite

/-!
# The two representatives of §A.4

All costs in the conclusion depend only on the fixed choices s, q, t.
The characteristic threshold may depend on the given conflict and shifts.
The coefficient field can be the prime field itself.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}
local notation "P" => p^(s-1)
local notation "Pℝ" => ((p:ℝ)^(s-1))
local notation "A" => wElimCost s q
local notation "b" => 200*q
local notation "D" => t+wElimCost s q
local notation "N" => ![m,n]

local notation "C₀" => wProbeCost s q t
local notation "Cᵣ" => wKeepCost s q t
local notation "Ω" => wCenters p s K x g y N
local notation "δ" => ((t:ℝ)-1/2)
local notation "E" => (w ∘ x)
local notation "Done" => WProbe Ω M g w ζ (t+b) C₀


open OAI.NumberTheory.ABC.Zero (jump double_le_jump)
omit [Fact p.Prime] [NeZero s] in
theorem WittScale.elim_pos (h : WittScale s q) : 0 < A := by
  have hs : 0 < s := lt_of_lt_of_le (by decide) h.hs
  have hq := h.hq
  have h0 : 0 < slotFactor s q := by unfold slotFactor; positivity
  unfold wElimCost
  cases s-1 with
  | zero => exact h0
  | succ l =>
    rw [elimCost]
    have hj : ∀ i, 0 < i → 0 < jump i :=
      fun i hi => lt_of_lt_of_le (by omega) (double_le_jump i)
    exact Nat.add_pos_left (hj _ (hj _ h0)) _

namespace WProbeSite
variable [CharP K p] [PerfectRing K p]
variable (u : WProbeSite p s q t m n x y g M w ρ η)
include u

theorem of_conflict {a a' k l L j T i i' : ℕ}
    (h : Conflict j T (a,k) (a',l))
    (hm : 2*A < m) (hmn : m ≤ n) (hn : n ≤ L*l)
    (hj : 3*(2+2*((A+A)*(2*L)+A+A)) < j)
    (hsize : 10*n^2 < p) (hchar : A*(a+a'+4*(L*l)) < p)
    (hi : i ≤ L*l) (hi' : i' ≤ L*l)
    (hz : W.base (ζ (x 0)) = (a:K)+i)
    (hz' : W.base (ζ (x 1)) = (a':K)+i')
    (hg : W.base (ζ g) ≠ 0) : Done := by
  obtain ⟨G,hG,hmargin,_,hall⟩ := universal_grid_finite h (WittScale.elim_pos u.scale) hm hmn hn hj
  obtain ⟨hne,hcert⟩ := hall p K hsize hchar
  refine u.probe hg hG (hmargin t u.large) ?_ (fun B hB hb => hcert B hB hb t)
  have he : (fun j => W.base (ζ (x j))) =
      (fun j : Fin 2 => if j = 0 then (a:K)+i else (a':K)+i') :=
    funext (Fin.forall_fin_two.mpr ⟨hz,hz'⟩)
  rw [he]
  exact hne i i' hi hi'

end WProbeSite

/-- The two representatives, with separate bounds on the exact multiplier. -/
theorem WProbe.pair {j c : ℕ}
    (h : WProbe S M g w ζ j c) (hg : 1 ≤ M g) (hz : ζ ∈ S) :
    ∃ f h L : WP σ s K,
      h = X (g,(0:Fin s))^(j*P) * L ∧
      waeval ζ f ≠ 0 ∧ waeval ζ h = waeval ζ f ∧
      (∀ z ∈ S, Jet z (Pℝ/2) f h) ∧
      Deg (scaledWt p w) (((j:ℝ)-1/2)*Pℝ) f ∧
      WBox p M ((c:ℝ)*Pℝ) f ∧ WBox p M ((j+c:ℝ)*Pℝ) h ∧ WBox p M ((c:ℝ)*Pℝ) L := by
  obtain ⟨f,hζ,hf,hd,L,hL,hjet⟩ := h
  refine ⟨f,_,L,rfl,hζ,((hjet ζ hz).waeval (by positivity)).symm,hjet,hd,hf,?_,hL⟩
  simpa only [Nat.cast_mul,Nat.cast_pow,add_mul] using
    (wBox_base_pow M g (j*P) hg).mul hL

/-- Probes on every true translate for a conflicting pair. -/
theorem witt_representatives [CharP K p] [PerfectRing K p]
    (u : WProbeSite p s q t m n x y g M w ρ η)
    {a a' k l L j T i i' : ℕ}
    (h : Conflict j T (a,k) (a',l))
    (hm : 2*A < m) (hmn : m ≤ n) (hn : n ≤ L*l)
    (hj : 3*(2+2*((A+A)*(2*L)+A+A)) < j)
    (hsize : 10*n^2 < p) (hchar : A*(a+a'+4*(L*l)) < p)
    (hi : i ≤ L*l) (hi' : i' ≤ L*l)
    (hz : W.base (ζ (x 0)) = (a:K)+i)
    (hz' : W.base (ζ (x 1)) = (a':K)+i')
    (hg : W.base (ζ g) ≠ 0) (hζ : ζ ∈ Ω) :
    ∃ f h L' : WP σ s K,
      h = X (g,(0:Fin s))^((t+b)*P) * L' ∧
      waeval ζ f ≠ 0 ∧ waeval ζ h = waeval ζ f ∧
      (∀ z ∈ Ω, Jet z (Pℝ/2) f h) ∧
      Deg (scaledWt p w) (((↑(t+b):ℝ)-1/2)*Pℝ) f ∧
      WBox p M ((C₀:ℝ)*Pℝ) f ∧ WBox p M ((↑(t+b)+C₀:ℝ)*Pℝ) h ∧
      WBox p M ((C₀:ℝ)*Pℝ) L' :=
  (u.of_conflict h hm hmn hn hj hsize hchar hi hi' hz hz' hg).pair u.hg hζ

end Singmaster.Growing
