import Singmaster.Roots.Costs
import Singmaster.ProbeSite

/-! Fully numerical input and output for choosing simulation data along
a fixed-column and growing-column sequence. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open Real

structure Setup (s q t k R c₀ : ℕ) (η α β : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hs : 0 < s
  hk : 0 < k
  hc₀ : 0 < c₀
  hη : 0 < η
  hη' : η ≤ 1/4
  hηt : η*t ≤ 1/16
  hα : 0 < α
  hβ : α < β

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)

def L := log D.N
def K : ℕ := D.l 1
def friction : ℝ := (D.K:ℝ)*log (2*D.K)
def forbidden (c₀ : ℕ) : ℕ := D.N * c₀ * D.c.natAbs * (D.S 0).bad * (D.S 1).bad

end Plan

/-- The post-selection interface.  No restriction compares the sizes of
the two columns other than l₀ ≤ l₁; the genuine small root logarithm is
kept separately. -/
structure Window (s q t c₀ : ℕ) (η α β ε : ℝ) {k R : ℕ} (D : Plan (Fin R) k) : Prop where
  shape : Probes.Shape s q t D.N D.a D.l D.U η
  precision : D.r = 2*s-1
  floors : ∀ i, D.U i = ⌊η*D.l i⌋₊
  lower : ∀ i, η*D.l i/2 ≤ D.U i
  big : 1 ≤ D.L
  sorted : D.l 0 ≤ D.l 1
  injective : Function.Injective D.ℓ
  interval : ∀ j, α*D.L ≤ log (D.ℓ j) ∧ log (D.ℓ j) ≤ β*D.L
  large : ∀ j, D.K < D.ℓ j
  avoids : ∀ j, ¬ D.ℓ j ∣ D.forbidden c₀
  small : D.friction ≤ ε*D.L
  rows : ∀ i, log (2+(D.a i:ℝ)) ≤ (1+ε)*D.L / D.l i
  theta : log (2+(D.θ:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L
  digit : ∀ b, log (2+(D.d b:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L
  y : ∀ i u, u < D.U i →
    log (2+(trueY (D.a i) (D.l i) (D.U i) u:ℝ)) ≤ (η+ε)*D.L
  common : ∀ i, log (D.commonCap i s) ≤ ε*D.L
  truth : ∀ i, log (D.trueCap i s) ≤ (3*η+ε)*D.L
  auxiliary : ∀ j i, log (D.auxCap j i s) ≤
    ε*D.L + (4/η)*((Probes.data k:ℝ)+1)*D.r*log (D.ℓ j)

end Singmaster.Roots
