import Growing07.Price.Act

/-!
# Scalar estimates closing the comparison

All dimensions are expressed logarithmically. In particular x,y,D,b,v
include all n channels; d may be arbitrarily large compared to X. We keep
a quantitative tolerance 1 in each of the convexity and recovery steps.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat

structure Scales (l G t n X e Lc logC : ℝ) : Prop where
  hl : 0 ≤ l
  hl' : l ≤ 1/2
  hG : 0 ≤ G
  ht : 0 ≤ t
  ht' : t ≤ 1
  hn : 1 ≤ n
  hX : 0 ≤ X
  hc : 1 ≤ Lc
  hd : 0 ≤ logC
  he : 25000*t*(1+G/2) ≤ l*e
  hB : (3*(l+G+t) + 3*(1+l+G)*logC + Lc + (3*width (sites l G t)+3)*log 2)*n < t^2*X

def cutCaps (x y D d b v n X e : ℝ) : Fin 4 → ℝ :=
  ![b, D+b+d-e*X, y+v+n+d, x+y+n+d]

def refCost (l G t x y D d : ℝ) : ℝ :=
  costAt l G t x D y + (l+G+t)*d

def errCost (l G t X b ref : ℝ) : ℝ :=
  ref + (1+l+G)*b - 200*t*X + 1

end Singmaster.Growing.Price
