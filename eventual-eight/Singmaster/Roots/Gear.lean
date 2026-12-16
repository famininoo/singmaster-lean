import Singmaster.Roots.Run
import Singmaster.GraphCeiling
import Singmaster.GraphMagnitude
import Singmaster.Transport.Both

/-! Fixed graph discretization with arbitrarily small prescribed loss.
The grid multiplicity scales with Q; its axis lengths scale with U for
the two abscissae and stay constant for the two inverse coordinates. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

/-- Parameters of the four grid axes independent of the digit length,
rectangular thinning and alphabet height. -/
structure Gear (s : ℕ) (a κ B : ℝ) where
  ω : ℝ
  ε : ℝ
  δ : ℝ
  M : ℕ
  C : ℕ
  a_pos : 0 < a
  a_small : a ≤ 1/4
  omega_pos : 0 < ω
  omega_le : ω ≤ 1
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  delta_pos : 0 < δ
  M_pos : 1 ≤ M
  C_pos : 0 < C
  thin : 4*W₀ (Fin 4) s*ω ≤ a
  wide : 8*((Newton.cost s:ℝ)+1)*s^2 ≤ ω^2*C
  bad : 3 ≤ δ*(M+1)
  good : Journey.bound s a ω ε δ ≤ exp (-κ*B)/2

namespace Gear

theorem exists_gear [NeZero s] (κ B : ℝ) (ha : 0 < a) (ha' : a ≤ 1/4) :
    Nonempty (Gear s a κ B) := by
  let V := (W₀ (Fin 4) s:ℝ)
  let L := Journey.bound s a 1 1 1
  have hV : 0 < V := Nat.cast_pos.mpr slot_card_pos
  have hL : 0 < L := by
    have := cap_pos s
    unfold L Journey.bound Grid.rate Graph.loss dimCap
    positivity
  let e := min 1 (min (a/(4*V)) ((exp (-κ*B)/2)/L))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := min_le_left _ _
  let R := 8*((Newton.cost s:ℝ)+1)*s^2
  refine ⟨⟨e,e,e,⌈3/e⌉₊,⌈R/e^2⌉₊+1,ha,ha',he,he',he,
    he',he,Nat.ceil_pos.mpr (by positivity),Nat.succ_pos _,?_,?_,?_,?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 4*V by positivity)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm (e^2)]
    exact (div_le_iff₀ (by positivity : 0 < e^2)).mp
      ((Nat.le_ceil (R/e^2)).trans (by simp))
  · exact (div_le_iff₀' he).mp ((Nat.le_ceil _).trans (by simp))
  · have h : e ≤ (exp (-κ*B)/2)/L := (min_le_right _ _).trans (min_le_right _ _)
    refine le_trans ?_ ((le_div_iff₀ hL).mp h)
    unfold L Journey.bound Grid.rate Graph.loss
    exact le_of_eq (by ring)

variable (g : Gear s a κ B)
local notation "x₀" => volume n B
local notation "nodes₀" => W₀ (Fin 4) s
local notation "cost₀" => (Newton.cost s)

def spread (c₀ : ℕ) : ℝ := 5+2*(g.C:ℝ)+g.M+c₀
def steps (s : ℕ) : ℝ := 20*(Newton.cost s:ℝ)+4
def slope (Aq : ℝ) : ℝ := (1+2*(g.C:ℝ)^2)*((g.M:ℝ)+1)+4*((g.C:ℝ)+Aq)

/-- Positive case for the real cost per mask. -/
theorem steps_pos (s : ℕ) : 0 < steps s := by unfold steps; positivity

theorem spread_pos (c₀ : ℕ) : 1 ≤ g.spread c₀ := by
  unfold spread
  linarith only [Nat.cast_nonneg (α:=ℝ) g.C,Nat.cast_nonneg (α:=ℝ) g.M,
    Nat.cast_nonneg (α:=ℝ) c₀]

theorem slope_pos (hAq : 1 ≤ Aq) : 0 < g.slope Aq := by
  unfold slope
  have h := zero_lt_one.trans_le hAq
  positivity

def m {ι : Type} (D : Plan ι k) (i : Fin 4) := g.C*width D i
def E {ι : Type} (s : ℕ) (D : Plan ι k) (i : Fin 4) := (Newton.cost s+1)*width D i
def ν (Q : ℕ) : ℕ := ⌊g.ω*(Q:ℝ)⌋₊
def Z (η H : ℝ) : ℝ := 4*η*H
def Z' (X H : ℝ) : ℝ := exp (-388*X)*H

structure Fits (k c₀ n : ℕ) (γ μ η Aq C' H : ℝ) : Prop where
  light : 1/(k:ℝ) ≤ μ/4
  thin : 4*steps s*η ≤ μ/4
  cheap : 3456*(g.C:ℝ)*η ≤ γ/1000
  phase : exp (-9*(volume n B)) ≤ g.ε*g.ω/2
  sim : low (volume n B) + (4/η)*((Probes.data k:ℝ)+1)*(2*s-1:ℕ)*high (volume n B) ≤ exp (-388*(volume n B))
  residue : (Probes.data k:ℝ)*((2*s-1:ℕ):ℝ)*high (volume n B) ≤ exp (-388*(volume n B))
  height : (2*(cost₀:ℝ)+5)*(g.spread c₀+1)*low (volume n B) ≤ exp (-388*(volume n B))
  smaller : exp (-388*(volume n B)) ≤ η
  entry : steps s*exp (-388*(volume n B)) ≤ exp (-380*(volume n B))
  travel : 8*(3+108*(g.C:ℝ))*exp (-388*(volume n B)) ≤ exp (-200*(volume n B))
  digit : log (1+(Probes.data k:ℝ)) ≤ low (volume n B)*H
  large : ∀ Q : ℕ, H/Aq ≤ Q → (nodes₀:ℝ) ≤ g.ω*Q ∧ 2 ≤ g.ε*g.ω*Q
  format : g.slope Aq ≤ C'


structure Ready [NeZero s] (Gm : Geometry (Fin 4) s)
    {n k : ℕ} (D : Plan (Fin (count (volume n B))) k) (γ μ η C' : ℝ) : Prop where
  nm : ∀ i, 0 < (g.m D) i
  pos : 0 < (g.ν (channels γ n (top D.L)))
  drive : Drive s (channels γ n (top D.L)) (E s D) (g.m D) (g.ν (channels γ n (top D.L))) g.M a g.ω g.ε g.δ
  eps : ((bits (volume n B) (top D.L)):ℝ) ≤ g.ε*(g.ν (channels γ n (top D.L)))
  limit : (bits (volume n B) (top D.L)) ≤ (g.ν (channels γ n (top D.L)))
  baseDegree : ∀ A, Plan.Signs A → ∀ i r, MvPolynomial.degreeOf r
      ((D.baseChannel A s).R i) ≤ (E s D) (axis i r)
  auxDegree : ∀ A, Plan.Signs A → ∀ j i r, MvPolynomial.degreeOf r
      ((D.auxChannel j A s).R i) ≤ (E s D) (axis i r)
  baseCeil : Ceiling D (g.m D) (g.ν (channels γ n (top D.L))) (Z η D.L)
  auxCeil : Ceiling D (g.m D) (g.ν (channels γ n (top D.L))) (Z' (volume n B) D.L)
  baseCap : ∀ i, D.trueCap i s ≤ exp (Z η D.L)
  auxCap : ∀ j i, D.auxCap j i s ≤ exp (Z' (volume n B) D.L)
  baseCost : expense D (g.m D) (g.ν (channels γ n (top D.L))) (Z η D.L) 0 ≤ γ/1000*(channels γ n (top D.L))*D.L
  auxCost : ∀ j, expense D (g.m D) (g.ν (channels γ n (top D.L))) (Z' (volume n B) D.L) (2*(Z' (volume n B) D.L)+(bits (volume n B) (top D.L))*log (D.ℓ j)) ≤ exp (-200*(volume n B))*(channels γ n (top D.L))*D.L
  masks : ∀ A, Plan.Signs A → Masks s D.ℓ
      (Relay.masks (m:=(g.m D)) (ν:=(g.ν (channels γ n (top D.L)))) (M:=g.M) s Gm.c₀ (D.baseChannel A s))
      (fun j => Relay.masks s Gm.c₀ (D.auxChannel j A s))
      (μ*D.L/2) (radius (exp (-380*(volume n B))*D.L))
  slots : log (Fintype.card (Relay.Slots (g.m D) (g.ν (channels γ n (top D.L))) g.M)) ≤ C'*D.L

end Gear
end Singmaster.Roots.Timing
