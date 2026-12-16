import Growing07.GraphLeak
import Growing07.GraphLine
import Growing07.GraphAxes

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport Singmaster.Growing.Transport
open scoped Classical Matrix
variable {σ : Type} {p s E ν m q : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable {a ω : ℝ}

def W₀ (σ : Type) [Fintype σ] (s : ℕ) : ℕ := Fintype.card (Slot σ s)
def degreeCap (s q : ℕ) : ℕ := 4*s^2*q

abbrev VIndex (σ : Type) [Fintype σ] (s p q : ℕ) [NeZero s] [Fact p.Prime] :=
  ↥(largeMonomials σ s p ((degreeCap s q:ℝ)*(p:ℝ)^(s-1)))
abbrev BIndex (σ : Type) [Fintype σ] (s p q : ℕ) [Fact p.Prime] (a : ℝ) :=
  ↥(smallMonomials σ s p (a*q*(p:ℝ)^(s-1)))

def sectionAt (q : ℕ) (a : ℝ) (g : G σ s (W p s (ZMod p))) :
    Matrix (VIndex σ s p q) (BIndex σ s p q a) (ZMod p) := frame _ _ g

def projection (σ : Type) [Fintype σ] (s p q : ℕ) [NeZero s] [Fact p.Prime] (a : ℝ) :
    Matrix (BIndex σ s p q a) (VIndex σ s p q) (ZMod p) := tests _ _ _

theorem std_subset (ha : a ≤ 1/4) :
    smallMonomials σ s p (a*q*(p:ℝ)^(s-1)) ⊆
      largeMonomials σ s p ((degreeCap s q:ℝ)*(p:ℝ)^(s-1)) := by
  apply tests_subset
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold degreeCap
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg s)]

theorem projection_section (ha : a ≤ 1/4) (g : G σ s (W p s (ZMod p))) :
    projection σ s p q a * sectionAt q a g = 1 :=
  tests_frame (std_subset ha) g

theorem section_normal (ha : a ≤ 1/4)
    {g h : G σ s (W p s (ZMod p))} (he : normal g = normal h) :
    sectionAt q a g = sectionAt q a h := frame_normal_eq _ he (std_subset ha)

structure Fit (σ : Type) [Fintype σ] (s E q m ν : ℕ) (a ω : ℝ) : Prop where
  deg : 0 < E
  pos : 0 < a
  small : a ≤ 1/4
  qpos : 0 < q
  nonneg : 0 ≤ ω
  thin : 4*W₀ σ s*ω ≤ a
  many : (W₀ σ s:ℝ) ≤ ω*q
  orders : (ν:ℝ) ≤ ω*q
  nodes : E*(degreeCap s q:ℝ) ≤ ω*(m*ν)

def loss (σ : Type) [Fintype σ] (s : ℕ) (a ω : ℝ) : ℝ := 8*W₀ σ s*ω/a+ω

/-- One ordinary node move with arbitrary lifts of the prescribed residues. -/
def Move (q m ν : ℕ) (a ω : ℝ) (u : W p s (ZMod p) → G σ s (W p s (ZMod p))) : Prop :=
  ∀ z : W p s (ZMod p),
    ((discrepancy (fun j : Hermite.Slot m ν => sectionAt q a (u j.1.val))
      (fun i => sectionAt q a (u (z + i.1.val))) (Hermite.matrix (W.base z))).rank : ℝ) ≤
      loss σ s a ω*(m*ν)*Fintype.card (BIndex σ s p q a)

theorem move_of_path {u : W p s (ZMod p) → G σ s (W p s (ZMod p))}
    (H : Path E (fun x => u (W.teich x))) (f : Fit σ s E q m ν a ω) (hp : m ≤ p)
    (hn : ∀ t, normal (u t) = normal (u (W.teich (W.base t)))) : Move q m ν a ω u := by
  intro z
  have he (x : W p s (ZMod p)) :
      sectionAt q a (u x) = sectionAt q a (u (W.teich (W.base x))) :=
    section_normal f.small (hn x)
  have h₁ (j : Hermite.Slot m ν) : sectionAt q a (u j.1.val) =
      sectionAt q a (u (W.teich (j.1.val:ZMod p))) := by
    rw [he, map_natCast]
  have h₂ (j : Hermite.Slot m ν) : sectionAt q a (u (z+j.1.val)) =
      sectionAt q a (u (W.teich (W.base z + j.1.val))) := by
    rw [he, map_add,map_natCast]
  simp only [h₁,h₂,Fintype.card_coe]
  exact primitive_rank H f.deg f.pos f.small f.qpos f.nonneg f.thin f.many hp f.orders f.nodes
    (W.base z)

variable [DecidableEq σ]

theorem line_move (f : Fit σ s 1 q m ν a ω) (hp : m ≤ p)
    (g : G σ s (W p s (ZMod p))) (d : Direction σ s) :
    Move q m ν a ω (fun t => g * line d t) := by
  refine move_of_path ((linePath p d).left g) f hp ?_
  intro t
  rw [←normal_mul_normal, normal_line_eq d (u:=W.teich (W.base t)) (by rw [W.base_teich]),
    normal_mul_normal]

theorem graph_move (f : Fit σ s E q m ν a ω) (hp : m ≤ p)
    (g : G σ s (W p s (ZMod p))) (i : σ)
    (D : MvPolynomial σ (W p s (ZMod p))) (hD : D.degreeOf i ≤ E)
    (v : σ → W p s (ZMod p)) :
    Move q m ν a ω (fun t => g * graph s D (Function.update v i t)) := by
  refine move_of_path ((graphPath i D hD f.deg v).left g) f hp ?_
  intro t
  have he : normal (graph s D (Function.update v i t)) =
      normal (graph s D (Function.update v i (W.teich (W.base t)))) := by
    apply normal_graph_eq
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [←normal_mul_normal,he,normal_mul_normal]

end Singmaster.Growing.Graph
