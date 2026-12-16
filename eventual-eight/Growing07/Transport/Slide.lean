import Growing07.Transport.Axis

/-!
# Multiaxis graph slide as successive one-axis moves

In particular this works in the reverse direction, starting at possibly
non-integral Witt coordinates. The univariate Move API is invoked only
after absorbing the whole base point into the translated polynomial.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt
open MvPolynomial
open scoped Classical

variable {σ R S K : Type} [CommRing R] [CommRing S] [Field K]
variable [Fintype σ] [DecidableEq σ] {ν p s q : ℕ} [NeZero s] [Fact p.Prime]
  {a ω ε : ℝ} {m E : σ → ℕ}

def horizontal (s : ℕ) [NeZero s] (v : σ → R) : G σ s R :=
  ⟨v,0,by simpa using NeZero.pos s⟩

omit [Fintype σ] [DecidableEq σ] in
theorem shift_graph (D : MvPolynomial σ R) (v u : σ → R) :
    graph s D (v+u) = horizontal s v * graph s (translate v D) u := by
  apply G.ext
  · rfl
  · simp only [mul_poly,graph_poly,horizontal,map_zero,zero_add,translate_translate]
    rw [add_comm u v]

theorem graph_from {d m : ℕ} (h : Fit σ s d q m ν a ω) (hp : m ≤ p)
    (g : G σ s (W p s (ZMod p))) (D : MvPolynomial σ (W p s (ZMod p)))
    (i : σ) (hD : D.degreeOf i ≤ d) (v : σ → W p s (ZMod p)) :
    Move q m ν a ω (fun t => g * graph s D (v + Function.update (0 : σ → W p s (ZMod p)) i t)) := by
  simp only [shift_graph,← mul_assoc]
  exact graph_move h hp _ i _ ((deg_translate ..).trans hD) _

namespace Grid

def atNode (x : σ → R) (j : Grid m ν) : σ → R := fun i => (j i).1.val + x i

def rest (i : σ) (o : Other m ν i) (u : σ → R) : σ → R :=
  fun j => if h : j = i then u i else (o ⟨j,h⟩).1.val + u j

omit [Fintype σ] in
theorem cut_from (i : σ) (o : Other m ν i) (j : Hermite.Slot (m i) ν) (u : σ → R) :
    atNode u ((cut m ν i).symm (j,o)) =
    rest i o u + Function.update (0 : σ → R) i (j.1.val:R) := by
  ext k
  by_cases h : k = i
  · subst k
    simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest,add_comm]
  · simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest,h]

omit [Fintype σ] in
theorem cut_to (i : σ) (o : Other m ν i) (j : Hermite.Slot (m i) ν)
    (u : σ → R) (z : R) :
    atNode (Function.update u i (u i + z)) ((cut m ν i).symm (j,o)) =
    rest i o u + Function.update (0 : σ → R) i (z + j.1.val) := by
  ext k
  by_cases h : k = i
  · subst k
    simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest]
    ring
  · simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest,h]

def slide (m : σ → ℕ) (ν : ℕ) (A : σ → Axis.Op R) : Matrix (Grid m ν) (Grid m ν) R :=
  full (fun i => (A i).mat (m i) ν)

theorem slide_design [IsDomain R] [CharZero K] (f : R →+* K) (hf : Function.Injective f)
    {A : σ → Axis.Op R} {T W : σ → ℝ} (h : ∀ i, (A i).Small (m i) ν (T i) (W i)) :
    Design (slide m ν A) (∑ i, (W i + 6*m i*ν*(T i+1))) :=
  full_design (fun i => Axis.Op.design f hf (h i))

theorem slide_models {f : R →+* S} {A C : σ → Axis.Op R}
    (h : ∀ i, Models f ((A i).mat (m i) ν) ((C i).mat (m i) ν)) :
    Models f (slide m ν A) (slide m ν C) := full_models h

def packets (q : ℕ) (a : ℝ) (g : G σ s (W p s (ZMod p)))
    (D : MvPolynomial σ (W p s (ZMod p))) (x : σ → W p s (ZMod p)) (j : Grid m ν) :=
  sectionAt q a (g * graph s D (atNode x j))

def rate (σ : Type) [Fintype σ] (s : ℕ) (a ω ε : ℝ) : ℝ :=
  Fintype.card σ * (loss σ s a ω + dimCap σ s a*ε)

theorem slide_sends (f : R →+* ZMod p) (h : ∀ i, Fit σ s (E i) q (m i) ν a ω)
    (hp : ∀ i, m i ≤ p) (hq : W₀ σ s ≤ q)
    (g : G σ s (W p s (ZMod p))) (D : MvPolynomial σ (W p s (ZMod p)))
    (hD : ∀ i, D.degreeOf i ≤ E i) {x y : σ → W p s (ZMod p)} {A : σ → Axis.Op R}
    (hz : ∀ i, f (A i).num = f (A i).den * W.base (y i - x i))
    (hb : ∀ i, (A i).width ≤ ε * ν) :
    Sends f (packets q a g D x) (packets q a g D y) (slide m ν A) (rate σ s a ω ε) := by
  let t := loss σ s a ω + dimCap σ s a*ε
  have hc : rate σ s a ω ε = ∑ _ : σ, t := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,rate,t]
  rw [hc,slide]
  refine full_sends (f:=f) (A:=fun i => (A i).mat (m i) ν) (t:=fun _ => t)
    (packets q a g D) x y ?_
  intro i u hu o
  have hm := graph_from (h i) (hp i) g D i (hD i) (rest i o u)
  have hx := Axis.Op.sends (A:=A i) hm f (y i-x i) (hz i) (h i).pos hq (hb i)
  have hy : y i = u i + (y i - x i) := by rw [hu,add_sub_cancel]
  rw [hy]
  simp only [packets,cut_to]
  simp only [cut_from]
  exact hx

end Grid
end Singmaster.Growing.Transport
