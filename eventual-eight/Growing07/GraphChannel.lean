import Growing07.GraphBump
import Growing07.Transport.Lattice
import Growing07.Roots.Channel

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open scoped Classical
open MvPolynomial
namespace Array
open Singmaster.Growing.Transport (lattice UniformMonomials reduce)
open Singmaster.Growing.Roots (Channel red)

variable {m : Fin 4 → ℕ} {M s c₀ B N : ℕ} {R : Type*} [CommRing R]

def poly (c₀ : ℕ) (E : Channel) (a : Box m M) : MvPolynomial (Fin 4) ℤ :=
  form c₀ E.d0 E.R a

def mask (s c₀ : ℕ) [NeZero s] (E : Channel) (a : Box m M) (j : Node m) : G (Fin 4) s ℤ :=
  graph s (poly c₀ E a) (node j)

theorem mask_mem [NeZero s] (h : UniformMonomials (Fin 4) s c₀ B N)
    (E : Channel) (a : Box m M) (j : Node m) : mask s c₀ E a j ∈ lattice (Fin 4) s := by
  rw [mask,poly,form,MvPolynomial.C_mul']
  exact h.graph_mem _ _

theorem poly_congr {E F : Channel} {L : ℕ} (h : E.ModEq F L) (a : Box m M) :
    MvPolynomial.map (red L) (poly c₀ E a) = MvPolynomial.map (red L) (poly c₀ F a) := by
  simp only [poly,map_form,h.1,h.2]

theorem mask_congr [NeZero s] {E F : Channel} {L : ℕ} (h : E.ModEq F L) (a : Box m M)
    (j : Node m) : reduce L (mask s c₀ E a j) = reduce L (mask s c₀ F a j) := by
  change map (red L) (graph s (poly c₀ E a) (node j)) =
    map (red L) (graph s (poly c₀ F a) (node j))
  rw [map_graph,map_graph,poly_congr h]

def join (x t : Fin 2 → R) (r : Fin 4) : R :=
  ![x (axisInv r).1, t (axisInv r).1] (axisInv r).2

omit [CommRing R] in
theorem join_comp (x t : Fin 2 → R) (i : Fin 2) :
    join x t ∘ axis i = ![x i,t i] := by
  funext r
  simp [join]

def MappedSeam (s c₀ : ℕ) [NeZero s] (m : Fin 4 → ℕ) (M : ℕ) (E : Channel)
    (z : Fin 4 → R) (c : R) : Prop :=
  ∀ (a : Box m M) (j : Node m), a ∉ bad j M →
    graph s (MvPolynomial.map (Int.castRingHom R) (poly c₀ E a)) (node j + z) =
      graph s (MvPolynomial.map (Int.castRingHom R) (poly c₀ E (shift j M a))) (node j + z) *
        tau (c₀*c)

theorem mapped_seam [NeZero s] (E : Channel) (x t y : Fin 2 → R) (f : ℤ →+* R)
    (hy : ∀ i, trunc s (translate ![x i,t i] (MvPolynomial.map f (E.R i))) = C (y i))
    {c : R} (hc : (E.d0:R) + ∑ i, y i = c) :
    MappedSeam s c₀ m M E (join x t) c := by
  have hf : f = Int.castRingHom R := Subsingleton.elim _ _
  subst f
  intro a j ha
  simp only [poly,map_form,Int.coe_castRingHom,Int.cast_natCast,← hc]
  apply seam _ _ _ _ y _ ha
  intro i
  rw [join_comp]
  exact hy i

open NumberField
variable {ι K : Type*} {k : ℕ} [Field K] [NumberField K]
    (D : Roots.Plan ι k) (A : Probes.Vars k → ℤ) (f : 𝓞 K →+* R)
    (t : Fin 2 → R) [NeZero s]

local notation "TR" => Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d

omit [NumberField K] in
theorem base_seam (u : Probes.Labels D.U) (ht : ∀ i, f (D.trueDen u i) * t i = 1) :
    MappedSeam s c₀ m M (D.baseChannel A s)
      (join (fun i => f (TR u (Probes.x i))) t)
      ((D.c:R) * ∑ b, (A b:R) * f (TR u b)) := by
  apply mapped_seam _ _ _ (fun i => f (D.amount A (TR u) i)) (f.comp (Int.castRingHom (𝓞 K)))
    (fun i => D.base_flat A i (NeZero.pos s) u f (t i) (ht i))
  simpa only [map_add,map_mul,map_sum,map_intCast] using
    congrArg f (D.base_total (R:=𝓞 K) A s u)

theorem aux_seam (w : D.Label K) (ht : ∀ i, f (D.den w i) * t i = 1) :
    MappedSeam s c₀ m M (D.auxChannel w.1 A s)
      (join (fun i => f (D.point w (Probes.x i))) t)
      ((D.c:R) * ∑ b, (A b:R) * f (D.point w b)) := by
  apply mapped_seam _ _ _ (fun i => f (D.amount A (D.point w) i)) (f.comp (Int.castRingHom (𝓞 K)))
    (fun i => D.aux_flat A i (NeZero.pos s) w f (t i) (ht i))
  simpa only [map_add,map_mul,map_sum,map_intCast] using congrArg f (D.aux_total A s w)

theorem mask_simulate (l : ι) (a : Box m M) (j : Node m) :
    reduce (D.M l) (mask s c₀ (D.auxChannel l A s) a j) =
    reduce (D.M l) (mask s c₀ (D.baseChannel A s) a j) :=
  mask_congr (D.channel_congr l A s) _ _

end Array
end Singmaster.Growing.Graph
