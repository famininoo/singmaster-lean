import Growing07.GraphCellWeights

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ τ K R : Type*} [CommRing K] [CommRing R] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [Finite σ]

def act (g : G σ s (W p s K)) (x : Slot σ s → K) : Slot σ s → K :=
  get (normal (g * cell p x))

theorem cell_act (g : G σ s (W p s K)) (x : Slot σ s → K) :
    cell p (act g x) = normal (g * cell p x) :=
  cell_get_of_short (short_normal _)

theorem act_map (f : K →+* R) (g : G σ s (W p s K)) (x : Slot σ s → K) :
    f ∘ act g x = act (map (W.map f) g) (f ∘ x) := by
  unfold act
  rw [← get_map, map_normal, map_mul, cell_map]

theorem deg_act {w : τ → ℝ} {g : G σ s (W p s (MvPolynomial τ K))}
    {x : Slot σ s → MvPolynomial τ K} (hg : Graded w g)
    (hx : ∀ i, Deg w (largeWt p i) (x i)) (i : Slot σ s) :
    Deg w (largeWt p i) (act g x i) :=
  (hg.mul (graded_cell hx)).normal.get i

def point (g : G σ s (W p s K)) : Slot σ s → MvPolynomial (Slot σ s) K :=
  act (map (W.map C) g) X

theorem deg_point (g : G σ s (W p s K)) (i : Slot σ s) :
    Deg (largeWt p) (largeWt p i) (point g i) :=
  deg_act (Graded.constant g) (fun _ => Deg.X le_rfl) i

theorem aeval_point (g : G σ s (W p s K)) [Algebra K R] (x : Slot σ s → R) :
    (fun i => aeval x (point g i)) = act (map (W.map (algebraMap K R)) g) x := by
  have he : map (W.map (aeval (R:=K) x).toRingHom) (map (W.map C) g) =
      map (W.map (algebraMap K R)) g := by
    apply entry_injective
    funext r
    apply W.ext
    intro j
    simp only [entry_map, W.slot_map]
    exact aeval_C x _
  have hv : (aeval (R:=K) x).toRingHom ∘ X = x := funext (aeval_X _)
  change (aeval (R:=K) x).toRingHom ∘ act (map (W.map C) g) X = _
  rw [act_map, he, hv]

variable [CharP K p]

@[simp] theorem act_one (x : Slot σ s → K) :
    act (1 : G σ s (W p s K)) x = x := by
  rw [act, one_mul, (short_cell x).fixed, get_cell]

theorem act_mul (g h : G σ s (W p s K)) (x : Slot σ s → K) :
    act (g*h) x = act g (act h x) := by
  rw [act, act, cell_act, normal_mul_normal, mul_assoc]

@[simp] theorem point_one :
    point (1 : G σ s (W p s K)) = X := by
  rw [point,map_one,act_one]

theorem point_mul (g h : G σ s (W p s K)) :
    point (g*h) = fun i => aeval (point h) (point g i) := by
  rw [aeval_point, algebraMap_eq, point, map_mul, act_mul]
  rfl

theorem aeval_point_mul (g h : G σ s (W p s K)) (f : MvPolynomial (Slot σ s) K) :
    aeval (point (g*h)) f = aeval (point h) (aeval (point g) f) := by
  rw [point_mul]
  exact (aeval_bind₁ _ _ _).symm

end Singmaster.Growing.Graph
