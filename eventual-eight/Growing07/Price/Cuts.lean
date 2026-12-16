module

public import Growing07.Price.Lift
public import Growing07.Price.Sites
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real
open scoped Classical

/-!
Four cuts. An upper price obtained from `Simultaneous` only uses a size
bound for the four matrices separately. No bound for the *union* of
their endpoint pairs is needed. We can therefore take all four lengths
equal to 1 + λ + G + t rather than estimating a thin diamond.
-/

def cut : Fin 4 → Site → Bool
  | 0, .A => true
  | 1, .A | 1, .L | 1, .L' => true
  | 2, .T | 2, .T' => true
  | 3, .A | 3, .L' | 3, .T => true
  | _, _ => false

def common (l G t : ℝ) := 1 + l + G + t

def weight4 (l G t : ℝ) : Fin 4 → ℝ :=
  fun j => ![1,l,G,t] j / common l G t

def endpoint (w : ℝ) : Fin 4 → Bool → Plane
  | 2, true | 0, false | 1, false => xy (w-1) 0
  | 3, false => xy (-1) w
  | _, _ => xy (-1) 0

def place4 (w : ℝ) (j : Fin 4) : Site → Plane := endpoint w j ∘ cut j

lemma dist_xy (x y x' y' : ℝ) :
    dist (xy x y) (xy x' y') = sqrt ((x' - x)^2 + (y' - y)^2) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [xy, Fin.sum_univ_two, Real.dist_eq]

lemma endpoint_dist {w : ℝ} (hw : 0 ≤ w) (j : Fin 4) :
    dist (endpoint w j true) (endpoint w j false) = w := by
  fin_cases j <;> norm_num [endpoint, dist_xy] <;>
    ring_nf <;> exact Real.sqrt_sq hw

lemma common_pos {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    0 < common l G t := by unfold common; positivity

lemma weight4_nonneg {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (j : Fin 4) : 0 ≤ weight4 l G t j := by
  apply div_nonneg _ (common_pos hl hG ht).le
  fin_cases j <;> simp [hl,hG,ht]

lemma weight4_sum {l G t : ℝ} (hw : common l G t ≠ 0) :
    (∑ j, weight4 l G t j) = 1 := by
  simp only [Fin.sum_univ_four,weight4,← add_div]
  exact div_self hw

lemma bary4 {l G t : ℝ} (hw : common l G t ≠ 0) :
    (∑ j, weight4 l G t j • place4 (common l G t) j) = coords l G t := by
  rw [Fin.sum_univ_four]
  funext i
  ext k
  cases i <;> fin_cases k <;>
    simp [coords,weight4,place4,endpoint,cut,PiLp.smul_apply] <;>
    field_simp <;> unfold common <;> ring

variable {F X : Type} [Field F] {L : Layout Site X} {T : X → F}

/-- A flattening may use any choice of row and column types. It suffices
that the tensor is pulled back locally from the rank-bounded matrix. -/
def CutRank (L : Layout Site X) (T : X → F) (j : Fin 4) (r : ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (B : Matrix I J F)
    (f : X → I × J), (L.map (cut j)).Local ((Layout.atom true I).prod (.atom false J)) f ∧
      (∀ x, T x = B (f x).1 (f x).2) ∧ (B.rank : ℝ) ≤ exp r


variable {j : Fin 4} {r : ℝ} {I J : Type} [Fintype I] [Fintype J]

theorem CutRank.of_matrix (f : X → I) (g : X → J)
    (hf : (L.map (cut j)).At true f) (hg : (L.map (cut j)).At false g)
    {B : Matrix I J F} (he : ∀ x, T x = B (f x) (g x))
    (hb : (B.rank : ℝ) ≤ exp r) : CutRank L T j r := by
  refine ⟨I,J,inferInstance,inferInstance,B,fun x => (f x,g x),?_,he,hb⟩
  intro s x y h
  exact ⟨fun e => hf x y (e ▸ h), fun e => hg x y (e ▸ h)⟩

theorem CutRank.of_transpose (f : X → I) (g : X → J)
    (hf : (L.map (cut j)).At false f) (hg : (L.map (cut j)).At true g)
    {B : Matrix I J F} (he : ∀ x, T x = B (f x) (g x))
    (hb : (B.rank : ℝ) ≤ exp r) : CutRank L T j r := by
  exact CutRank.of_matrix g f hg hf (B := B.transpose) he (by rwa [Matrix.rank_transpose])

variable [Finite X] {R : UpperPrice F}

theorem CutRank.cheap {j : Fin 4} {r w : ℝ}
    (h : CutRank L T j r) (R : UpperPrice F) (hw : 0 ≤ w) :
    R.Cheap (L.map (place4 w j)) T (w * r) := by
  obtain ⟨I,J,_,_,B,f,hf,he,hb⟩ := h
  have hm := R.matrix_of_rank_le (endpoint w j true) (endpoint w j false) hb
  rw [endpoint_dist hw] at hm
  have hl := hf.map (endpoint w j)
  rw [Layout.map_prod, Layout.map_atom, Layout.map_atom] at hl
  rw [place4, Layout.map_comp]
  exact hm.of_pull f hl he

theorem four_cuts {l G t w ε : ℝ} {n : ℕ} {r : Fin 4 → ℝ}
    (hb : Barycentric R w n ε) (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (hw : common l G t ≤ w) (hn : Nat.card X ≤ n)
    (hr : ∀ j, CutRank L T j (r j)) :
    R.Cheap (L.map (coords l G t)) T
      (r 0 + l * r 1 + G * r 2 + t * r 3 + ε) := by
  have hp := common_pos hl hG ht
  let D := common l G t
  let s (j : Fin 4) : Finset Plane := {endpoint D j true,endpoint D j false}
  have hs (j : Fin 4) : (L.map (place4 D j)).supp ⊆ (s j : Set Plane) := by
    rw [Layout.supp_map]
    rintro _ ⟨i,_,rfl⟩
    simp only [s, place4, Function.comp_apply, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    cases cut j i <;> simp
  have hd (j : Fin 4) : Flat.width (s j) ≤ w := by
    rw [show s j = {endpoint D j true,endpoint D j false} from rfl,
      Flat.Cap.width_pair, endpoint_dist hp.le]
    exact hw
  have ha := hb (L := L) (Y := T) (z := place4 D) (b := fun j => D*r j)
    (weight4_nonneg hl hG ht) (weight4_sum hp.ne')
    (fun j => (hr j).cheap R hp.le) (fun _ => Finset.insert_nonempty ..) hs hd hn
  have he : (∑ j, weight4 l G t j * (D * r j)) =
      r 0 + l * r 1 + G * r 2 + t * r 3 := by
    simp only [weight4,D,← mul_assoc,div_mul_cancel₀ _ hp.ne',Fin.sum_univ_four]
    simp
  rwa [bary4 hp.ne',he] at ha

end Singmaster.Growing.Price
