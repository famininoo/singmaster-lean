import Growing07.GraphPacket
import OAI.NumberTheory.ABC.Decoder.Parameter

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open scoped Classical
variable {σ K R : Type*} [CommRing K] [CommRing R] {p s E : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]

abbrev Param (σ : Type*) (s : ℕ) := Option (Slot σ s)
abbrev Axis (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] := MvPolynomial (Param σ s) K

def evalAt (x : K) : Axis σ s K →+* MvPolynomial (Slot σ s) K :=
  (aeval (fun j => Option.elim j (C x) X)).toRingHom

def around (x : K) : Axis σ s K →+* Axis σ s K :=
  (aeval (fun j => Option.elim j (C x + X none) (fun v => X (some v)))).toRingHom

def axisWt (E : ℕ) (j : Param σ s) : ℝ :=
  Option.elim j ((E:ℝ)⁻¹) (fun _ => 0)

def jetWt (p : ℕ) (j : Param σ s) : ℝ := Option.elim j 1 (smallWt p)

omit [NeZero s] [Fintype σ] in
theorem jetWt_nonneg (j : Param σ s) : 0 ≤ jetWt p j := by
  cases j with
  | none => exact zero_le_one
  | some i => exact zero_le_one.trans (smallWt_one_le i)

/-- One parameter may be any single coordinate of a polynomial graph.
The only shift hypothesis is equality *after* normalization. -/
structure Path (E : ℕ) (u : K → G σ s (W p s K)) where
  poly : G σ s (W p s (Axis σ s K))
  grade : Graded (axisWt E) poly
  eval : ∀ x, map (W.map (evalAt x)) poly = map (W.map C) (u x)
  shift : ∀ x, ∃ t : G σ s (W p s (Axis σ s K)), Small (jetWt p) t ∧
    normal (map (W.map (around x)) poly) = normal (map (W.map C) (u x) * t)

variable {u : K → G σ s (W p s K)}

omit [Fintype σ] in
theorem map_C_fixed {τ ι : Type*} (f : MvPolynomial τ K →+* MvPolynomial ι K)
    (hf : ∀ x, f (C x) = C x) (g : G σ s (W p s K)) :
    map (W.map f) (map (W.map C) g) = map (W.map C) g := by
  apply entry_injective
  funext r
  apply W.ext
  intro j
  simp only [entry_map,W.slot_map,hf]

variable [CharP K p]

def Path.left (h : Path E u) (a : G σ s (W p s K)) :
    Path E (fun x => a * u x) where
  poly := map (W.map C) a * h.poly
  grade := (Graded.constant _).mul h.grade
  eval x := by
    rw [map_mul,map_C_fixed _ (fun z => aeval_C _ _),h.eval,map_mul]
  shift x := by
    obtain ⟨t,ht,he⟩ := h.shift x
    refine ⟨t,ht,?_⟩
    rw [map_mul,map_C_fixed _ (fun z => aeval_C _ _),← normal_mul_normal,he,
      normal_mul_normal,map_mul,mul_assoc]

def Path.axes (h : Path E u) : Slot σ s → Axis σ s K :=
  act h.poly (fun i => X (some i))

omit [CharP K p] in
theorem Path.degree (h : Path E u) (i : Slot σ s) :
    Deg (axisWt E) (largeWt p i) (h.axes i) :=
  deg_act h.grade (fun j => Deg.X (i:=some j) (zero_le_one.trans (largeWt_one_le (p:=p) j))) i

omit [CharP K p] in
theorem Path.specialize (h : Path E u) (x : K) :
    evalAt x ∘ h.axes = point (u x) := by
  have hx : (evalAt (σ:=σ) (s:=s) x) ∘ (fun i => X (some i)) = X := by
    funext i
    exact aeval_X (fun j => Option.elim j (C x) X) (some i)
  rw [axes,act_map,h.eval,hx,point]

theorem Path.change (h : Path E u) (x : K) :
    ∃ t : G σ s (W p s (Axis σ s K)), Small (jetWt p) t ∧
      around x ∘ h.axes = get (normal (map (W.map C) (u x) * t)) := by
  obtain ⟨t,ht,he⟩ := h.shift x
  let a : G σ s (W p s (Axis σ s K)) := map (W.map C) (u x)
  let b := map (W.map (around x)) h.poly
  let c := (a*t)⁻¹*b
  let y : G σ s (W p s (Axis σ s K)) := cell p (fun i => X (some i))
  have hc : Deep c := normal_eq_iff.mp he.symm
  have hbe : b = a*t*c := (mul_inv_cancel_left _ _).symm
  have hy : Small (jetWt p) y := small_cell (fun i => Low.X le_rfl)
  have hw : ∀ i : Param σ s, 0 ≤ jetWt p i := jetWt_nonneg
  refine ⟨t*(c*y*c⁻¹),ht.mul hw (hy.conjugate hw c),?_⟩
  have hx : (around (σ:=σ) (s:=s) x) ∘ (fun i => X (some i)) =
      (fun i => X (some i)) := by
    funext i
    exact aeval_X (fun j => Option.elim j (C x + X none) (fun v => X (some v))) (some i)
  rw [axes,act_map,hx,act]
  change get (normal (b*y)) = get (normal (a*(t*(c*y*c⁻¹))))
  have heq : a*(t*(c*y*c⁻¹)) = b*y*c⁻¹ := by rw [hbe]; simp only [mul_assoc]
  rw [heq, normal_mul_deep _ hc.inv]

end Singmaster.Growing.Graph
