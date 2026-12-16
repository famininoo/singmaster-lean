import Growing07.GraphSlice

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R S : Type*} {p s : ℕ} [Fact p.Prime] [CommRing R] [CommRing S]
variable {g h l : G σ s (W p s R)}

/-- The first component of the deep part is known directly. -/
def upper (g : G σ s (W p s R)) (i : σ) := hi 1 (g.u i)

/-- Translate the graph polynomial backwards by just the high part of u. -/
def align (g : G σ s (W p s R)) := translate (-upper g) g.poly

theorem align_degree_lt (g : G σ s (W p s R)) : (align g).totalDegree < s :=
  (totalDegree_translate_le _ _).trans_lt g.degree_lt

/-- A closed-form projection onto normal representatives. No recursion in
the step is required for this semidirect product. -/
def normal (g : G σ s (W p s R)) : G σ s (W p s R) :=
  ⟨fun i => lo 1 (g.u i),lowP s (align g),
    (totalDegree_lowP_le _).trans_lt (align_degree_lt g)⟩

def tail (g : G σ s (W p s R)) : G σ s (W p s R) :=
  ⟨upper g,translate (upper g) (highP s (align g)),
    (totalDegree_translate_le _ _).trans_lt
      ((totalDegree_highP_le _).trans_lt (align_degree_lt g))⟩

def Short (l : G σ s (W p s R)) : Prop :=
  (∀ i, lo 1 (l.u i) = l.u i) ∧ isShort s l.poly

def Deep (h : G σ s (W p s R)) : Prop :=
  (∀ i, h.u i ∈ V p s R 1) ∧ isDeep s h.poly

@[simp] theorem normal_u (g : G σ s (W p s R)) (i : σ) :
    (normal g).u i = lo 1 (g.u i) := rfl

@[simp] theorem normal_poly (g : G σ s (W p s R)) :
    (normal g).poly = lowP s (align g) := rfl

theorem short_normal (g : G σ s (W p s R)) : Short (normal g) :=
  ⟨fun _ => lo_lo _ _,lowP_isShort _⟩

theorem factor (g : G σ s (W p s R)) : normal g * tail g = g := by
  apply G.ext
  · funext i
    exact lo_add_hi _ _
  · change translate (upper g) (lowP s (align g)) +
      translate (upper g) (highP s (align g)) = g.poly
    rw [← map_add,lowP_add_highP,align,translate_translate,add_neg_cancel,translate_zero]
    rfl

variable [NeZero s]
theorem map_normal (f : R →+* S) (g : G σ s (W p s R)) :
    map (W.map f) (normal g) = normal (map (W.map f) g) := by
  apply G.ext
  · funext i
    simp only [map_u,Function.comp_apply,normal_u,lo_map]
  · have hu : W.map f ∘ (-upper g) = -upper (map (W.map f) g) := by
      funext i
      simp only [Function.comp_apply,Pi.neg_apply,upper,map_u,hi_map,map_neg]
    rw [map_poly,normal_poly,normal_poly,align,align,← lowP_map,map_poly,map_translate,hu]

theorem short_one : Short (1 : G σ s (W p s R)) := by
  constructor
  · intro i; simp
  · intro i; simp

theorem deep_one : Deep (1 : G σ s (W p s R)) := by
  constructor
  · intro i; simp
  · intro i; simp

variable [CharP R p]

omit [NeZero s] in
theorem deep_tail (g : G σ s (W p s R)) : Deep (tail g) :=
  ⟨fun _ => hi_mem_V _ _,(highP_isDeep _).translate _ (fun _ => hi_mem_V _ _)⟩

omit [NeZero s] in
theorem Deep.mul (hg : Deep g) (hh : Deep h) : Deep (g*h) :=
  ⟨fun i => Ideal.add_mem _ (hg.1 i) (hh.1 i),
    (hg.2.translate _ hh.1).add hh.2⟩

omit [NeZero s] in
theorem Deep.inv (hh : Deep h) : Deep h⁻¹ := by
  have hu (i : σ) : (-h.u) i ∈ V p s R 1 := (V p s R 1).neg_mem (hh.1 i)
  refine ⟨hu,fun a => ?_⟩
  rw [inv_poly,MvPolynomial.coeff_neg_apply]
  exact (V p s R _).neg_mem (hh.2.translate _ hu a)

omit [NeZero s] in
theorem normal_unique (hl : Short l) (hh : Deep h) : normal (l*h) = l := by
  have hu (i : σ) : lo 1 ((l*h).u i) = l.u i := by
    rw [mul_u,Pi.add_apply,lo_add_of_mem_V _ (hh.1 i),hl.1]
  have he : upper (l*h) = h.u := by
    funext i
    apply add_left_cancel (a:=l.u i)
    calc
      _ = lo 1 ((l*h).u i) + hi 1 ((l*h).u i) := by rw [hu]; rfl
      _ = _ := lo_add_hi _ _
  apply G.ext
  · exact funext hu
  · rw [normal_poly,align,he,mul_poly,map_add,translate_translate,neg_add_cancel,
      translate_zero,AlgHom.id_apply,lowP_add_of_isDeep _ (hh.2.translate (-h.u)
        (fun i => (V p s R 1).neg_mem (hh.1 i))),lowP_eq_of_isShort hl.2]

theorem tail_unique (hl : Short l) (hh : Deep h) : tail (l*h) = h := by
  have H := factor (l*h)
  rw [normal_unique hl hh] at H
  exact mul_left_cancel H

theorem normal_mul_deep (g : G σ s (W p s R)) (hh : Deep h) :
    normal (g*h) = normal g := by
  conv_lhs => rw [← factor g,mul_assoc]
  exact normal_unique (short_normal _) ((deep_tail _).mul hh)

theorem Short.fixed (hl : Short l) : normal l = l := by
  simpa using normal_unique hl deep_one

theorem normal_normal (g : G σ s (W p s R)) : normal (normal g) = normal g :=
  (short_normal _).fixed

theorem normal_mul_normal (g h : G σ s (W p s R)) :
    normal (g * normal h) = normal (g*h) := by
  conv_rhs => rw [← factor h,← mul_assoc,normal_mul_deep _ (deep_tail _)]


theorem normal_eq_iff : normal g = normal h ↔ Deep (g⁻¹*h) := by
  constructor
  · intro he
    rw [← factor g,← factor h,he,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact (deep_tail g).inv.mul (deep_tail h)
  · intro hd
    rw [← normal_mul_deep g hd,mul_inv_cancel_left]

/-- The quotient image of a polynomial graph sees only the base slots. -/
theorem normal_graph_eq (D : MvPolynomial σ (W p s R)) (u v : σ → W p s R)
    (h : ∀ i, W.base (u i) = W.base (v i)) :
    normal (graph s D u) = normal (graph s D v) := by
  have hh (i : σ) : (v-u) i ∈ V p s R 1 := by
    apply mem_V.mpr
    intro j hj
    have hj' : j = 0 := Fin.ext (show j.val = 0 by omega)
    rw [hj',← W.base_apply,Pi.sub_apply,map_sub,h,sub_self]
  have hs : Deep ((graph s D u)⁻¹ * graph s D (u+(v-u))) := by
    refine ⟨?_,coeff_graph_step_mem_filtration (V p s R) V_zero V_mul_le V_antitone
      _ hh D u⟩
    rw [mul_u,inv_u,graph_u,graph_u,neg_add_cancel_left]
    exact hh
  rw [add_sub_cancel] at hs
  exact normal_eq_iff.mpr hs

end Singmaster.Growing.Graph
