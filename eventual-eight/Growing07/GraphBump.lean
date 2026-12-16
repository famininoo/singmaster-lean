import Growing07.GraphArray

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open scoped Classical
open MvPolynomial
namespace Array

variable {m : Fin 4 → ℕ} {M s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def node (j : Node m) : Fin 4 → R := fun x => (j x).val
def foot {i : Fin 2} (b : Pair m i) : Fin 2 → R := fun x => (b x).val

def bump (i : Fin 2) (P : MvPolynomial (Fin 2) R) (b : Pair m i) :
    MvPolynomial (Fin 4) R :=
  rename (axis i) (translate (-foot b) P)

theorem map_bump (f : R →+* S) (i : Fin 2) (P : MvPolynomial (Fin 2) R) (b : Pair m i) :
    MvPolynomial.map f (bump i P b) = bump i (MvPolynomial.map f P) b := by
  have he : f ∘ (-foot b) = -foot b := by funext r; simp [foot]
  rw [bump,map_rename,map_translate,he,bump]

def form (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R) (a : Box m M) :
    MvPolynomial (Fin 4) R :=
  C c * (C ((a none).val * d) + ∑ i, ∑ b : Pair m i,
    C ((a (some ⟨i,b⟩)).val:R) * bump i (D i) b)

theorem map_form (f : R →+* S) (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R)
    (a : Box m M) :
    MvPolynomial.map f (form c d D a) =
      form (f c) (f d) (fun i => MvPolynomial.map f (D i)) a := by
  simp only [form,map_mul,map_add,map_sum,map_C,map_natCast,map_bump]

theorem coeff_drop {a : Box m M} {j : Node m} (ha : a ∉ bad j M) (b : Index m) :
    ((a b).val:R) - ((shift j M a b).val:R) = if b ∈ chosen j then 1 else 0 := by
  simpa only [Int.cast_sub, Int.cast_natCast,apply_ite (Int.cast (R:=R)),Int.cast_one,Int.cast_zero]
    using congrArg (Int.cast (R:=R)) (val_shift ha b)

theorem form_drop (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R)
    {a : Box m M} {j : Node m} (ha : a ∉ bad j M) :
    form c d D a - form c d D (shift j M a) =
      C c * (C d + ∑ i, bump i (D i) (part j i)) := by
  unfold form
  rw [← mul_sub,add_sub_add_comm,← map_sub,←sub_mul,coeff_drop ha,ite_eq_left (none_chosen j),one_mul,
    ← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul, ← map_sub,coeff_drop ha,some_chosen]
  simp

theorem bump_at (i : Fin 2) (P : MvPolynomial (Fin 2) R) (j : Node m) (z : Fin 4 → R) :
    translate (node j + z) (bump i P (part j i)) =
      rename (axis i) (translate (z ∘ axis i) P) := by
  have h : (node j + z) ∘ axis i + -foot (part j i) = z ∘ axis i := by
    funext r
    simp only [Function.comp_apply,Pi.add_apply,Pi.neg_apply,node,foot,part]
    abel
  rw [bump,translate_rename,translate_translate,h]

theorem seam [NeZero s] (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R)
    (z : Fin 4 → R) (y : Fin 2 → R)
    (hy : ∀ i, trunc s (translate (z ∘ axis i) (D i)) = C (y i))
    {a : Box m M} {j : Node m} (ha : a ∉ bad j M) :
    graph s (form c d D a) (node j + z) =
      graph s (form c d D (shift j M a)) (node j + z) * tau (c * (d + ∑ i, y i)) := by
  apply G.ext
  · simp
  simp only [graph_poly,mul_poly,tau_u,translate_zero,AlgHom.id_apply,tau_poly]
  rw [←sub_eq_iff_eq_add',←trunc_sub,← map_sub,form_drop c d D ha]
  simp only [map_mul,translate_C,map_add,map_sum,trunc_C_mul,trunc_add,trunc_sum,trunc_C,bump_at,
    trunc_rename s (axis_inj _),hy,rename_C]

theorem degree_form (c d : R) {D : Fin 2 → MvPolynomial (Fin 2) R}
    {E : Fin 4 → ℕ} (h : ∀ i r, degreeOf r (D i) ≤ E (axis i r)) (a : Box m M) (x : Fin 4) :
    degreeOf x (form c d D a) ≤ E x := by
  unfold form
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ((degreeOf_sum_le _ _ _).trans ?_))
  · rw [degreeOf_C]; exact Nat.zero_le _
  apply Finset.sup_le_iff.mpr
  intro i _
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le_iff.mpr ?_)
  intro b _
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,zero_add,bump]
  generalize he : axisInv x = p
  obtain ⟨i',r⟩ := p
  have hx : axis i' r = x := by simpa [he] using axis_axisInv x
  rw [←hx]
  by_cases hi : i' = i
  · subst i'
    rw [degreeOf_rename_of_injective (axis_inj i)]
    exact (deg_translate r _ _).trans (h i r)
  · rw [deg_axis hi]
    exact Nat.zero_le _

theorem degree_map_form (f : R →+* S) (c d : R) {D : Fin 2 → MvPolynomial (Fin 2) R}
    {E : Fin 4 → ℕ} (h : ∀ i r, degreeOf r (D i) ≤ E (axis i r)) (a : Box m M) (x : Fin 4) :
    degreeOf x (MvPolynomial.map f (form c d D a)) ≤ E x := by
  apply degreeOf_le_iff.mpr
  intro n hn
  exact degreeOf_le_iff.mp (degree_form c d h a x) n (support_map_subset f _ hn)

end Array
end Singmaster.Growing.Graph
