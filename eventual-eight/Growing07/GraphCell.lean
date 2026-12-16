import Growing07.GraphNormal
import OAI.NumberTheory.Transcendence.PolyAction.Coords

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction

abbrev Root (σ : Type*) (s : ℕ) := σ ⊕ Mon σ (s-1)

def step {σ : Type*} {s : ℕ} : Root σ s → ℕ
  | .inl _ => 1
  | .inr a => s-a.val.degree

abbrev Slot (σ : Type*) (s : ℕ) := Σ r : Root σ s, Fin (step r)

variable {σ R S : Type*} {p s : ℕ} [CommRing R] [CommRing S]

theorem step_le [NeZero s] (r : Root σ s) : step r ≤ s := by
  cases r with
  | inl i => exact Nat.pos_of_ne_zero (NeZero.ne s)
  | inr a => exact Nat.sub_le _ _

def entry (g : G σ s R) : Root σ s → R
  | .inl i => g.u i
  | .inr a => g.poly.coeff a.val

@[simp] theorem entry_inl (g : G σ s R) (i : σ) : entry g (.inl i) = g.u i := rfl
@[simp] theorem entry_inr (g : G σ s R) (a : Mon σ (s-1)) :
    entry g (.inr a) = g.poly.coeff a.val := rfl

variable [NeZero s]

theorem entry_map (f : R →+* S) (g : G σ s R) (r : Root σ s) :
    entry (map f g) r = f (entry g r) := by
  cases r
  · rfl
  · exact coeff_map _ _ _

omit [NeZero s] in
theorem entry_injective : Function.Injective (entry (σ:=σ) (s:=s) (R:=R)) := by
  intro g h he
  apply G.ext
  · funext i
    exact congrFun he (.inl i)
  · apply coeffVec_ext (d:=s-1) (Nat.le_sub_one_of_lt g.degree_lt)
      (Nat.le_sub_one_of_lt h.degree_lt)
    funext a
    exact congrFun he (.inr a)

def ofEntry [Finite σ] (a : Root σ s → R) : G σ s R :=
  ⟨fun i => a (.inl i), fromCoeffs (fun m => a (.inr m)),
    (totalDegree_fromCoeffs _).trans_lt (Nat.sub_one_lt (NeZero.ne s))⟩

@[simp] theorem entry_ofEntry [Finite σ] (a : Root σ s → R) : entry (ofEntry a) = a := by
  funext r
  cases r with
  | inl i => rfl
  | inr m => exact congrFun (coeffVec_fromCoeffs (fun t => a (.inr t))) m

@[simp] theorem ofEntry_entry [Finite σ] (g : G σ s R) : ofEntry (entry g) = g :=
  entry_injective (entry_ofEntry (entry g))

theorem ofEntry_map [Finite σ] (f : R →+* S) (a : Root σ s → R) :
    map f (ofEntry a) = ofEntry (f ∘ a) := by
  apply entry_injective
  funext r
  simp [entry_map, Function.comp_apply]

/-- The retained slot, viewed as a coordinate in the underlying Witt vector. -/
def slotIndex (i : Slot σ s) : Fin s := Fin.castLE (step_le i.1) i.2

variable [Fact p.Prime]

def get (g : G σ s (W p s R)) (i : Slot σ s) : R :=
  (entry g i.1).slot (slotIndex i)

private def fill (a : Slot σ s → R) (r : Root σ s) : W p s R :=
  W.mk fun j => if h : j.val < step r then a ⟨r,⟨j.val,h⟩⟩ else 0

omit [NeZero s] [Fact p.Prime] in
private theorem slot_fill (a : Slot σ s → R) (r : Root σ s) (j : Fin s) :
    (fill (p:=p) a r).slot j = if h : j.val < step r then a ⟨r,⟨j.val,h⟩⟩ else 0 := rfl

def cell [Finite σ] (p : ℕ) [Fact p.Prime] (a : Slot σ s → R) : G σ s (W p s R) :=
  ofEntry (fill a)

@[simp] theorem entry_cell [Finite σ] (a : Slot σ s → R) (r : Root σ s) :
    entry (cell p a) r = fill a r :=
  congrFun (entry_ofEntry _) r

@[simp] theorem get_cell [Finite σ] (a : Slot σ s → R) : get (cell p a) = a := by
  funext i
  obtain ⟨r,j⟩ := i
  rw [get, entry_cell, slot_fill]
  exact dite_eq_left j.isLt

omit [NeZero s] in
theorem short_iff_entry (g : G σ s (W p s R)) :
    Short g ↔ ∀ r : Root σ s, lo (step r) (entry g r) = entry g r := by
  constructor
  · intro h r
    cases r with
    | inl i => exact h.1 i
    | inr a => exact h.2 a.val
  · intro h
    refine ⟨fun i => h (.inl i), fun a => ?_⟩
    by_cases ha : a.degree ≤ s-1
    · exact h (.inr ⟨a,ha⟩)
    · have hz : g.poly.coeff a = 0 := by
        by_contra hn
        exact ha (Nat.le_sub_one_of_lt ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt g.degree_lt))
      simp [hz]

theorem short_cell [Finite σ] (a : Slot σ s → R) : Short (cell p a) := by
  rw [short_iff_entry]
  intro r
  rw [entry_cell]
  apply lo_eq_self
  intro j hj
  rw [slot_fill, dite_eq_right (Nat.not_lt.mpr hj)]

theorem cell_get_of_short [Finite σ] {g : G σ s (W p s R)} (hg : Short g) :
    cell p (get g) = g := by
  apply entry_injective
  funext r
  rw [entry_cell]
  apply W.ext
  intro j
  rw [slot_fill]
  by_cases hj : j.val < step r
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj]
    have he := congrArg (fun w : W p s R => w.slot j) ((short_iff_entry g).mp hg r)
    simpa only [slot_lo, ite_eq_right hj] using he

theorem get_map (f : R →+* S) (g : G σ s (W p s R)) :
    get (map (W.map f) g) = f ∘ get g := by
  funext i
  simp only [get, entry_map, W.slot_map, Function.comp_apply]

theorem cell_map [Finite σ] (f : R →+* S) (a : Slot σ s → R) :
    map (W.map f) (cell p a) = cell p (f ∘ a) := by
  apply entry_injective
  funext r
  rw [entry_map, entry_cell, entry_cell]
  apply W.ext
  intro j
  rw [W.slot_map, slot_fill, slot_fill]
  split <;> simp

theorem slot_entry_cell [Finite σ] (a : Slot σ s → R) (r : Root σ s) (j : Fin s) :
    (entry (cell p a) r).slot j =
      if h : j.val < step r then a ⟨r,⟨j.val,h⟩⟩ else 0 := by
  rw [entry_cell, slot_fill]

def shortEquiv [Finite σ] : {g : G σ s (W p s R) // Short g} ≃ (Slot σ s → R) where
  toFun g := get g.val
  invFun a := ⟨cell p a, short_cell a⟩
  left_inv g := Subtype.ext (cell_get_of_short g.property)
  right_inv a := get_cell (p:=p) a

end Singmaster.Growing.Graph
