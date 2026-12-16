import Growing07.GraphAction
import Growing07.GraphDrop
import Growing07.GraphTriangular

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]

abbrev Full (σ : Type*) (s : ℕ) := Root σ s × Fin s
abbrev PairVars (σ : Type*) (s : ℕ) := Full σ s ⊕ Slot σ s

def fullWt (p : ℕ) (i : Full σ s) : ℝ := step i.1 * (p:ℝ)^i.2.val
def fullPoint (g : G σ s (W p s K)) (i : Full σ s) : K :=
  (entry g i.1).slot i.2

omit [Fintype σ] in
theorem fullWt_one_le (i : Full σ s) : 1 ≤ fullWt p i :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (step_pos i.1 : 1 ≤ step i.1))
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le))

def generic (σ : Type*) [Fintype σ] (K : Type*) [CommRing K] (p s : ℕ)
    [Fact p.Prime] [NeZero s] : G σ s (W p s (MvPolynomial (PairVars σ s) K)) :=
  ofEntry (fun r => W.mk (fun j => X (.inl (r,j))))

theorem graded_generic :
    Graded (Sum.elim (fullWt p) (largeWt p)) (generic σ K p s) := by
  apply graded_iff.mpr
  intro r j
  rw [generic, entry_ofEntry]
  exact Deg.X le_rfl

def mixed (p : ℕ) [Fact p.Prime] : Slot σ s → MvPolynomial (PairVars σ s) K :=
  act (generic σ K p s) (X ∘ Sum.inr)

theorem deg_mixed (p : ℕ) [Fact p.Prime] (i : Slot σ s) :
    Deg (Sum.elim (fullWt p) (largeWt p)) (largeWt p i) (mixed (K:=K) p i) :=
  deg_act graded_generic (fun _ => Deg.X le_rfl) i

theorem specialize_mixed (g : G σ s (W p s K)) :
    (fun i => aeval (R:=K) (Sum.elim (fun j => C (fullPoint g j)) X) (mixed (σ:=σ) (s:=s) (K:=K) p i)) =
      point g := by
  let f : MvPolynomial (PairVars σ s) K →+* MvPolynomial (Slot σ s) K :=
    (aeval (R:=K) (Sum.elim (fun j => C (fullPoint g j)) X)).toRingHom
  have hl : map (W.map f) (generic σ K p s) = map (W.map C) g := by
    apply entry_injective
    funext r
    apply W.ext
    intro j
    rw [entry_map, generic, entry_ofEntry, W.slot_map, entry_map, W.slot_map]
    exact aeval_X (Sum.elim (fun i => C (fullPoint g i)) X) (.inl (r,j))
  have hr : f ∘ (X ∘ Sum.inr) = X := by
    funext i
    exact aeval_X (Sum.elim (fun j => C (fullPoint g j)) X) (.inr i)
  change f ∘ act (generic σ K p s) (X ∘ Sum.inr) = _
  rw [act_map, hl, hr]
  rfl

theorem specialize_substitution (g : G σ s (W p s K)) (F : MvPolynomial (Slot σ s) K) :
    aeval (R:=K) (Sum.elim (fun j => C (fullPoint g j)) X) (aeval (mixed (σ:=σ) (s:=s) (K:=K) p) F) =
      aeval (point g) F := by
  rw [aeval_eq_bind₁ (mixed (σ:=σ) (s:=s) (K:=K) p), aeval_bind₁, specialize_mixed]

variable [CharP K p]

theorem deg_point_drop (g : G σ s (W p s K)) (F : MvPolynomial (Slot σ s) K)
    {d : ℝ} (hf : Deg (largeWt p) d F) :
    Deg (largeWt p) (d-1) (aeval (point g) F - F) := by
  have hd := deg_aeval_drop_sub (fun i => fullWt_one_le (p:=p) i)
    (hf.aeval (deg_mixed p)) (fullPoint g) (fullPoint (1 : G σ s (W p s K)))
  rw [specialize_substitution, specialize_substitution, point_one, aeval_X_left_apply] at hd
  exact hd

theorem det_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : G σ s (W p s K)) (m : ι → Slot σ s →₀ ℕ) (hm : Function.Injective m) :
    (Matrix.of (fun i j => (aeval (point g) (monomial (m i) (1:K))).coeff (m j))).det = 1 :=
  coeffMatrix_det_eq_one m hm (largeWt p)
    (fun i => aeval (point g) (monomial (m i) (1:K))) (fun i => deg_point_drop g (monomial (m i) (1:K)) (Deg.monomial le_rfl))

end Singmaster.Growing.Graph
