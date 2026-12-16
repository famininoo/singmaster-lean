import Growing07.GraphAction

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ K R : Type*} [CommRing K] [CommRing R] {p s : ℕ} [Fact p.Prime] [NeZero s]

theorem Short.tau_mul {g : G σ s (W p s K)} (hg : Short g) (z : W p s K) :
    Short (tau z * g) := by
  classical
  refine ⟨?_,?_⟩
  · simp only [mul_u,tau_u,zero_add]; exact hg.1
  · intro a
    rw [mul_poly,tau_poly,translate_C,coeff_add_apply,coeff_C_apply]
    split
    next h =>
      subst a
      rw [map_zero,Nat.sub_zero]
      exact lo_eq_self fun j hj => (j.isLt.not_ge hj).elim
    · rw [zero_add]; exact hg.2 a

variable [Finite σ]
def central (p : ℕ) [Fact p.Prime] (x : Slot σ s → K) : W p s K :=
  (cell p x).poly.coeff 0

theorem central_map (f : K →+* R) (x : Slot σ s → K) :
    W.map (p:=p) f (central p x) = central p (f ∘ x) := by
  unfold central
  rw [←cell_map, map_poly, coeff_map_apply]

theorem deg_central {τ : Type*} {w : τ → ℝ} {x : Slot σ s → MvPolynomial τ K}
    (hx : ∀ i, Deg w (largeWt p i) (x i)) : WDeg w s (central p x) := by
  simpa only [map_zero,Nat.sub_zero,central] using (graded_cell hx).2 0

local notation "Poly" => MvPolynomial (Slot σ s) K

def centerMask (u : W p s K) (g : G σ s (W p s K)) : W p s Poly :=
  W.map C u * central p (point g⁻¹)

def centerInc (σ : Type*) [Finite σ] (u : W p s K) :
    W p s (MvPolynomial (Slot σ s) K) :=
  W.map C u * central p X

theorem deg_centerMask (u : W p s K) (g : G σ s (W p s K)) :
    WDeg (largeWt p) s (centerMask u g) := by
  simpa only [zero_add,centerMask] using (WDeg.map_C (x:=u)).mul (deg_central (deg_point g⁻¹))

theorem low_centerInc (u : W p s K) :
    WLow (smallWt p) 1 (centerInc σ u) := by
  have hx : Small (smallWt p) (cell p (X : Slot σ s → Poly)) :=
    small_cell fun _ => Low.X le_rfl
  have hw : ∀ i : Slot σ s, 0 ≤ smallWt p i := fun _ => zero_le_one.trans (smallWt_one_le _)
  simpa only [zero_add,centerInc,central] using
    (WLow.any hw (x:=W.map C u)).mul (hx.2 0)

variable [CharP K p]
theorem central_tau (z : W p s K) :
    central p (point (tau (σ:=σ) z)) = W.map C z + central p X := by
  classical
  unfold central
  rw [point,map_tau,cell_act,((short_cell X).tau_mul _).fixed,mul_poly,tau_poly,
    translate_C,coeff_add_apply,coeff_C_apply,ite_eq_left rfl]

theorem aeval_centerMask (u c : W p s K) (hu : u*c = 1) (g : G σ s (W p s K))
    (z : W p s K) :
    W.map (aeval (R:=K) (point (tau (c*z)*g))) (centerMask u g) =
      W.map C z + centerInc σ u := by
  let f := (aeval (R:=K) (point (tau (c*z)*g))).toRingHom
  have h₁ : W.map f (W.map C u) = W.map C u := by
    apply W.ext
    intro j
    rw [W.slot_map,W.slot_map]
    exact aeval_C _ _
  have h₂ : f ∘ point g⁻¹ = point (tau (c*z)) := by
    have h := point_mul g⁻¹ (tau (c*z)*g)
    rw [show g⁻¹ * (tau (c*z)*g) = tau (c*z) by rw [(tau_commute _ g).eq, inv_mul_cancel_left]] at h
    exact h.symm
  change W.map f (W.map C u * central p (point g⁻¹)) = _
  rw [map_mul,h₁,central_map,h₂,central_tau,mul_add,←map_mul,←mul_assoc,hu,one_mul]
  rfl

end Singmaster.Growing.Graph
