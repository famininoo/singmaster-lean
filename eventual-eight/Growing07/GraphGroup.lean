import OAI.NumberTheory.ABC.Witt.WeightsSupport
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

@[ext] structure G (σ : Type*) (s : ℕ) (R : Type*) [CommRing R] where
  u : σ → R
  poly : MvPolynomial σ R
  degree_lt : poly.totalDegree < s

variable {σ R S : Type*} {s : ℕ} [CommRing R] [CommRing S]

instance : Mul (G σ s R) :=
  ⟨fun g h => ⟨g.u+h.u, translate h.u g.poly+h.poly,
    (totalDegree_add _ _).trans_lt <|
      max_lt ((totalDegree_translate_le _ _).trans_lt g.degree_lt) h.degree_lt⟩⟩

instance [NeZero s] : One (G σ s R) :=
  ⟨⟨0, 0, by simpa using Nat.pos_of_ne_zero (NeZero.ne s)⟩⟩

instance : Inv (G σ s R) :=
  ⟨fun g => ⟨-g.u, -translate (-g.u) g.poly, by
    rw [totalDegree_neg]
    exact (totalDegree_translate_le _ _).trans_lt g.degree_lt⟩⟩

@[simp] theorem mul_u (g h : G σ s R) : (g*h).u = g.u+h.u := rfl
@[simp] theorem mul_poly (g h : G σ s R) : (g*h).poly = translate h.u g.poly+h.poly := rfl
@[simp] theorem one_u [NeZero s] : (1 : G σ s R).u = 0 := rfl
@[simp] theorem one_poly [NeZero s] : (1 : G σ s R).poly = 0 := rfl
@[simp] theorem inv_u (g : G σ s R) : g⁻¹.u = -g.u := rfl
@[simp] theorem inv_poly (g : G σ s R) : g⁻¹.poly = -translate (-g.u) g.poly := rfl

instance [NeZero s] : Group (G σ s R) where
  mul_assoc g h k := by
    apply G.ext
    · simp [add_assoc]
    · simp only [mul_u, mul_poly, map_add, translate_translate, add_assoc]
      rw [add_comm k.u h.u]
  one_mul g := by apply G.ext <;> simp
  mul_one g := by apply G.ext <;> simp
  inv_mul_cancel g := by
    apply G.ext
    · simp
    · simp [translate_translate]

def tau [NeZero s] (a : R) : G σ s R :=
  ⟨0, C a, totalDegree_C a ▸ Nat.pos_of_ne_zero (NeZero.ne s)⟩

@[simp] theorem tau_u [NeZero s] (a : R) : (tau (σ:=σ) (s:=s) a).u = 0 := rfl
@[simp] theorem tau_poly [NeZero s] (a : R) : (tau (σ:=σ) (s:=s) a).poly = C a := rfl

@[simp] theorem tau_zero [NeZero s] : tau (σ:=σ) (s:=s) (0:R) = 1 := by
  apply G.ext <;> simp

theorem tau_add [NeZero s] (a b : R) :
    tau (σ:=σ) (s:=s) (a+b) = tau a * tau b := by
  apply G.ext <;> simp

theorem tau_commute [NeZero s] (a : R) (g : G σ s R) : Commute (tau a) g := by
  apply G.ext
  · simp
  · simp [add_comm]

theorem tau_injective [NeZero s] : Function.Injective (tau (σ:=σ) (s:=s) (R:=R)) := by
  intro a b h
  exact C_injective σ R (congrArg G.poly h)

def map [NeZero s] (f : R →+* S) : G σ s R →* G σ s S where
  toFun g := ⟨f ∘ g.u, MvPolynomial.map f g.poly,
    (Finset.sup_mono (support_map_subset f g.poly)).trans_lt g.degree_lt⟩
  map_one' := by
    apply G.ext
    · funext i; simp
    · exact map_zero (MvPolynomial.map f)
  map_mul' g h := by
    apply G.ext
    · funext i; exact f.map_add _ _
    · change MvPolynomial.map f (translate h.u g.poly + h.poly) =
        translate (f ∘ h.u) (MvPolynomial.map f g.poly) + MvPolynomial.map f h.poly
      rw [map_add, map_translate]

@[simp] theorem map_u [NeZero s] (f : R →+* S) (g : G σ s R) :
    (map f g).u = f ∘ g.u := rfl
@[simp] theorem map_poly [NeZero s] (f : R →+* S) (g : G σ s R) :
    (map f g).poly = MvPolynomial.map f g.poly := rfl

@[simp] theorem map_tau [NeZero s] (f : R →+* S) (a : R) :
    map (σ:=σ) (s:=s) f (tau a) = tau (f a) := by
  apply G.ext
  · funext i; simp
  · simp

def trunc (s : ℕ) (D : MvPolynomial σ R) : MvPolynomial σ R :=
  keep (fun m => m.degree < s) D

theorem coeff_trunc (s : ℕ) (D : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (trunc s D).coeff m = if m.degree < s then D.coeff m else 0 := coeff_keep _ _ _

theorem totalDegree_trunc_lt [NeZero s] (D : MvPolynomial σ R) :
    (trunc s D).totalDegree < s := by
  classical
  unfold totalDegree
  apply Finset.sup_lt_iff (Nat.pos_of_ne_zero (NeZero.ne s)) |>.mpr
  intro m hm
  exact (mem_support_keep.mp hm).2

theorem map_trunc (f : R →+* S) (s : ℕ) (D : MvPolynomial σ R) :
    MvPolynomial.map f (trunc s D) = trunc s (MvPolynomial.map f D) := by
  ext m
  simp only [coeff_map, coeff_trunc]
  split <;> simp

def graph (s : ℕ) [NeZero s] (D : MvPolynomial σ R) (u : σ → R) : G σ s R :=
  ⟨u, trunc s (translate u D), totalDegree_trunc_lt _⟩

@[simp] theorem graph_u [NeZero s] (D : MvPolynomial σ R) (u : σ → R) :
    (graph s D u).u = u := rfl
@[simp] theorem graph_poly [NeZero s] (D : MvPolynomial σ R) (u : σ → R) :
    (graph s D u).poly = trunc s (translate u D) := rfl

@[simp] theorem map_graph [NeZero s] (f : R →+* S) (D : MvPolynomial σ R) (u : σ → R) :
    map f (graph s D u) = graph s (MvPolynomial.map f D) (f ∘ u) := by
  apply G.ext
  · rfl
  · simp [map_trunc, map_translate]

end Singmaster.Growing.Graph
