import Growing07.Transport.Cost
import OAI.NumberTheory.ABC.Transport.Shuttle

/-!
# Numeric certificates and discrepancy calculus over arbitrary rings
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Matrix
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.Transcendence.MatrixApprox

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {D E V B : Type} [Fintype D] [Fintype E] [Fintype V] [Fintype B]
variable {r t : ℝ}

/-- Purely archimedean and nonsingularity data. -/
structure Design (A : Matrix D D R) (h : ℝ) : Prop where
  det_ne [DecidableEq D] : A.det ≠ 0
  cost : Cost h A

namespace Design
variable {A C : Matrix D D R}

theorem mk' [d : DecidableEq D] (ha : A.det ≠ 0) (h : Cost r A) : Design A r := by
  refine ⟨?_, h⟩
  intro d'
  obtain rfl : d' = d := Subsingleton.elim _ _
  exact ha

theorem mono (h : Design A r) (hr : r ≤ t) : Design A t :=
  ⟨h.det_ne,h.cost.mono hr⟩

theorem one [Nontrivial R] [DecidableEq D] : Design (1 : Matrix D D R) 0 :=
  mk' (by rw [det_one]; exact one_ne_zero) Cost.one

theorem trans [IsDomain R] (h : Design A r) (h' : Design C t) :
    Design (C*A) (r+t) := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero h'.det_ne h.det_ne
  · rw [add_comm]; exact h'.cost.mul h.cost

theorem reindex [IsDomain R] (h : Design A r) (e f : E ≃ D) :
    Design (A.submatrix f e) r := by
  classical
  apply mk' _ (h.cost.submatrix _ e)
  change (Matrix.reindex f.symm e.symm A).det ≠ 0
  rw [Matrix.det_reindex]
  refine mul_ne_zero ?_ h.det_ne
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans f)) with h|h <;> simp [h]

theorem block [IsDomain R] [DecidableEq E] {Q : E → Matrix D D R}
    (h : ∀ e, Design (Q e) t) : Design (blockDiagonal Q) t := by
  classical
  exact mk' (by rw [det_blockDiagonal]; exact Finset.prod_ne_zero_iff.mpr fun e _ => (h e).det_ne)
    (Cost.block (fun e => (h e).cost))

theorem map {F : Type} [CommRing F] (f : R →+* F) (hf : Function.Injective f)
    (h : Design A r) : Design (A.map f) r := by
  constructor
  · intro _
    change (f.mapMatrix _).det ≠ 0
    rw [← f.map_det,← _root_.map_zero f]
    exact hf.ne h.det_ne
  · exact fun g i => h.cost (g.comp f) i

end Design

/-- Discrepancy at a single reduction, normalized by input dimension. -/
def Sends (f : R →+* K) (x y : D → Matrix V B K) (A : Matrix D D R) (r : ℝ) : Prop :=
  LowRank (r * Fintype.card D * Fintype.card B) (discrepancy x y (A.map f))

namespace Sends
variable {A C : Matrix D D R} {x y z : D → Matrix V B K} {f : R →+* K}

omit [Fintype V] in
theorem mono (h : Sends f x y A r) (hr : r ≤ t) : Sends f x y A t :=
  LowRank.mono h (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem trans (h : Sends f x y A r) (h' : Sends f y z C t) :
    Sends f x z (C*A) (r+t) := by
  unfold Sends
  rw [Matrix.map_mul,add_mul,add_mul]
  exact chain_leak h h'

omit [Fintype V] in
theorem reindex (h : Sends f x y A r) (e e' : E ≃ D) :
    Sends f (x ∘ e) (y ∘ e') (A.submatrix e' e) r := by
  unfold Sends
  rw [Fintype.card_congr e]
  exact LowRank.submatrix h (fun i : E × V => (e' i.1,i.2)) (fun j : E × B => (e j.1,j.2))

theorem block_average [DecidableEq E] {Q : E → Matrix D D R}
    {x y : D × E → Matrix V B K} {u : E → ℝ}
    (h : ∀ e, Sends f (fun i => x (i,e)) (fun i => y (i,e)) (Q e) (u e))
    (ha : ∑ e, u e ≤ r * Fintype.card E) : Sends f x y (blockDiagonal Q) r := by
  unfold Sends at *
  rw [blockDiagonal_map _ _ (map_zero f), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal h).submatrix _ _).mono ?_
  rw [Fintype.card_prod,Nat.cast_mul,← Finset.sum_mul,← Finset.sum_mul]
  calc
    _ ≤ r * Fintype.card E * Fintype.card D * Fintype.card B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem block [DecidableEq E] {Q : E → Matrix D D R}
    {x y : D × E → Matrix V B K}
    (h : ∀ e, Sends f (fun i => x (i,e)) (fun i => y (i,e)) (Q e) r) :
    Sends f x y (blockDiagonal Q) r :=
  block_average (u:=fun _ => r) h (by simp [mul_comm])

omit [Fintype V] in
theorem sparse (f : R →+* K) (A : Matrix D D R)
    (h : ∀ i j, A i j ≠ 0 → x j = y i) : Sends f x y A 0 := by
  have he : discrepancy x y (A.map f) = 0 := by
    ext ⟨i,v⟩ ⟨j,b⟩
    rw [discrepancy_apply,Matrix.map_apply,Matrix.zero_apply]
    by_cases hz : A i j = 0
    · simp [hz]
    · simp [h i j hz]
  unfold Sends
  rw [he,zero_mul,zero_mul]
  exact LowRank.zero

omit [Fintype V] in
theorem except [DecidableEq D] (f : R →+* K) (P : D → Prop)
    (he : ∀ i, ¬ P i → x i = y i)
    (h : (Nat.card {i // P i}:ℝ) ≤ r * Fintype.card D) :
    Sends f x y 1 r := by
  classical
  unfold Sends
  rw [Matrix.map_one _ (map_zero f) (map_one f)]
  refine (LowRank.of_cols (fun j => P j.1) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,b⟩ hj
    by_cases hij : i = j
    · subst j; simp [discrepancy_apply, he i hj]
    · simp [discrepancy_apply,one_apply_ne hij]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p:=P)),
        Fintype.card_prod, Nat.cast_mul,← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Sends

/-- Comparison modulo one place, without any choice of a unit per row. -/
def Models (f : R →+* S) (A C : Matrix D D R) : Prop :=
  ∃ u : S, IsUnit u ∧ A.map f = u • C.map f

namespace Models
variable {A A' C C' : Matrix D D R} {f : R →+* S}

omit [Fintype D] in
theorem exact' (h : A.map f = C.map f) : Models f A C :=
  ⟨1,isUnit_one,by rw [one_smul,h]⟩

theorem trans (h : Models f A C) (h' : Models f A' C') : Models f (A'*A) (C'*C) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,e'⟩ := h'
  exact ⟨v*u,hv.mul hu,by rw [Matrix.map_mul,Matrix.map_mul,e,e',
    Matrix.smul_mul, Matrix.mul_smul, mul_smul]⟩

omit [Fintype D] [Fintype E] in
theorem reindex (h : Models f A C) (e e' : E → D) :
    Models f (A.submatrix e' e) (C.submatrix e' e) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,congrArg (fun M => M.submatrix e' e) h⟩

omit [Fintype D] [Fintype E] in
theorem copies [DecidableEq E] (h : Models f A C) :
    Models f (blockDiagonal (fun _ : E => A)) (blockDiagonal (fun _ : E => C)) := by
  obtain ⟨u,hu,h⟩ := h
  refine ⟨u,hu,?_⟩
  rw [blockDiagonal_map _ _ (map_zero f),blockDiagonal_map _ _ (map_zero f),h,
    ← blockDiagonal_smul]
  rfl

end Models

end Singmaster.Growing.Transport
