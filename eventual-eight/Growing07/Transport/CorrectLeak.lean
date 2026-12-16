import Growing07.Transport.Correct

/-!
# Leakage of a corrected Hermite axis

On orders r with r+b < ν, corrected rows are linear combinations of
rows at the same output node. The remaining m*b possible rows each cost
only the dimension of the packet ambient space.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Axis

open Polynomial Finset Matrix
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] {m ν b : ℕ}

def mix [DecidableEq V] (b : ℕ) (w : ℕ → K) :
    Matrix (Slot m ν × V) (Slot m ν × V) K :=
  .of fun i i' => ∑ l ∈ range b,
    if h : i.1.2.val + l < ν then
      if ((i.1.1, ⟨i.1.2.val+l,h⟩),i.2) = i' then w l * ((i.1.2.val+l).choose l:K) else 0
    else 0

omit [Fintype B] in
lemma mix_apply [DecidableEq V] (b : ℕ) (w : ℕ → K)
    (A : Matrix (Slot m ν × V) (Slot m ν × B) K)
    (i : Slot m ν × V) (j : Slot m ν × B)
    (h : i.1.2.val+b ≤ ν) :
    (mix (m:=m) (ν:=ν) (V:=V) b w * A) i j = ∑ l ∈ range b,
      if hl : i.1.2.val + l < ν then
        w l * ((i.1.2.val+l).choose l:K) * A ((i.1.1, ⟨i.1.2.val+l,hl⟩),i.2) j else 0 := by
  simp only [mul_apply,mix,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h' : i.1.2.val+l < ν := (Nat.add_lt_add_left (mem_range.mp hl) _).trans_le h
  simp only [dite_eq_left h',ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]

omit [Fintype B] in
lemma mix_exact [DecidableEq V] (x : Slot m ν → Matrix V B K)
    (y : Fin m → Matrix V B K) (b : ℕ) (w : ℕ → K) (z : K)
    (i : Slot m ν × V) (j : Slot m ν × B) (h : i.1.2.val+b ≤ ν) :
    discrepancy x (fun j => y j.1) (corrected b w z) i j =
    (mix (m:=m) (ν:=ν) (V:=V) b w * discrepancy x (fun j => y j.1) (matrix z)) i j := by
  rw [mix_apply b w _ i j h,discrepancy_apply,corrected_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h' : i.1.2.val+l < ν := (Nat.add_lt_add_left (mem_range.mp hl) _).trans_le h
  rw [dite_eq_left h',discrepancy_apply,mul_assoc (w l * _)]
  rfl

lemma affected_rows (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : Slot m ν × V // ν ≤ i.1.2.val + b} ≤ m*b*Fintype.card V := by
  let f : {i : Slot m ν × V // ν ≤ i.1.2.val + b} → (Fin m × Fin b) × V :=
    fun i => ((i.1.1.1, ⟨i.1.1.2.val + b - ν, by have := i.1.1.2.isLt; omega⟩),i.1.2)
  have hi : Function.Injective f := by
    rintro ⟨⟨⟨i,r⟩,v⟩,hi⟩ ⟨⟨⟨j,s⟩,w⟩,hj⟩ e
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at e
    obtain ⟨⟨rfl,e⟩,rfl⟩ := e
    have he : r = s := Fin.ext (by simp only at hi hj; omega)
    subst s
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem corrected_leak {x : Slot m ν → Matrix V B K} {y : Fin m → Matrix V B K}
    (b : ℕ) (w : ℕ → K) {z : K} {r : ℝ}
    (h : LowRank r (discrepancy x (fun j => y j.1) (matrix z))) :
    LowRank (r + m * b * (Fintype.card V:ℝ))
      (discrepancy x (fun j => y j.1) (corrected b w z)) := by
  classical
  let Q := mix (m:=m) (ν:=ν) (V:=V) b w * discrepancy x (fun j => y j.1) (matrix z)
  let Z := discrepancy x (fun j => y j.1) (corrected b w z)
  have he : LowRank (m*b*(Fintype.card V:ℝ)) (Z-Q) := by
    refine (LowRank.of_rows (fun i : Slot m ν × V => ν ≤ i.1.2.val+b) ?_).mono ?_
    · intro i j hi
      rw [Matrix.sub_apply,sub_eq_zero]
      exact mix_exact x y b w z i j (lt_of_not_ge hi).le
    · exact_mod_cast affected_rows m ν b V
  have hQ : LowRank r Q := h.mul_left _
  simpa only [add_sub_cancel] using hQ.add he

/-- Dimensionless version for the packet bounds. -/
theorem corrected_leak_rate {x : Slot m ν → Matrix V B K} {y : Fin m → Matrix V B K}
    (w : ℕ → K) {z : K} {r ω c : ℝ}
    (h : LowRank (r*(m*ν)*Fintype.card B) (discrepancy x (fun j => y j.1) (matrix z)))
    (hb : b ≤ ω*ν) (hc : Fintype.card V ≤ c * (Fintype.card B:ℝ)) :
    LowRank ((r+c*ω)*(m*ν)*Fintype.card B)
      (discrepancy x (fun j => y j.1) (corrected b w z)) := by
  apply (corrected_leak b w h).mono
  calc
    _ ≤ r * (m * ν) * Fintype.card B + m*(ω*ν)*(c*Fintype.card B) :=
      add_le_add_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) hc
          (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hb))) _
    _ = _ := by ring

end Singmaster.Growing.Transport.Axis
