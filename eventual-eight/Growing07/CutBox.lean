import Growing07.ProbeIndex
import Growing07.CutJet
import Growing07.Price.Extract

/-! Triangular truncation through a lower set.  A fourth column leg
is sent to a selector, the remaining three admit a single total index. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

variable {σ H T J K O : Type} [Field K] [Fintype H] [Fintype J]
  {ord : H → Ord σ}

structure Lower (ord : H → Ord σ) : Prop where
  inj : Function.Injective ord
  down : ∀ x u, u ≤ ord x → ∃ y, ord y = u

namespace Lower

theorem conv (h : Lower ord) (z : σ → K) (t : H) {m : Ord σ}
    (hm : m ≤ ord t) (P Q : Poly σ K) :
    jet z m (P*Q) = ∑ x, if ord x ≤ m then
      jet z (ord x) P * jet z (m-ord x) Q else 0 := by
  rw [jet_mul,←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun x _ => (ord x,m-ord x))
  · intro x hx
    exact Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (Finset.mem_filter.mp hx).2)
  · intro x _ y _ hxy
    exact h.inj (congrArg Prod.fst hxy)
  · rintro ⟨a,b⟩ hab
    have ha : a ≤ m := (antidiag_le hab).1
    obtain ⟨x,hx⟩ := h.down t a (ha.trans hm)
    have he : a+b=m := Finset.mem_antidiagonal.mp hab
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.symm ▸ ha⟩,?_⟩
    rw [hx,←he,add_tsub_cancel_left]
  · exact fun x _ => rfl

def tail (z : σ → K) (L : Matrix O J K) (m a : Ord σ) (P : J → Poly σ K) (o : O) :=
  if a ≤ m then (L *ᵥ fun j => jet z (m-a) (P j)) o else 0

theorem step (h : Lower ord) (z : σ → K) (L : Matrix O J K) (t : H)
    (a : Ord σ) (P : Poly σ K) (Q : J → Poly σ K) (o : O) :
    tail z L (ord t) a (fun j => P * Q j) o =
      ∑ i, jet z (ord i) P * tail z L (ord t) (a + ord i) Q o := by
  by_cases ha : a ≤ ord t
  · simp only [tail,ha,ite_true,mulVec,dotProduct,h.conv z t (tsub_le_self (b:=a)),
      le_tsub_iff_left ha,tsub_tsub,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · simp only [mul_zero,Finset.sum_const_zero]
  · have hh : ∀ i, ¬a + ord i ≤ ord t :=
      fun i hi => ha (le_self_add.trans hi)
    simp [tail,ha,hh]

def Dual (z : T → σ → K) (ord : H → Ord σ)
    (v : J → Poly σ K) (L : Matrix (T × H) J K) : Prop :=
  ∀ a t, (L *ᵥ fun j => jet (z a) (ord t) (v j)) =
    fun o => if o = (a,t) then 1 else 0

theorem dual [Finite T] {z : T → σ → K} {v : J → Poly σ K}
    (hi : LinearIndependent K (fun x : T × H => fun j => jet (z x.1) (ord x.2) (v j))) :
    ∃ L, Dual z ord v L := by
  obtain ⟨q,hq⟩ := Price.dual_rows (fun a t j => jet (z a) (ord t) (v j)) hi
  refine ⟨Matrix.of fun o j => q o.1 o.2 j,?_⟩
  intro a t
  funext ⟨b,i⟩
  simpa only [mulVec,dotProduct,of_apply,mul_comm,Prod.mk.injEq] using hq b i a t

omit [Fintype H] in
theorem last (h : Lower ord) {z : T → σ → K} {v : J → Poly σ K}
    {L : Matrix (T × H) J K} (hl : Dual z ord v L)
    (a : T) (t : H) (m : Ord σ) (o : T × H) :
    tail (z a) L (ord t) m v o =
      if o.1 = a ∧ m + ord o.2 = ord t then 1 else 0 := by
  rcases o with ⟨b,i⟩
  by_cases hm : m ≤ ord t
  · obtain ⟨u,hu⟩ := h.down t (ord t-m) tsub_le_self
    have he : m+ord i = ord t ↔ i = u := by
      rw [←h.inj.eq_iff,hu]
      constructor
      · intro e
        rw [←e,add_tsub_cancel_left]
      · intro e
        rw [e,add_tsub_cancel_of_le hm]
    simp only [tail,hm,ite_true,←hu,hl a u,Prod.mk.injEq,he]
  · have hn : m + ord i ≠ ord t := fun e => hm (le_self_add.trans_eq e)
    simp [tail,hm,hn]

theorem triple (h : Lower ord) {z : T → σ → K} {v : J → Poly σ K}
    {L : Matrix (T × H) J K} (hl : Dual z ord v L)
    (a : T) (t : H) (o : T × H) (j k l : J) :
    (L *ᵥ fun m => jet (z a) (ord t) (v j * (v k * (v l * v m)))) o =
      ∑ u, ∑ y, ∑ w, if o.1 = a ∧ ord u + ord y + ord w + ord o.2 = ord t then
        jet (z a) (ord u) (v j) * jet (z a) (ord y) (v k) * jet (z a) (ord w) (v l)
        else 0 := by
  have he := h.step (z a) L t 0 (v j) (fun m => v k * (v l * v m)) o
  rw [tail,ite_eq_left zero_le,tsub_zero] at he
  rw [he]
  simp only [h.step,h.last hl,zero_add,Finset.mul_sum,mul_ite,mul_one,mul_zero,mul_assoc]

end Lower
theorem lower_multi (k r : ℕ) : Lower (@Probes.multi k r) := by
  refine ⟨Probes.multi_injective,?_⟩
  intro x u hu
  have hle (i : Probes.Vars k) : u i < r+1 :=
    lt_of_le_of_lt (hu i) (by rw [Probes.multi_apply]; exact (x i).isLt)
  refine ⟨fun i => ⟨u i,hle i⟩,?_⟩
  ext i
  simp only [Probes.multi_apply]

end Singmaster.Growing.Cuts
