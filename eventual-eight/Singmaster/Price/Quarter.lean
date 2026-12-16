import Singmaster.Price.Extract
import Singmaster.ProbeIndex

/-! # The retained subbox of the ideal coefficient tensor -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Probes Real StackBound
variable {k r : ℕ} {U : Fin 2 → ℕ}

def smallIdx (h : Idx k (r/4)) : Idx k r :=
  fun i => ⟨(h i).val,by have := (h i).isLt; omega⟩

def fullIdx (h : Idx k (r/4)) : Idx k r :=
  fun i => ⟨4 * (h i).val,by have := (h i).isLt; omega⟩

lemma four_small (h : Idx k (r/4)) :
    multi (fullIdx (r := r) h) = 4 • multi (smallIdx (r := r) h) := by
  ext i
  simp [Finsupp.smul_apply,fullIdx,smallIdx]

lemma small_inj : Function.Injective (@smallIdx k r) := by
  intro h g he
  funext i
  exact Fin.ext (congrArg (@Fin.val (r+1)) (congrFun he i))

lemma card_quarter (U : Fin 2 → ℕ) (k r : ℕ) :
    Fintype.card (Dir U k r) ≤ 4^(data k+5) * Fintype.card (Dir U k (r/4)) := by
  rw [card_dir,card_dir,mul_left_comm (4 ^ _),← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma log_quarter (hU : ∀ i, 0 < U i) (k r : ℕ) {n : ℝ}
    (hn : ((data k:ℝ)+5) * log 4 ≤ n) :
    log (Fintype.card (Dir U k r)) - n ≤ log (Fintype.card (Dir U k (r/4))) := by
  have hp (r : ℕ) : 0 < Fintype.card (Dir U k r) := by
    rw [card_dir]
    exact Nat.mul_pos (Nat.mul_pos (hU _) (hU _)) (by positivity)
  have hh := log_le_log (show 0 < (Fintype.card (Dir U k r) : ℝ) by exact_mod_cast hp r)
    (Nat.cast_le (α := ℝ) |>.mpr (card_quarter U k r))
  push_cast at hh
  rw [log_mul (by positivity) (by exact_mod_cast (hp (r/4)).ne'),log_pow] at hh
  push_cast at hh
  linarith only [hn,hh]

variable {K α D E δ J : Type} [Field K] [Finite α] [Finite D] [Fintype E] [Finite δ]
  [Nonempty α] [Nonempty D] [Nonempty δ] [Fintype J]

/-- The ideal price bound with the actual multivariate orders and
only the scale hypothesis n ≥ (#variables)·log 4. -/
theorem idealZero_dir (P : PlanePrice (trivAV K)) {l G t : ℝ}
    (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ t)
    (U' : Type) [Finite U'] {f : D → α} {g : E → δ}
    (B : Labels U → Matrix E D K) (v : Labels U → Idx k r → J → K)
    (hv : LinearIndependent K (fun q : Dir U k r => v q.1 q.2))
    (hf : Balanced f) (hg : Balanced g) (hc : Nat.card D = Nat.card E)
    (hr : ∀ a, HasLeftInv (B a)) (hU : ∀ i, 0 < U i)
    {n X : ℝ} (hn : ((data k:ℝ)+5) * log 4 ≤ n)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X) :
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
        (l+G+t)*log (Fintype.card (Dir U k r)) - t^2*X - (l+G+t)*n) ≤
      P.val (zeroL l G t U' (Labels U) (Idx k r) J α D E δ)
        (idealZero U' f g B multi v) := by
  have hne : Nonempty (Dir U k (r/4)) :=
    ⟨fun i => ⟨0,hU i⟩,fun _ => 0⟩
  refine idealZero_lower P hl hG ht U' B multi v hv
    (I := Dir U k (r/4)) Prod.fst (fun i => smallIdx i.2) (fun i => fullIdx i.2)
    (fun i => four_small i.2) ?_ hf hg hc hr (log_quarter hU _ _ hn) hx hy
  intro a b he
  have eq := Prod.mk.inj he
  exact Prod.ext eq.1 (small_inj (multi_injective eq.2))

end Singmaster.Price
