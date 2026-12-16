import Growing07.Price.Difference

/-! # Pricing the two types of error in the marked test -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat
open scoped Classical

variable {C α D E δ J P O B V K : Type} {m : ℕ} {l G t : ℝ}

def withPacket (l G t : ℝ) (C α D E δ J O B : Type) :=
  (landed l G t C α D E δ J O).prod (Layout.wire (coords l G t .A) (coords l G t .T) B)

lemma local_at_slot (l G t : ℝ) (i : Fin (m+1)) :
    (tested l G t m C α D E δ J P O B).Local (withPacket l G t C α D E δ J O B)
      (fun y => (slot i y.1,y.2)) := by
  intro s x y h
  have hi := h.1.1.2 i
  refine ⟨?_,h.2⟩
  rw [landed_eq] at hi ⊢
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,h.1.2.2⟩

lemma position_pure [Field K] (l G t : ℝ) (i : Fin (m+1)) (q : Fin (m+1) → Prop) :
    (tested l G t m C α D E δ J P O B).Pure
      (fun y => if position i y.1 ∧ q y.1.1.1 then (1:K) else 0) := by
  let L := tested l G t m C α D E δ J P O B
  have ha : L.At (coords l G t .A)
      (fun y => if y.1.2.1.1 = i then (1:K) else 0) := by
    intro x y h
    dsimp only
    rw [h.1.2.1.1 rfl]
  have ht : L.At (coords l G t .T)
      (fun y => if y.1.2.1.2 = i then (1:K) else 0) := by
    intro x y h
    dsimp only
    rw [h.1.2.1.2 rfl]
  have hm : L.At (coords l G t .M) (fun y => if q y.1.1.1 then (1:K) else 0) := by
    intro x y h
    dsimp only
    rw [h.1.1.1 rfl]
  convert (ha.pure.mul ht.pure).mul hm.pure using 1
  funext y
  simp [position]
  split_ifs <;> grind

section
variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite P] [Finite O] [Finite B] [Field K] {R : UpperPrice K}
  {Z Z₀ : Sheet C α D E δ J O × (B × B) → K}
  {U : Sheet C α D E δ J P → K} {W : Fin m × (Fin m → Sheet C α D E δ J P) → K}

theorem diagError_cheap (i : Fin (m+1)) {c d : ℝ}
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) Z₀ c)
    (hu : R.Cheap (landed l G t C α D E δ J P) U d) :
    R.Cheap (tested l G t m C α D E δ J P O B) (diagError i Z₀ U) (c+m*d) := by
  refine (hz.tmul (hu.tpow m)).of_pull_mul
    (fun y => ((slot i y.1,y.2),suffix i y.1)) _ ?_
    (position_pure _ _ _ i (fun j => j = i)) ?_
  · intro s x y h
    exact ⟨local_at_slot _ _ _ i _ h,fun j => h.1.1.2 _⟩
  · intro y
    simp [diagError]

variable [NeZero m]

theorem sideError_cheap (i : Fin (m+1)) {c d : ℝ}
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) Z c)
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) m) W d) :
    R.Cheap (tested l G t m C α D E δ J P O B) (sideError i Z W) (c+d) := by
  refine (hz.tmul hw).of_pull_mul
    (fun y => ((slot i y.1,y.2),collapse i y.1.1.1,suffix i y.1)) _ ?_
    (position_pure _ _ _ i (fun j => j ≠ i)) ?_
  · intro s x y h
    exact ⟨local_at_slot _ _ _ i _ h,fun e => congrArg (collapse i) (h.1.1.1 e),
      fun j => h.1.1.2 _⟩
  · intro y
    simp [sideError]

theorem difference_cheap {c d Lc : ℝ}
    (hc : 0 ≤ Lc)
    (hz₀ : R.Cheap (withPacket l G t C α D E δ J O B) Z₀ c)
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) Z c)
    (hu : R.Cheap (landed l G t C α D E δ J P) U d)
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) m) W (m*d+Lc)) :
    R.Cheap (tested l G t m C α D E δ J P O B) (∑ a, bothErrors Z₀ Z U W a)
      (c + (m*d + Lc) + width (sites l G t) * (log (m+1) + log 2)) := by
  have e : log (Fintype.card (Fin (m+1) × Bool)) = log (m+1) + log 2 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    exact log_mul (by positivity) (by norm_num)
  rw [←e]
  apply R.sum ⟨_,mem_sites _ _ _ .A⟩ (tested_supp ..)
  rintro ⟨i,_|_⟩
  · exact sideError_cheap i hz hw
  · exact (diagError_cheap i hz₀ hu).mono (by linarith only [hc])


/-- Exact cost after the two sums. The four-cut approximation, if any,
is already part of the single-factor error c. -/
def upperTotal (m : ℕ) (l G t d Lc v c : ℝ) : ℝ :=
  let s := 1 + l + G
  let w := width (sites l G t)
  max (((m:ℝ)+1)*d + Lc + s*log (m+1) + s*v)
    (c + (m*d + Lc) + w*(log (m+1) + log 2)) + w*log 2

end

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite O] [Finite B] [Field K] {R : UpperPrice K} [NeZero m]

theorem focus_wire_cheap [Fintype V] [Fintype P]
    {U' Z' : Sheet C α D E δ J P → K} {C₀ : Sheet C α D E δ J O → K}
    (f : α → V → B → K) (g : δ → B → O → V → P → K)
    {c d Lc : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (hc : 0 ≤ Lc)
    (hz₀ : R.Cheap (withPacket l G t C α D E δ J O B) (act f g Z' - tmul C₀ (wire B K)) c)
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) (act f g U') c)
    (hu : R.Cheap (landed l G t C α D E δ J P) U' d)
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) m)
      (markedTensor m U' Z') (m*d+Lc))
    (hw' : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) (m+1))
      (markedTensor (m+1) U' Z') (((m:ℝ)+1)*d+Lc)) :
    R.Cheap (tested l G t m C α D E δ J P O B)
      (tmul (focus m U' C₀) (wire B K)) (upperTotal m l G t d Lc (log (Nat.card V)) c) := by
  have h₁ := testMark_cheap f g hw'
  rw [dist_AT hl hG,Nat.card_fin,Nat.cast_add,Nat.cast_one] at h₁
  have h₂ := difference_cheap hc hz₀ hz hu hw
  rw [←difference] at h₂
  have h := h₁.sub h₂ ⟨_, mem_sites _ _ _ .A⟩ (tested_supp ..)
  rw [sub_sub_cancel] at h
  exact h

end Singmaster.Growing.Price
