import Growing07.Price.Mark

/-!
# The ideal marked word

Only the tested position has an ideal probe. Each diagonal summand has a
visible copy of its label at A, M and T. Their partial direct sum therefore
earns the width of the triangle, not just the distance A--T.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat
open scoped Classical

variable {C α D E δ J P O K F : Type} {m : ℕ}

def focusTerm [Zero K] [CommMonoid K] (i : Fin (m+1))
    (U : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K)
    (z : RX m C α D E δ J P O) : K :=
  if position i z ∧ z.1.1 = i then C₀ (slot i z) * tpow U m (suffix i z) else 0

def focus [CommSemiring K] (m : ℕ)
    (U : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K) :
    RX m C α D E δ J P O → K :=
  ∑ i : Fin (m+1), focusTerm i U C₀

theorem map_focus [CommSemiring K] [CommSemiring F] (m : ℕ) (ρ : K →+* F)
    (U : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K) :
    ρ ∘ focus m U C₀ = focus m (ρ ∘ U) (ρ ∘ C₀) := by
  funext z
  simp [focus,focusTerm,apply_ite ρ]

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite P] [Finite O] [Field K]

omit [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J] [Finite P] [Finite O] in
lemma focus_block (l G t : ℝ) (m : ℕ) (U : Sheet C α D E δ J P → K)
    (C₀ : Sheet C α D E δ J O → K) :
    IsBlock (tri l G t) (reviewed l G t m C α D E δ J P O) (fun i => focusTerm i U C₀) := by
  intro s hs i j x y h hx hy
  have h₁ : position i x ∧ x.1.1 = i := by
    exact by_contradiction fun e => hx (ite_eq_right e)
  have h₂ : position j y ∧ y.1.1 = j := by
    exact by_contradiction fun e => hy (ite_eq_right e)
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · exact h₁.1.1.symm.trans ((h.2.1.1 rfl).trans h₂.1.1)
  · exact h₁.2.symm.trans ((h.1.1 rfl).trans h₂.2)
  · exact h₁.1.2.symm.trans ((h.2.1.2 rfl).trans h₂.1.2)

lemma focus_pull (l G t : ℝ) (i : Fin (m+1)) (U : Sheet C α D E δ J P → K)
    (C₀ : Sheet C α D E δ J O → K) (p₀ : P) :
    (reviewed l G t m C α D E δ J P O).Res (focusTerm i U C₀)
      ((landed l G t C α D E δ J O).prod ((landed l G t C α D E δ J P).pow m))
      (tmul C₀ (tpow U m)) := by
  let X := Sheet C α D E δ J P
  let Y := Sheet C α D E δ J O
  let f (z : Y × (Fin m → X)) : RX m C α D E δ J P O :=
    ((i, i.insertNth (α:=fun _ => X) (changeProbe z.1 p₀) z.2), (i,i), z.1.2.2.2.2.2)
  have hf : tmul C₀ (tpow U m) = focusTerm i U C₀ ∘ f := by
    funext z
    have hs : suffix i (f z) = z.2 := by
      funext j
      exact Fin.insertNth_apply_succAbove (α:=fun _ => X) _ _ _ _
    have ht : slot i (f z) = z.1 := by
      dsimp only [slot,f]
      rw [Fin.insertNth_apply_same]
      rfl
    rw [Function.comp_apply, focusTerm, ite_eq_left (by exact ⟨⟨rfl,rfl⟩,rfl⟩), hs, ht]
    rfl
  rw [hf]
  apply Layout.res_pull
  intro s x y h
  have h₁ := h.1
  rw [landed_eq] at h₁
  refine ⟨⟨fun _ => rfl, ?_⟩, ⟨fun _ => rfl,fun _ => rfl⟩,h₁.2.2.2.2.2⟩
  intro j
  dsimp only [f]
  rcases eq_or_ne j i with rfl|hji
  · rw [Fin.insertNth_apply_same,Fin.insertNth_apply_same,landed_eq]
    exact ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2.1,fun _ => rfl⟩
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
    rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
    exact h.2 k

theorem focus_lower (p : PlanePrice (trivAV K)) {l G t c : ℝ} (m : ℕ)
    {U : Sheet C α D E δ J P → K} {C₀ : Sheet C α D E δ J O → K}
    (hu : U ≠ 0) (hc : (c : WithBot ℝ) ≤ p.val (landed l G t C α D E δ J O) C₀) :
    ↑(c + m * p.real (landed l G t C α D E δ J P) U +
      width (tri l G t) * log (m+1)) ≤
    p.val (reviewed l G t m C α D E δ J P O) (focus m U C₀) := by
  obtain ⟨z,_⟩ := Function.ne_iff.mp hu
  rw [show (m:ℝ)+1 = (Fintype.card (Fin (m+1)) : ℝ) by simp]
  apply shared_lower p (Finset.insert_nonempty ..) (focus_block l G t m U C₀)
  intro i
  refine le_trans ?_ (p.val_le_of_res (focus_pull l G t i U C₀ z.2.2.2.2.2))
  rw [p.val_tmul,p.val_tpow,p.val_eq_real _ hu,←WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_add]
  exact add_le_add hc le_rfl
