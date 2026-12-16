import Growing07.Price.Scales
import Growing07.Price.WholeWord

/-! # Four cuts and the final marked-word contradiction -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat
open scoped Classical

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {C α D E δ J P O B V K F : Type}
  [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite O] [Finite B] [Fintype V] [Field F] {R : UpperPrice F}
  {l G t n X e Lc logC d : ℝ} {m cap : ℕ}

/-- Dimension bounds on the four flattenings of one error after
suppressing the input mask. -/
def BoardCaps (V : Type) [Finite V] (α : Type) [Finite α] (n X e d : ℝ)
    (Z : Bare C B D E δ J O → F) : Prop :=
  ∀ i, CutRank (sheetL C B D E δ J (B × O)) Z i
    (cutCaps (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D))
      d (log (Nat.card B)) (log (Nat.card V)) n X e i)

lemma scaled_error (s : Scales l G t n X e Lc logC)
    (hb : Barycentric R (common l G t) cap 1)
    (hf : Nat.card (Bare C B D E δ J O) ≤ cap)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X)
    (hv : log (Nat.card V) ≤ log (Nat.card B) + n * logC)
    {Z : Bare C B D E δ J O → F} (hr : BoardCaps V α n X e d Z) (f : D → α) :
    R.Cheap (withPacket l G t C α D E δ J O B) (restore f Z)
      (errCost l G t X (log (Nat.card B)) (refCost l G t
        (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d)) := by
  have h := four_cuts hb s.hl s.hG s.ht le_rfl hf hr
  exact (restore_cheap f h).mono (s.error _ _ hx hy (log_natCast_nonneg _) hv)

variable [Field K] [Fintype P] [NeZero m] [Nonempty B]
  {U Z : Sheet C α D E δ J P → 𝓞 K} {C₀ : Sheet C α D E δ J O → 𝓞 K}
  {H : ColdPrice K} {ρ : 𝓞 K →+* F}

/-- The one integral tensor for which recovery is required is `focus`.
All other integral tensors only need the upper direction of reduction. -/
abbrev FocusSim (R : UpperPrice F) (l G t : ℝ) (m cap : ℕ)
    (H : ColdPrice K) (ρ : 𝓞 K →+* F)
    (U : Sheet C α D E δ J P → 𝓞 K) (C₀ : Sheet C α D E δ J O → 𝓞 K) :=
  Simultaneous R (common l G t) cap 1 H ρ
    (fun _ : Unit => reviewed l G t m C α D E δ J P O)
    (fun _ => focus m U C₀)

theorem comparison (s : Scales l G t n X e Lc logC)
    (hSim : FocusSim R l G t m cap H ρ U C₀)
    (hword : Words H (coords l G t .M) (landed l G t C α D E δ J P)
      (m+1) Lc (ιₐ K ∘ U) (ιₐ K ∘ Z))
    (hu : H.val (landed l G t C α D E δ J P) (ιₐ K ∘ U) ≤
      ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d +
        (l+G+t)*n))
    (hc : ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d -
        t^2*X - (l+G+t)*n) ≤ H.val (landed l G t C α D E δ J O) (ιₐ K ∘ C₀))
    (hm : exp (100*X) ≤ (m:ℝ)+1) (hm' : (m:ℝ)+1 ≤ 2 * exp (100*X))
    (hf : Nat.card (Bare C B D E δ J O) ≤ cap)
    (hf' : Nat.card (RX m C α D E δ J P O) * (Nat.card B)^2 ≤ cap)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X)
    (hv : log (Nat.card V) ≤ log (Nat.card B) + n * logC)
    (f : α → V → B → F) (g : δ → B → O → V → P → F)
    (mask : D → α) (E₁ E₂ : Bare C B D E δ J O → F)
    (h₁ : act f g (ρ ∘ U) = restore mask E₁)
    (h₂ : act f g (ρ ∘ Z) - tmul (ρ ∘ C₀) (wire B F) = restore mask E₂)
    (h₃ : BoardCaps V α n X e d E₁)
    (h₄ : BoardCaps V α n X e d E₂) : False := by
  let H₀ := H.real (landed l G t C α D E δ J P) (ιₐ K ∘ U)
  let b := log (Nat.card B)
  let v := log (Nat.card V)
  let ref := refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d
  have hur := hSim.reduce (H.val_eq_real (landed l G t C α D E δ J P) hword.1).le
  have hw (k : ℕ) (hk : 0 < k) (hk' : k ≤ m+1) :
      R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) k)
        (markedTensor k (ρ ∘ U) (ρ ∘ Z)) (k*H₀ + Lc) := by
    rw [←markedTensor_map]
    apply hSim.reduce
    rw [markedTensor_map]
    exact hword.2 _ hk hk'
  have hw₁ := hw m (NeZero.pos _) (Nat.le_succ _)
  have hw₂ := hw (m+1) (Nat.succ_pos _) le_rfl
  rw [Nat.cast_add,Nat.cast_one] at hw₂
  have hu₁ := scaled_error s hSim.bary hf hx hy hv h₃ mask
  have hu₂ := scaled_error s hSim.bary hf hx hy hv h₄ mask
  rw [←h₁] at hu₁
  rw [←h₂] at hu₂
  have ht := focus_wire_cheap f g s.hl s.hG (zero_le_one.trans s.hc) hu₂ hu₁ hur hw₁ hw₂
  rw [←map_focus] at ht
  have hup := hSim.recover () ht ⟨_, mem_sites _ _ _ .A⟩ (reviewed_supp ..)
    (mem_sites _ _ _ .A) (mem_sites _ _ _ .T) (width_sites_le s.hl s.hG s.ht) hf'
  rw [map_focus,dist_AT s.hl s.hG] at hup
  have hlo := focus_lower H.toPrice m hword.1 hc
  have hle := (add_le_add hlo le_rfl).trans hup
  rw [← WithBot.coe_add,WithBot.coe_le_coe] at hle
  rw [H.val_eq_real _ hword.1,WithBot.coe_le_coe] at hu
  have ⟨hlog,hlog'⟩ := word_log hm hm'
  exact (s.separation m hu hv hlog hlog').not_ge hle

end Singmaster.Growing.Price
