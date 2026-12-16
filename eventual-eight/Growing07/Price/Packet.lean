import Growing07.Price.Fix

/-!
# Removing the choice of prime and comparison format

Only packet size varies in the two recovered formats. An arbitrary fixed
polynomial bound p^N for that size suffices. No growth assumptions on the
fixed factors are made when passing to the residue characteristics.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat OAI.NumberTheory.ABC.Witt
open scoped Classical

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K

variable {C α D E δ J P O K F : Type}
  [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite O] [Fintype P] [Field F] [Field K]
  {l G t n X e Lc logC d : ℝ} {m N s : ℕ}

/-- Residue-side local test and the two unmasked errors. -/
structure Packet (N p : ℕ) (n X e d logC : ℝ)
    (U Z : Sheet C α D E δ J P → F) (C₀ : Sheet C α D E δ J O → F) where
  B : Type
  V : Type
  [bfin : Finite B]
  [bpos : Nonempty B]
  [vfin : Fintype V]
  hB : Nat.card B ≤ p^N
  hV : log (Nat.card V) ≤ log (Nat.card B) + n * logC
  f : α → V → B → F
  g : δ → B → O → V → P → F
  mask : D → α
  E₁ : Bare C B D E δ J O → F
  E₂ : Bare C B D E δ J O → F
  h₁ : act f g U = restore mask E₁
  h₂ : act f g Z - tmul C₀ (wire B F) = restore mask E₂
  h₃ : BoardCaps V α n X e d E₁
  h₄ : BoardCaps V α n X e d E₂

lemma bare_card (C B D E δ J O : Type) :
    Nat.card (Bare C B D E δ J O) =
    Nat.card (Bare C Unit D E δ J O) * (Nat.card B)^2 := by
  simp only [Bare,Nat.card_prod,Nat.card_unique]
  ring

lemma format_bound {x b p N : ℕ} (h : x ≤ p) (hb : b ≤ p^N) :
    x*b^2 ≤ p^(2*N+1) := by
  rw [Nat.mul_comm 2 N,pow_succ p,pow_mul,Nat.mul_comm x]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hb _) h

variable [NumberField K] [NeZero s] {H : ColdPrice K}
  {U Z : Sheet C α D E δ J P → 𝓞 K} {C₀ : Sheet C α D E δ J O → 𝓞 K}

def Offers (s N : ℕ) [NeZero s] (n X e d logC : ℝ)
    (U Z : Sheet C α D E δ J P → 𝓞 K) (C₀ : Sheet C α D E δ J O → 𝓞 K) :=
  ∀ᶠ p : ℕ in atTop, ∀ (_ : Fact p.Prime) (ρ : 𝓞 K →+* ZMod p)
    (ρw : 𝓞 K →+* W p s (ZMod p)), W.base.comp ρw = ρ →
      Nonempty (Packet N p n X e d logC (ρ ∘ U) (ρ ∘ Z) (ρ ∘ C₀))

theorem Coherent.no_offer (hH : Coherent H) (a : Scales l G t n X e Lc logC)
    (hword : Words H (coords l G t .M) (landed l G t C α D E δ J P)
      m Lc (ιₐ K ∘ U) (ιₐ K ∘ Z))
    (hu : H.val (landed l G t C α D E δ J P) (ιₐ K ∘ U) ≤
      ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d +
        (l+G+t)*n))
    (hc : ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d -
        t^2*X - (l+G+t)*n) ≤ H.val (landed l G t C α D E δ J O) (ιₐ K ∘ C₀))
    (hm : exp (100*X) ≤ m) (hm' : (m:ℝ) ≤ 2 * exp (100*X))
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X)
    (h : Offers s N n X e d logC U Z C₀) : False := by
  have hx₀ : 0 < X := by
    by_contra! hx'
    have hp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hx'
    linarith only [hp,a.parts.2.1]
  have hmp : 1 < m := by
    exact_mod_cast (one_lt_exp_iff.mpr (show 0 < 100*X by positivity)).trans_le hm
  cases m with
  | zero => omega
  | succ m =>
    have : NeZero m := ⟨by omega⟩
    rw [Nat.cast_succ] at hm hm'
    let T := fun _ : Unit => focus m U C₀
    let L := fun _ : Unit => reviewed l G t m C α D E δ J P O
    have hf := hH.frequent_comparison L T (common_pos a.hl a.hG a.ht).le
      (by norm_num : (0:ℝ) < 1) (2*N+1) s
    obtain ⟨p,⟨hp,ρ,ρw,R,hρ,hS⟩,hoff,h₀,h₁⟩ :=
      (hf.and_eventually (h.and ((eventually_ge_atTop (Nat.card (Bare C Unit D E δ J O))).and
        (eventually_ge_atTop (Nat.card (RX m C α D E δ J P O)))))).exists
    obtain ⟨@⟨B,V,_,_,_,hb,hv,f,g,mask,E₁,E₂,h₃,h₄,h₅,h₆⟩⟩ := hoff hp ρ ρw hρ
    exact comparison a hS hword hu hc hm hm'
      ((bare_card ..).trans_le (format_bound h₀ hb)) (format_bound h₁ hb) hx hy hv
      f g mask E₁ E₂ h₃ h₄ h₅ h₆

end Singmaster.Growing.Price
