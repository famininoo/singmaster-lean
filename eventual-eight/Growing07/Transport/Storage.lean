import Growing07.Transport.Reserve

/-!
# Constructing the shared repair window
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport Real

variable {σ I : Type} [Fintype σ] [DecidableEq σ] {s K M b : ℕ} [NeZero s]
  {P : Profile σ s} {Gm : Geometry σ s} {ℓ : I → ℕ}
  {X B T : ℝ}

structure Storage (Gm : Geometry σ s) (ℓ : I → ℕ) (X B T : ℝ) (M K : ℕ) : Prop where
  x : 1 ≤ X
  t : 1 ≤ T
  ample : nodesLog s + 2*X ≤ B/2
  snug : nodesLog s + 2*X ≤ T
  m : 0 < M
  big : gain σ s * ((gain σ s+1)*(Gm.Ar*M)) ≤ radius B
  steps : (Gm.Ar*M:ℕ) ≤ exp T
  pos : ∀ i, 0 < ℓ i
  prime : ∀ i, (ℓ i).Coprime Gm.c₀
  cost : ∀ i, log (ℓ i) ≤ T
  depth : ∀ i, (Window.modulus s (ℓ i):ℝ) + exp (nodesLog s + 2*X) ≤ K
  bound : ∀ i, (gain σ s+1)*(Gm.c₀*Window.modulus s (ℓ i) + K) ≤ M

namespace Storage
variable (v : Storage Gm ℓ X B T M K) (f : Thin P (exp (-X)))
  (hb : 0 < b) (hb' : (b:ℝ) ≤ exp (-9*X)*P.q)

include v in
theorem buffer : 1 ≤ B := by
  linarith only [v.ample,v.x,nodesLog_nonneg s]

include v hb' in
theorem width (i : I) : (ℓ i:ℝ)^b ≤ exp (baseCost P.q T X) := by
  have hl : (0:ℝ) < ℓ i := by exact_mod_cast v.pos i
  have hq : (b:ℝ) ≤ P.q := hb'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (exp_le_one_iff.mpr (by linarith only [v.x])))
  apply (log_le_iff_le_exp (pow_pos hl _)).mp
  rw [log_pow]
  apply (mul_le_mul hq (v.cost i) (log_natCast_nonneg _) (Nat.cast_nonneg _)).trans
  exact le_div_self (mul_nonneg (Nat.cast_nonneg P.q) (zero_le_one.trans v.t))
    (exp_pos _) (exp_le_one_iff.mpr (by linarith only [v.x]))

def window : Window P where
  geom := Gm
  mesh := f.mesh
  B := B
  Bpos := zero_le_one.trans v.buffer
  M := M
  Mpos := v.m
  big := v.big
  margin := (f.nodes_cap (X:=X) le_rfl).trans (exp_monotone v.ample)
  T := T
  Tpos := zero_le_one.trans v.t
  steps := v.steps
  nodes := (f.nodes_cap (X:=X) le_rfl).trans (exp_monotone v.snug)
  b := b
  bpos := hb
  bmax := f.precision_nat v.x le_rfl hb'
  ε := exp (-X)
  precision := f.precision v.x le_rfl hb'
  W := baseCost P.q T X
  Wpos := baseCost_nonneg P.q X (zero_le_one.trans v.t)

theorem reserve : Reserve (v.window f hb hb') Gm ℓ K X T := by
  have hfee := low_fee f v.t (X:=X) le_rfl
  have hoff : exp (-B/2) ≤ exp (-X) := exp_monotone
    (by linarith only [v.ample,nodesLog_nonneg s,v.x])
  refine ⟨⟨fun i => ⟨v.pos i,v.prime i,v.width hb' i⟩,v.bound⟩,
    v.depth,hb',v.x,v.t,rfl,rfl,?_,?_⟩
  · change (Gm.nr:ℝ)*(baseCost P.q T X + f.mesh.fee T) ≤ Gm.nr * unitCost s * baseCost P.q T X
    rw [mul_assoc (Gm.nr:ℝ) (unitCost s)]
    exact mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg _)
  · change (Gm.nr:ℝ)*(f.mesh.err + dimCap σ s P.a*exp (-X) +
      2*(offsetCost σ s Gm.c₀ 1 * exp (-B/2))) ≤ _
    rw [f.err,fillLoss]
    have ha : 0 ≤ offsetCost σ s Gm.c₀ 1 := by unfold offsetCost; positivity
    have hu := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hoff ha) (Nat.cast_nonneg Gm.nr)
    linarith only [hu]

theorem log_pad :
    log (Fintype.card (v.window f hb hb').Pad) ≤ cardCoeff σ s * B + log P.q := by
  have hl := f.log_slots ((f.nodes_cap (X:=X) le_rfl).trans (exp_monotone v.ample))
  have hu := log_card_level (σ:=σ) (s:=s) (zero_le_one.trans v.buffer)
  have hv := mul_le_mul_of_nonneg_left v.buffer (Nat.cast_nonneg (W₀ σ s))
  change log (Fintype.card (f.mesh.Slots × Level σ s B)) ≤ _
  rw [log_card_prod]
  unfold cardCoeff W₀ at *
  linarith only [hl,hu,hv,v.buffer,(Nat.cast_nonneg (Fintype.card (Slot σ s)) : (0:ℝ) ≤ _)]

end Storage
end Singmaster.Growing.Transport.Schedule
