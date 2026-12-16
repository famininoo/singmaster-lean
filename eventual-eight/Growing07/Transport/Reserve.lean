import Growing07.Transport.Passage

/-!
# Reserves for the auxiliary graph and repaired lines

The log-cost scale for a single auxiliary correction is q T / exp(-X).
At most a fixed multiple of it is paid per word. In particular the
number of vertices of the original permutation never appears.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport Real Finset

variable {σ I R : Type} [Fintype σ] [DecidableEq σ] {s K n : ℕ} [NeZero s]
  {P : Profile σ s} {Gm : Geometry σ s} {w : Window P} {ℓ : I → ℕ}
  {X T A L ω : ℝ}

def baseCost (q : ℕ) (T X : ℝ) := q*T/exp (-X)
def unitCost (s : ℕ) := 1+12*nodesCoeff s
def fillCost (Gm : Geometry σ s) := Gm.nr * unitCost s
def extraCost (Gm : Geometry σ s) := Gm.n * (2*fillCost Gm + unitCost s)
def fillLoss (Gm : Geometry σ s) (a : ℝ) :=
  Gm.nr * (noise σ s a + dimCap σ s a + 2 * offsetCost σ s Gm.c₀ 1)
def extraLoss (Gm : Geometry σ s) (a : ℝ) :=
  lossCoeff Gm a + Gm.n * (2*fillLoss Gm a + dimCap σ s a)

theorem dim_nonneg (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] {a : ℝ} (ha : 0 < a) :
    0 ≤ dimCap σ s a := by
  unfold dimCap; have := cap_pos s; positivity

theorem baseCost_nonneg (q : ℕ) (X : ℝ) (hT : 0 ≤ T) : 0 ≤ baseCost q T X := by
  unfold baseCost; positivity

theorem unitCost_nonneg (s : ℕ) [NeZero s] : 0 ≤ unitCost s := by
  unfold unitCost; have := nodes_pos s; positivity

theorem fillCost_nonneg (Gm : Geometry σ s) : 0 ≤ fillCost Gm := by
  unfold fillCost; have := unitCost_nonneg s; positivity

theorem extraCost_nonneg (Gm : Geometry σ s) : 0 ≤ extraCost Gm := by
  unfold extraCost; have := unitCost_nonneg s; have := fillCost_nonneg Gm; positivity

theorem fillLoss_nonneg (Gm : Geometry σ s) {a : ℝ} (ha : 0 < a) : 0 ≤ fillLoss Gm a := by
  have := noise_pos σ s ha
  have := dim_nonneg σ s ha
  unfold fillLoss offsetCost; positivity

theorem extraLoss_nonneg (Gm : Geometry σ s) {a : ℝ} (ha : 0 < a) : 0 ≤ extraLoss Gm a := by
  have := lossCoeff_nonneg Gm ha
  have := fillLoss_nonneg Gm ha
  have := dim_nonneg σ s ha
  unfold extraLoss; positivity

omit [DecidableEq σ] in
theorem low_fee (h : Thin P ω) (hT : 1 ≤ T) (hw : exp (-X) ≤ ω) :
    baseCost P.q T X + h.mesh.fee T ≤ unitCost s * baseCost P.q T X := by
  have ht := zero_le_one.trans hT
  have hp := h.pos
  have hc := nodes_pos s
  apply (add_le_add_right (h.fee ht) (baseCost P.q T X)).trans
  apply le_trans (b:=baseCost P.q T X + 6 * (nodesCoeff s / exp (-X) * P.q) * (2*T))
  · have : T+1 ≤ 2*T := by linarith only [hT]
    gcongr
  unfold baseCost unitCost
  apply le_of_eq; ring

structure Reserve (w : Window P) (Gm : Geometry σ s) (ℓ : I → ℕ) (K : ℕ) (X T : ℝ) : Prop where
  room : w.Room ℓ K
  depth : ∀ i, (Window.modulus s (ℓ i):ℝ) + exp (nodesLog s + 2*X) ≤ K
  precision : (w.b:ℝ) ≤ exp (-9*X)*P.q
  x : 1 ≤ X
  t : 1 ≤ T
  travel : w.T = T
  weight : w.W = baseCost P.q T X
  fee : w.fee ≤ fillCost Gm * baseCost P.q T X
  leak : w.err ≤ fillLoss Gm P.a * exp (-X)

namespace Reserve
variable (c : Reserve w Gm ℓ K X T)
include c

theorem step_fee (f : Funded Gm P L ω) (hw : exp (-X) ≤ ω) :
    Gm.stepH (w.lineFee f.toThin.mesh (drive Gm L)) ≤
      (feeCoeff Gm * P.q * (L / ω) + extraCost Gm * baseCost P.q T X,
        extraCost Gm * baseCost P.q T X) := by
  have ht := baseCost_nonneg P.q X (zero_le_one.trans c.t)
  have hut := mul_nonneg (unitCost_nonneg s) ht
  have h₀ := mul_le_mul_of_nonneg_left c.fee (Nat.cast_nonneg Gm.n)
  have h₁ := mul_le_mul_of_nonneg_left
    (low_fee f.toThin c.t hw) (Nat.cast_nonneg Gm.n)
  have h₂ := mul_nonneg (Nat.cast_nonneg Gm.n) hut
  constructor
  · simp only [Geometry.stepH,Prod.smul_fst,Window.lineFee,Prod.fst_add]
    rw [nsmul_eq_mul]
    unfold extraCost
    linarith only [h₀,h₂,f.fee]
  · simp only [Geometry.stepH,Prod.smul_snd,Window.lineFee,Prod.snd_add,c.weight,c.travel]
    rw [nsmul_eq_mul]
    unfold extraCost
    linarith only [h₀,h₁]

theorem step_error (f : Funded Gm P L ω) (hw : exp (-X) ≤ ω) :
    Gm.stepErr L (nodesLog s) (w.lineErr f.toThin.mesh (exp (-X))) ≤
      extraLoss Gm P.a * ω := by
  have h₁ := mul_le_mul_of_nonneg_left
    (c.leak.trans (mul_le_mul_of_nonneg_left hw (fillLoss_nonneg Gm P.pos)))
    (Nat.cast_nonneg Gm.n)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (dim_nonneg σ s P.pos))
    (Nat.cast_nonneg Gm.n)
  have h₃ := f.err
  unfold Geometry.stepErr at *
  unfold Window.lineErr extraLoss
  linarith only [h₁,h₂,h₃]

theorem travel_step [CommRing R] [IsDomain R] [CharZero R] (f : Funded Gm P L ω)
    (hw : exp (-X) ≤ ω) :
    Passage (w.route R ℓ) L (growth s L)
      (feeCoeff Gm * P.q * (L / ω) + extraCost Gm * baseCost P.q T X,
        extraCost Gm * baseCost P.q T X)
      (extraLoss Gm P.a * ω) (cardCoeff σ s * L + log P.q) := by
  have hk (i : I) : Window.modulus s (ℓ i) + f.toThin.mesh.m ≤ K := by
    exact_mod_cast (add_le_add_right (f.toThin.nodes_cap hw)
      (Window.modulus s (ℓ i):ℝ)).trans (c.depth i)
  have p := Geometry.folded_step (Gm:=Gm) (m:=f.toThin.mesh) (R:=R)
    f.nonneg f.node_margin (f.toThin.nodes f.nonneg f.floor) f.drive_pos f.node_drive f.step_drive
    c.room hk (f.toThin.precision_nat c.x hw c.precision) (f.toThin.precision c.x hw c.precision)
  exact ⟨_, f.log_length, p.mono (c.step_fee f hw) (c.step_error f hw)⟩

theorem folded [CommRing R] [IsDomain R] [CharZero R]
    (h : Account Gm P A L (exp (-X)) n) :
    Passage (w.route R ℓ) L (level s L n)
      (feeRate Gm A * P.q * level s L n + n * (extraCost Gm * baseCost P.q T X),
        n * (extraCost Gm * baseCost P.q T X))
      (extraLoss Gm P.a * packet s A (exp (-X)) n)
      (cardRate σ s * level s L n + P.q) :=
  h.trek (extraLoss_nonneg Gm P.pos) fun _ hi => c.travel_step (h.funded hi) (weight_floor ..)

end Reserve
end Singmaster.Growing.Transport.Schedule
