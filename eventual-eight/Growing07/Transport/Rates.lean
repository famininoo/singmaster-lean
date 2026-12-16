import Growing07.Transport.Mesh

/-!
# Per-step height, leakage, and entropy estimates
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Finset

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {ω T Y δ L A : ℝ} {Gm : Geometry σ s}

structure Ample (Gm : Geometry σ s) (a A : ℝ) : Prop where
  big : 32*(s:ℝ) ≤ A
  logA : 1 + log Gm.A ≤ A
  logN : 4*nodesLog s ≤ A
  small : 3*headroom s A ≤ 1
  thin : 4*W₀ σ s*(3*headroom s A) ≤ a

theorem Ample.one {a : ℝ} (h : Ample Gm a A) : 1 ≤ A := by
  linarith only [h.big,nat_one s]

theorem Ample.nonneg {a : ℝ} (h : Ample Gm a A) : 0 ≤ A := zero_le_one.trans h.one

theorem Ample.up {a : ℝ} (h : Ample Gm a A) (hle : A ≤ L) : Ample Gm a L := by
  have hp := nat_pos s
  have hw : headroom s L ≤ headroom s A :=
    exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hle) (by positivity))
  exact ⟨h.big.trans hle,h.logA.trans hle,h.logN.trans hle,
    le_trans (by gcongr) h.small,le_trans (by gcongr) h.thin⟩

def drive (Gm : Geometry σ s) (L : ℝ) := 2*L + 1 + log Gm.A
def feeCoeff (Gm : Geometry σ s) := Gm.n * (24 * nodesCoeff s)
def rimCoeff (Gm : Geometry σ s) := (Box.cost σ s Gm.c₀:ℝ)*exp 1
def offCoeff (Gm : Geometry σ s) := offsetCost σ s Gm.c₀ Gm.A * exp (nodesLog s)
def lossCoeff (Gm : Geometry σ s) (a : ℝ) :=
  Gm.n * (offCoeff Gm + noise σ s a + offCoeff Gm) + rimCoeff Gm
def cardCoeff (σ : Type) [Fintype σ] (s : ℕ) := (5:ℝ)*W₀ σ s + 1

theorem feeCoeff_nonneg (Gm : Geometry σ s) : 0 ≤ feeCoeff Gm := by
  have := nodes_pos s
  unfold feeCoeff; positivity

theorem rimCoeff_nonneg (Gm : Geometry σ s) : 0 ≤ rimCoeff Gm := by
  unfold rimCoeff; positivity

theorem offCoeff_nonneg (Gm : Geometry σ s) : 0 ≤ offCoeff Gm := by
  unfold offCoeff offsetCost; positivity

theorem lossCoeff_nonneg (Gm : Geometry σ s) {a : ℝ} (ha : 0 < a) :
    0 ≤ lossCoeff Gm a := by
  have := offCoeff_nonneg Gm
  have := noise_pos σ s ha
  have := rimCoeff_nonneg Gm
  unfold lossCoeff; positivity

theorem cardCoeff_nonneg (σ : Type) [Fintype σ] (s : ℕ) : 0 ≤ cardCoeff σ s := by
  unfold cardCoeff; positivity

structure Funded (Gm : Geometry σ s) (P : Profile σ s) (L ω : ℝ)  : Prop extends Thin P ω where
  room : Ample Gm P.a L
  floor : headroom s L ≤ ω

namespace Funded
variable (f : Funded Gm P L ω)
include f

theorem nonneg : 0 ≤ L := f.room.nonneg
theorem drive_pos : 0 ≤ drive Gm L := by
  unfold drive
  linarith only [f.nonneg,log_natCast_nonneg Gm.A]

theorem drive_le : drive Gm L + 1 ≤ 4*L := by
  unfold drive; linarith only [f.room.logA, f.room.one]

theorem node_margin : nodesLog s ≤ 15*L/16 := by linarith only [f.room.logN, f.nonneg]
theorem node_drive : (f.toThin.mesh.m:ℝ) ≤ exp (drive Gm L) := by
  apply (f.toThin.nodes f.nonneg f.floor).trans
  apply exp_monotone
  unfold drive
  linarith only [f.room.logN, f.nonneg,log_natCast_nonneg Gm.A]

theorem step_drive : ((Gm.A*radius (growth s L):ℕ):ℝ) ≤ exp (drive Gm L) := by
  have ha : (0:ℝ) < Gm.A := by exact_mod_cast Gm.factor_pos
  have hn := f.nonneg.trans (le_growth s f.nonneg)
  have hg : growth s L ≤ 2*L := by
    have eq : growth s L = ratio s * L := by unfold growth gap ratio; ring
    rw [eq]; exact mul_le_mul_of_nonneg_right (ratio_le s) f.nonneg
  rw [Nat.cast_mul,drive,exp_add,exp_log ha,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((radius_le hn).trans (exp_monotone (by linarith only [hg]))) ha.le

theorem fee :
    (Gm.n:ℝ)*f.toThin.mesh.fee (drive Gm L) ≤ feeCoeff Gm * P.q * (L / ω) := by
  have hp := f.pos
  have hc := nodes_pos s
  apply (mul_le_mul_of_nonneg_left (f.toThin.fee f.drive_pos) (Nat.cast_nonneg _)).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left f.drive_le (by positivity : 0 ≤ 6*(nodesCoeff s/ω*P.q)))
    (Nat.cast_nonneg Gm.n))
  unfold feeCoeff
  apply le_of_eq; ring

theorem off :
    Gm.off L (nodesLog s) ≤ offCoeff Gm * ω := by
  have hs := nat_pos s
  have h₁ : -13*L/16 ≤ -L/(32*s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [f.nonneg,mul_le_mul_of_nonneg_left (nat_one s) f.nonneg]
  exact mul_le_mul_of_nonneg_left ((exp_monotone h₁).trans f.floor) (offCoeff_nonneg Gm)

theorem tail : Gm.lossTail L ≤ rimCoeff Gm * ω := by
  have hs := nat_pos s
  have h₁ : L-growth s L ≤ -L/(32*s) := by
    unfold growth gap; field_simp; linarith only [f.nonneg]
  exact mul_le_mul_of_nonneg_left ((exp_monotone h₁).trans f.floor) (rimCoeff_nonneg Gm)

theorem err : Gm.stepErr L (nodesLog s) f.toThin.mesh.err ≤ lossCoeff Gm P.a * ω := by
  rw [Geometry.stepErr, f.toThin.err]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left f.off _) f.off) (Nat.cast_nonneg Gm.n)) f.tail).trans
  unfold lossCoeff; apply le_of_eq; ring

theorem log_length :
    log (Fintype.card (Geometry.LengthSpace f.toThin.mesh L)) ≤ cardCoeff σ s * L + log P.q := by
  have ha := log_card_level (σ:=σ) (s:=s) f.nonneg
  have hb := log_card_level (σ:=σ) (s:=s) (f.nonneg.trans (le_growth s f.nonneg))
  have hc := f.toThin.log_slots (f.toThin.nodes f.nonneg f.floor)
  have hd : growth s L ≤ 2*L := by
    rw [show growth s L = ratio s * L from by unfold growth gap ratio; ring]
    exact mul_le_mul_of_nonneg_right (ratio_le s) f.nonneg
  change log (Fintype.card (Level σ s (growth s L) × Level σ s L × f.toThin.mesh.Slots)) ≤ _
  rw [log_card_prod, log_card_prod]
  have h₁ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (W₀ σ s))
  have h₂ := mul_le_mul_of_nonneg_left f.room.one (Nat.cast_nonneg (W₀ σ s))
  unfold cardCoeff W₀ at *
  linarith only [ha,hb,hc,h₁,h₂,f.node_margin]

end Funded

structure Account (Gm : Geometry σ s) (P : Profile σ s) (A L δ : ℝ) (n : ℕ) : Prop where
  room : Ample Gm P.a A
  first : A ≤ L
  pos : 0 ≤ δ
  small : δ ≤ headroom s A
  many : ∀ i < n, 2*(W₀ σ s:ℝ) ≤ weight s A δ n i * P.q

namespace Account
variable {n : ℕ} (h : Account Gm P A L δ n)
include h

theorem one : 1 ≤ L := h.room.one.trans h.first
theorem nonneg : 0 ≤ L := zero_le_one.trans h.one

theorem funded {i : ℕ} (hi : i < n) :
    Funded Gm P (level s L i) (weight s A δ n i) := by
  have hl := h.first.trans (le_level (s:=s) h.nonneg i)
  have hw := weight_cap h.small n i
  exact ⟨⟨weight_pos h.pos n i,hw.trans h.room.small,
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans h.room.thin,h.many i hi⟩,
    h.room.up hl,weight_local h.room.big h.first h.pos n i⟩

omit h in
theorem make {C : ℝ} (ha : Ample Gm P.a A) (hl : A ≤ L)
    (hd : 0 ≤ δ) (hd' : δ ≤ headroom s A) (hc : 0 < C)
    (hend : level s L n ≤ C*P.q) (hq : C*(2*(W₀ σ s:ℝ))^2 ≤ headroom s A^2*P.q) :
    Account Gm P A L δ n :=
  ⟨ha,hl,hd,hd',fun i hi => enough hd (ha.one.trans hl) hi.le
    (by exact_mod_cast q_ge P) hend hc hq⟩

end Account
end Singmaster.Growing.Transport.Schedule
