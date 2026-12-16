import Growing07.CutPort
import Growing07.CutIssue
import Growing07.Price.SheetData
import Growing07.Price.Hermite

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Growing.Probes Singmaster.Growing.Roots.Timing Singmaster.Growing.Graph Singmaster.Growing.Transport
open Real (log exp)
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "I₀" => Fin n
local notation "X₀" => volume n B
local notation "T₀" => top D.L
local notation "Q₀" => channels γ n T₀
local notation "TR" => truePoint (𝓞 K) D.a D.l D.U D.θ D.d
variable {q t p : ℕ} {η ρ w Aq : ℝ}
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "O₀" => Dir D.U k r₀
local notation "d₀" => log (Fintype.card O₀)
local notation "h₀" => D₀ q t
local notation "c₁" => wProbeCost s q t
local notation "S₀" => Roots.commonBox D.l k h₀ c₁ T₀
local notation "Y₀" => orders k J₀
local notation "R₀" => Roots.Probe D.l η k h₀ c₁ T₀
local notation "V₀" => VIndex (Fin 4) s p Q₀
local notation "B₀" => BIndex (Fin 4) s p Q₀ a
local notation "run" => Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D
local notation "dims" => log (dimCap (Fin 4) s a)
local notation "poly" => s*W₀ (Fin 4) s*n
local notation "F₀" => ZMod p
local notation "ζ" => truePoint (ZMod p) D.a D.l D.U D.θ D.d

omit [NeZero s] in
theorem scaled_labels (u : run) :
    (Fintype.card (Labels D.U):ℝ) * (Y₀).card ≤ exp (n+d₀) := by
  have hd : (0:ℝ) < Fintype.card O₀ := by
    exact_mod_cast (Run.dim_lower (D:=D) (ρ:=ρ))
  rw [Real.exp_add,Real.exp_log hd,card_dir,card_labels]
  rw [Nat.cast_mul (D.U 0*D.U 1),mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_orders k J₀)).trans u.ord)
    (by positivity)

omit [NeZero s] in
theorem scaled_true (u : run) :
    (Fintype.card (Labels D.U):ℝ) * (Y₀).card ≤ exp (n+d₀+920*X₀) := by
  refine (scaled_labels u).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ?_))
  exact mul_nonneg (by norm_num) (zero_le_one.trans u.bulk.hX)

omit [NeZero s] in
theorem scaled_aux (K : Type) [Field K] [NumberField K] (u : run) :
    (Fintype.card (D.Label K):ℝ) * (Y₀).card ≤ exp (n+d₀+920*X₀) := by
  have hc : (count X₀:ℝ) ≤ 2*exp (900*X₀) := by
    have hx : 1 ≤ exp (900*X₀) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (zero_le_one.trans u.bulk.hX))
    unfold count
    linarith only [hx,Nat.ceil_lt_add_one (Real.exp_pos (900*X₀)).le]
  have hle : (count X₀:ℝ) * 9 ≤ exp (920*X₀) := by
    rw [show 920*X₀ = 900*X₀ + 20*X₀ by ring,Real.exp_add]
    have ht : 18 ≤ exp (20*X₀) := by linarith [u.bulk.hX,Real.add_one_le_exp (20*X₀)]
    linarith only [hc,mul_le_mul_of_nonneg_left ht (Real.exp_pos (900*X₀)).le]
  have ha := scaled_labels u
  rw [card_labels] at ha
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.card_le K)) (Nat.cast_nonneg _)).trans ?_
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_mul (9:ℕ),Nat.cast_ofNat,
    ←mul_assoc,mul_assoc,Real.exp_add,mul_comm (exp _)]
  exact mul_le_mul hle ha (by positivity) (Real.exp_pos _).le

omit [NeZero s] in
theorem scaled_box (u : run) : ((S₀).card:ℝ) ≤ exp (n+d₀) := by
  rw [Real.exp_add, Real.exp_log (show (0:ℝ) < Fintype.card O₀ by
    exact_mod_cast (Run.dim_lower (D:=D) (ρ:=ρ)))]
  exact u.dim

variable [Fact p.Prime]
theorem packet_bound (u : run) (hp : degreeCap s Q₀ < p) :
    Nat.card (I₀ → B₀) ≤ p^poly := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  exact (card_B_le_V u.bulk.fixed.cal.aperture_le).trans (card_V_pow hp)

theorem packet_size (u : run) :
    size (I₀ → V₀) ≤ size (I₀ → B₀) + n * dims := by
  have ha := u.bulk.fixed.cal.aperture_pos
  have hb : (0:ℝ) < Fintype.card B₀ := by exact_mod_cast card_B_pos ha.le
  have hv : (0:ℝ) < Fintype.card V₀ :=
    hb.trans_le (Nat.cast_le.mpr (Graph.card_B_le_V u.bulk.fixed.cal.aperture_le))
  have hc : 0 < dimCap (Fin 4) s a := by unfold dimCap; have := cap_pos s; positivity
  have he := Real.log_le_log hv (card_V_le_B ha u.clock.many)
  rw [Real.log_mul hc.ne' hb.ne'] at he
  simp only [size,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem rect_dual (hU : ∀ i, D.U i ≤ p) :
    ∃ L, Lower.Dual ζ (@multi k r₀) (Roots.rectPoly (U:=D.U) (r:=r₀)) L := by
  apply Lower.dual
  apply Price.col_linearIndependent_of_rect (Roots.rect D.U k r₀) _ ζ
    (fun i j => (D.a i:F₀)+j.val)
  · intro i x y he
    apply Fin.ext
    have hmod := (CharP.cast_eq_iff_mod_eq F₀ p).mp (add_left_cancel he)
    rwa [Nat.mod_eq_of_lt (x.isLt.trans_le (hU i)),
      Nat.mod_eq_of_lt (y.isLt.trans_le (hU i))] at hmod
  · intros; rfl
  · exact fun _ ha hb hc hd => Roots.mem_rect.mpr ⟨ha,hb,hc,hd⟩

theorem true_orders (m : Idx k r₀) (i : Vars k →₀ ℕ) (h : i ≤ multi m) :
    i ∈ Y₀ :=
  mem_orders.mpr ((Finsupp.degree_mono h).trans ((multi_degree_le m).trans (sideOrder_le _ _)))

theorem all_orders (m : ↥Y₀) (i : Vars k →₀ ℕ) (h : i ≤ m.val) :
    i ∈ Y₀ := mem_orders.mpr ((Finsupp.degree_mono h).trans (mem_orders.mp m.property))

end Singmaster.Growing.Cuts
