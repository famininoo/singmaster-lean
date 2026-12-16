import Growing07.GraphDrive
import Growing07.Roots.Costs

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ABC.Witt
open Singmaster.Growing.Graph Singmaster.Growing.Transport
open Singmaster.Growing.Roots (Plan)
open Singmaster.Growing.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}
open Real (exp)
variable {Z : ℝ}

def width : Fin 4 → ℕ := pick D.U (fun _ => 1)
def time (Z : ℝ) (r : Fin 4) : ℝ := 17*Z / width D r

theorem width_pos (r : Fin 4) : 0 < width D r := by
  refine at_all (P:=fun r => 0 < width D r) ?_ ?_ r
  · intro i; simpa only [width,pick_first] using D.hU i
  · intro i; simp [width]

theorem time_nonneg (hz : 0 ≤ Z) (r : Fin 4) : 0 ≤ time D Z r :=
  div_nonneg (by positivity) (Nat.cast_nonneg _)

theorem enough_x {E : Type*} [SeminormedAddCommGroup E] {x : E} (i : Fin 2) (h : (1+‖x‖)^(3*D.U i) ≤ exp Z) :
    ‖x‖ ≤ exp (time D Z (axis i 0)) := by
  have hu : (0:ℝ) < D.U i := by exact_mod_cast D.hU i
  have hZ := Real.one_le_exp_iff.mp
    ((one_le_pow₀ (by simp : 1 ≤ 1+‖x‖) (n:=3*D.U i)).trans h)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
    (show 3*D.U i ≠ 0 by have := D.hU i; omega)).mp
  refine (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (h.trans ?_)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,time,width,pick_first]
  push_cast
  field_simp
  linarith

theorem enough_d {B : ℝ} (i : Fin 2) (hB : 0 ≤ B) (h : B ≤ exp Z) :
    B^17 ≤ exp (time D Z (axis i 1)) := by
  refine (pow_le_pow_left₀ hB h _).trans_eq ?_
  rw [←Real.exp_nat_mul,time,width,pick_second]
  norm_num

structure Ceiling (m : Fin 4 → ℕ) (ν : ℕ) (Z : ℝ) : Prop where
  pos : 0 < ν
  nonneg : 0 ≤ Z
  nodes : ∀ i, (m i:ℝ) ≤ exp (time D Z i)

variable {s : ℕ} {e : ℤ} (hc : Ceiling D m ν Z) (he : |e| = 1)

omit [NumberField K] in
theorem signed (f : 𝓞 K →+* ℂ) (he : |e| = 1) : ‖f (e:𝓞 K)‖ = 1 := by
  rw [map_intCast,Complex.norm_intCast,← Int.cast_abs,he,Int.cast_one]

include hc he in
theorem base_small (u : Labels D.U) (hB : ∀ i, D.trueCap i s ≤ exp Z) :
    ∀ r, (baseOp D K u e r).Small (m r) ν (time D Z r) 0 := by
  apply at_all
  · intro i
    rw [baseOp,pick_first]
    refine ⟨one_ne_zero,Nat.one_pos,rfl,hc.pos,time_nonneg D hc.nonneg _,hc.nodes _,?_,?_,?_⟩
    · intro f
      simp only [Axis.Op.plain,map_mul,norm_mul,signed f he,one_mul]
      rw [map_intCast,Complex.norm_intCast,trueX]
      have h := (D.true_size i s).nodes.trans (hB i)
      have hu := Roots.true_node_bound (a:=D.a i) (u i).isLt
      rw [← Real.norm_eq_abs] at hu ⊢
      exact enough_x D i ((pow_le_pow_left₀ (by positivity) hu _).trans h)
    · intro f
      simpa [Axis.Op.plain] using Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg (axis i 0))
    · intros; simp [Axis.Op.plain]
  · intro i
    rw [baseOp,pick_second]
    refine ⟨Int.cast_ne_zero.mpr (D.trueDen_ne u i),Nat.one_pos,rfl,hc.pos,
      time_nonneg D hc.nonneg _,hc.nodes _,?_,?_,?_⟩
    · intro f
      rw [show (Axis.Op.plain (e:𝓞 K) (D.trueDen u i)).num = (e:𝓞 K) from rfl,signed f he]
      exact Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg _)
    · intro f
      simp only [Axis.Op.plain,map_intCast,Complex.norm_intCast]
      exact (D.trueDen_bound i (D.true_size i s) u).trans
        (enough_d D i (zero_le_one.trans (D.true_size i s).scale.one) (hB i))
    · intros; simp [Axis.Op.plain]

include hc he in
theorem aux_small (w : D.Label K) (hB : ∀ i, D.auxCap w.1 i s ≤ exp Z)
    (hb : 0 < b) (hb' : b ≤ ν) :
    ∀ r, (auxOp D w b e r).Small (m r) ν (time D Z r) (2*Z+b*Real.log (D.ℓ w.1)) := by
  have hw (i : Fin 2) (a : Bool) (f : 𝓞 K →+* ℂ) (l : ℕ) :
      ‖f (D.weight w i b e a l)‖ ≤ exp (2*Z+b*Real.log (D.ℓ w.1)) := by
    have hp : (0:ℝ) < D.ℓ w.1 := by exact_mod_cast (D.hp w.1).pos
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
    refine (D.coeff_bound i w f (D.aux_size w.1 i s) b e a l).trans ?_
    have h := pow_le_pow_left₀ (zero_le_one.trans (D.aux_size w.1 i s).scale.one) (hB i) 2
    rw [←Real.exp_nat_mul] at h
    push_cast at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  apply at_all
  · intro i
    rw [auxOp,pick_first]
    refine ⟨one_ne_zero,hb,D.weight_zero w i b e false,hb',time_nonneg D hc.nonneg _,hc.nodes _,
      ?_,?_,fun f l _ => hw i false f l⟩
    · intro f
      simp only [map_mul,norm_mul,signed f he,one_mul]
      exact enough_x D i ((D.xi_power i w f (D.aux_size w.1 i s)).trans (hB i))
    · intro f
      rw [map_one,norm_one]
      exact Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg _)
  · intro i
    rw [auxOp,pick_second]
    refine ⟨D.den_ne w i,hb,D.weight_zero w i b e true,hb',time_nonneg D hc.nonneg _,hc.nodes _,
      ?_,?_,fun f l _ => hw i true f l⟩
    · intro f
      simp only [signed f he]
      exact Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg _)
    · intro f
      exact (D.den_bound i w f (D.aux_size w.1 i s)).trans
        (enough_d D i (zero_le_one.trans (D.aux_size w.1 i s).scale.one) (hB i))

def expense (m : Fin 4 → ℕ) (ν : ℕ) (Z W : ℝ) : ℝ :=
  2*∑ i, (W + 6*m i*ν*(time D Z i+1))

include hc in
theorem base_design (u : Labels D.U) (hB : ∀ i, D.trueCap i s ≤ exp Z) :
    Design (base D K m ν M u) (expense D m ν Z 0) :=
  Relay.design (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
    (T:=time D Z) (W:=fun _ => 0)
    (base_small D hc (by simp : |(1:ℤ)|=1) u hB)
    (base_small D hc (by simp : |(-1:ℤ)|=1) u hB)

include hc in
theorem aux_design (w : D.Label K) (hB : ∀ i, D.auxCap w.1 i s ≤ exp Z)
    (hb : 0 < b) (hb' : b ≤ ν) :
    Design (aux D m ν M b w) (expense D m ν Z (2*Z+b*Real.log (D.ℓ w.1))) :=
  Relay.design (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
    (T:=time D Z) (W:=fun _ => 2*Z+b*Real.log (D.ℓ w.1))
    (aux_small D hc (by simp : |(1:ℤ)|=1) w hB hb hb')
    (aux_small D hc (by simp : |(-1:ℤ)|=1) w hB hb hb')

theorem expense_le {C W : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ Z)
    (h : ∀ i, ((m i:ℝ)*ν) ≤ C * width D i) (hv : ∀ i, (width D i:ℝ) ≤ Z) :
    expense D m ν Z W ≤ 8*(W+108*C*Z) := by
  unfold expense
  have ht (i : Fin 4) : 6*m i*ν*(time D Z i+1) ≤ 108*C*Z := by
    have hp : (0:ℝ) < width D i := by exact_mod_cast width_pos D i
    calc
      _ = 6*((m i:ℝ)*ν)*(time D Z i+1) := by ring
      _ ≤ 6*(C * width D i)*(time D Z i+1) := by
        have := time_nonneg D hz i
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i) (by norm_num))
          (by positivity)
      _ = 6*C*(17*Z+width D i) := by unfold time; field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (hv i) hC]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ (W+108*C*Z) (fun i _ => add_le_add le_rfl (ht i)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  push_cast;ring

theorem ceiling_of_max (hν : 0 < ν) (hZ : 0 ≤ Z) {L : ℝ}
    (h : ∀ i, (m i:ℝ) ≤ exp L) (hf : ∀ i, L*width D i ≤ 17*Z) :
    Ceiling D m ν Z := by
  refine ⟨hν,hZ,fun i => (h i).trans (Real.exp_le_exp.mpr ?_)⟩
  exact (le_div_iff₀ (by exact_mod_cast width_pos D i : (0:ℝ) < width D i)).mpr (hf i)

end Singmaster.Growing.Journey
