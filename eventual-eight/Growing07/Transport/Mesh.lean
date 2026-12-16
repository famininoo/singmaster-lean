import Growing07.Transport.Progression

/-!
# Integer mesh selection and quantitative controls on the degree fit
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Schedule
open Singmaster.Growing.Graph Real Filter Finset

variable {σ : Type} [Fintype σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {ω T : ℝ}

def nodesCoeff (s : ℕ) := 2 * cap s + 2
def nodesLog (s : ℕ) := log (nodesCoeff s)
def noise (σ : Type) [Fintype σ] (s : ℕ) (a : ℝ) := 8*W₀ σ s/a + 1

theorem nodes_ge (s : ℕ) [NeZero s] : 1 ≤ nodesCoeff s := by
  unfold nodesCoeff; linarith only [cap_pos s]

theorem nodes_pos (s : ℕ) [NeZero s] : 0 < nodesCoeff s := zero_lt_one.trans_le (nodes_ge s)
theorem nodesLog_nonneg (s : ℕ) [NeZero s] : 0 ≤ nodesLog s := log_nonneg (nodes_ge s)

theorem noise_pos (σ : Type) [Fintype σ] (s : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < noise σ s a := by unfold noise; positivity

theorem w_ge (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] : (1:ℝ) ≤ W₀ σ s := by
  exact_mod_cast (slot_card_pos (σ:=σ) (s:=s) : 1 ≤ Fintype.card (Slot σ s))

theorem q_ge (P : Profile σ s) : 0 < P.q := lt_of_lt_of_le slot_card_pos P.enough

structure Thin (P : Profile σ s) (ω : ℝ) : Prop where
  pos : 0 < ω
  small : ω ≤ 1
  thin : 4*W₀ σ s*ω ≤ P.a
  many : 2*W₀ σ s ≤ ω*P.q

def size (s : ℕ) (ω : ℝ) := ⌈(2*cap s+1)/ω^2⌉₊
def orders (q : ℕ) (ω : ℝ) := ⌊ω*q⌋₊

namespace Thin
variable (h : Thin P ω)

include h in
theorem two : 2 ≤ ω*P.q := by linarith only [h.many, w_ge σ s]

include h in
theorem orders_lower : ω*P.q/2 ≤ (orders P.q ω:ℝ) := by
  unfold orders
  linarith only [Nat.sub_one_lt_floor (ω*P.q), h.two]

include h in
theorem orders_pos : 0 < orders P.q ω := by
  have : (0:ℝ) < orders P.q ω := by linarith only [h.orders_lower,h.two]
  exact_mod_cast this

omit [NeZero s] in
include h in
theorem orders_upper : (orders P.q ω:ℝ) ≤ ω*P.q :=
  Nat.floor_le (mul_nonneg h.pos.le (Nat.cast_nonneg _))

include h in
theorem size_pos : 0 < size s ω := by
  have := h.pos
  have := cap_pos s
  exact Nat.ceil_pos.mpr (by positivity)

include h in
theorem size_upper : (size s ω:ℝ) ≤ nodesCoeff s/ω^2 := by
  have hp := h.pos
  have hc := cap_pos s
  apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (2*cap s+1)/ω^2)).le.trans
  have hh : ω^2 ≤ 1 := pow_le_one₀ hp.le h.small
  unfold nodesCoeff
  field_simp
  linarith

include h in
theorem enough : cap s * P.q ≤ ω*(size s ω * (orders P.q ω:ℝ)) := by
  have hp := h.pos
  have hc := cap_pos s
  calc
    _ ≤ ω*((2*cap s+1)/ω^2*(ω*P.q/2)) := by
      field_simp
      linarith
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.le_ceil _) h.orders_lower (by positivity) (Nat.cast_nonneg _)) hp.le

def mesh : Mesh P :=
  ⟨size s ω,orders P.q ω,ω,
    ⟨one_pos,P.pos,P.small,q_ge P,h.pos.le,h.thin,
      by linarith only [h.many, w_ge σ s],h.orders_upper,
      by rw [Nat.cast_one,one_mul,degreeCap_cast]; exact h.enough⟩,h.size_pos,h.orders_pos⟩

include h in
theorem volume : (h.mesh.m:ℝ)*h.mesh.ν ≤ nodesCoeff s / ω * P.q := by
  apply (mul_le_mul h.size_upper h.orders_upper (Nat.cast_nonneg _) (by
    have := nodes_pos s; have := h.pos; positivity)).trans
  have := h.pos
  apply le_of_eq
  field_simp

include h in
theorem fee (hT : 0 ≤ T) : h.mesh.fee T ≤ 6*(nodesCoeff s / ω * P.q)*(T+1) := by
  unfold Mesh.fee axisCost
  rw [mul_assoc 6]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.volume (by norm_num)) (by positivity)

include h in
theorem err : h.mesh.err = noise σ s P.a * ω := by
  change 8*W₀ σ s*ω/P.a+ω = (8*W₀ σ s/P.a+1)*ω
  ring

include h in
theorem nodes {L : ℝ} (hL : 0 ≤ L) (hh : headroom s L ≤ ω) :
    (h.mesh.m:ℝ) ≤ exp (nodesLog s + L/16) := by
  rw [exp_add,nodesLog,exp_log (nodes_pos s)]
  have hp := h.pos
  have hl : exp (-L/32) ≤ ω := by
    apply le_trans _ hh
    apply exp_monotone
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hL (by norm_num) (by linarith only [nat_one s])
  apply h.size_upper.trans
  apply le_trans (div_le_div_of_nonneg_left (nodes_pos s).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hl 2))
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-L/32) = -(L/16) by push_cast; ring,exp_neg,div_inv_eq_mul]

include h in
theorem nodes_cap {X : ℝ} (hx : exp (-X) ≤ ω) :
    (h.mesh.m:ℝ) ≤ exp (nodesLog s + 2*X) := by
  rw [exp_add,nodesLog,exp_log (nodes_pos s)]
  apply h.size_upper.trans
  apply le_trans (div_le_div_of_nonneg_left (nodes_pos s).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hx 2))
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)* -X= -(2*X) by push_cast; ring,exp_neg,div_inv_eq_mul]

include h in
theorem log_slots {T : ℝ} (hm : (h.mesh.m:ℝ) ≤ exp T) :
    log (Fintype.card h.mesh.Slots) ≤ T + log P.q := by
  have h₁ : (0:ℝ) < h.mesh.m := by exact_mod_cast h.mesh.nodes
  have h₂ : (0:ℝ) < h.mesh.ν := by exact_mod_cast h.mesh.orders
  have hv : (h.mesh.ν:ℝ) ≤ P.q :=
    h.orders_upper.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h.small)
  change log (Fintype.card (Fin h.mesh.m × Fin h.mesh.ν)) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,log_prod_nat h.mesh.nodes h.mesh.orders]
  exact add_le_add ((log_le_iff_le_exp h₁).mpr hm) (log_le_log h₂ hv)

include h in
theorem precision {X : ℝ} (hx : 1 ≤ X) (hw : exp (-X) ≤ ω)
    {b : ℕ} (hb : (b:ℝ) ≤ exp (-9*X)*P.q) : (b:ℝ) ≤ exp (-X)*h.mesh.ν := by
  have hq : (0:ℝ) ≤ P.q := Nat.cast_nonneg _
  have hd : 2*exp (-9*X) ≤ exp (-X)*exp (-X) := by
    rw [← exp_add]
    apply (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ exp (7*X) by linarith only [hx,add_one_le_exp (7*X)]) (exp_pos _).le).trans
    rw [← exp_add,show 7*X+ -9*X = -X + -X by ring]
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h.orders_lower (exp_pos _).le)
  have hs := mul_le_mul_of_nonneg_right (hd.trans
    (mul_le_mul_of_nonneg_left hw (exp_pos _).le)) hq
  linarith only [hs]

include h in
theorem precision_nat {X : ℝ} (hx : 1 ≤ X) (hw : exp (-X) ≤ ω)
    {b : ℕ} (hb : (b:ℝ) ≤ exp (-9*X)*P.q) : b ≤ h.mesh.ν := by
  exact_mod_cast (h.precision hx hw hb).trans (mul_le_of_le_one_left
    (Nat.cast_nonneg h.mesh.ν) (exp_le_one_iff.mpr (by linarith)))

end Thin
end Singmaster.Growing.Transport.Schedule
