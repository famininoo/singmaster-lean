import Singmaster.Roots.Select
import Singmaster.Roots.Fixed
import Singmaster.Roots.PackedPlan

/-! End-to-end arithmetic preparation using the same growing column on
both transverse axes. The nontrivial fixed column is represented by
separate radix digits and is not built into either axis length. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open Real Filter

variable {s q t k R c₀ d E : ℕ} {η α β ε : ℝ}

namespace Setup
variable (g : Setup s q t k R c₀ η α β)

def increments (η : ℝ) (l : Fin 2 → ℕ) (i : Fin 2) : ℕ := ⌊η*l i⌋₊

include g in
theorem to_shape (F : FixedSequence d) (n : ℕ)
    (hx : 1200 ≤ F.K n) (hf : t+wElimCost s q ≤ F.K n) :
    Probes.Shape s q t (F.N n) (fun _ => F.b n) (fun _ => F.K n)
      (increments η (fun _ => F.K n)) η := by
  refine ⟨g.scale,g.ht,g.large,g.hη.le,g.hη'.trans (by norm_num),g.hηt,hx,hf,?_,
    le_rfl,le_rfl,fun _ => ⟨F.grow_big n,F.grow_choose n⟩⟩
  intro i
  apply Nat.floor_le
  exact mul_nonneg g.hη.le (Nat.cast_nonneg _)

include g in
theorem rawPlan {N aFix : ℕ} {a l : Fin 2 → ℕ}
    (hs : Probes.Shape s q t N a l (increments η l) η)
    (hl : 2 ≤ η*l 0) (hs₀ : s ≤ l 1) (hk₀ : k ≤ l 1)
    (L : Packed.Layout d k E (t-200*q)) (hd : 0 < d) (hbigA : 2*d ≤ aFix)
    (hchooseA : aFix.choose d = N)
    (hRadix : max (d.factorial+1) ((2*d)^d) ≤ Expansion.radix N k)
    (hk : 12 ≤ k) (hdk : d ≤ k) (hEk : E ≤ k) (hhk : t-200*q ≤ k)
    (hg : 0 < (t-200*q)*k) :
    ∃ D : Plan (Fin 0) k, D.a = a ∧ D.l = l ∧ D.N = N ∧
    D.Large s q t η ∧ D.r = 2*s-1 ∧ (∀ i, D.U i = ⌊η*D.l i⌋₊) ∧
    D.θ = Expansion.radix D.N k ∧ (∀ j, D.d j < D.θ) ∧
    L.extra.Ready D.θ D.N D.d ∧
    (∀ M B G, 1 < M → 0 < G → M.Coprime G →
      L.extra.Ready B G (D.tail M B G)) := by
  let U := increments η l
  let B := Expansion.radix N k
  let b := L.truth B N aFix
  have hN : 0 < N := hs.value_pos
  have hNB : N < B^k := Expansion.radix_pow hN g.hk
  have hBY : d.factorial < B := by
    have h := (le_max_left (d.factorial+1) ((2*d)^d)).trans hRadix
    change d.factorial+1 ≤ B at h
    omega
  have hB1 : 1 < B := by have := Nat.factorial_pos d; omega
  have haB : aFix < B^(k/d+2) :=
    Packed.row_fits hd hbigA hchooseA (by omega) ((le_max_right _ _).trans hRadix) hNB
  have hrdy : L.extra.Ready B N b :=
    L.truth_ready hB1 hN hNB haB (by omega) hchooseA
  have hlo (i : Fin 2) : 2 ≤ η*l i :=
    hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs.first i)) g.hη.le)
  have hu (i : Fin 2) : η*l i/2 ≤ U i := by
    have hf : η*l i < (U i:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [hlo i]
  have hp (i : Fin 2) : 0 < U i :=
    Nat.cast_pos.mp (show 0 < (U i:ℝ) by linarith [hu i,hlo i])
  have hm (i : Fin 2) : 3*U i ≤ l i+U i := by
    have h : (U i:ℝ) ≤ η*l i := hs.increments i
    have hle := mul_le_mul_of_nonneg_right g.hη' (Nat.cast_nonneg (α:=ℝ) (l i))
    exact_mod_cast (show 3*(U i:ℝ) ≤ l i+U i by linarith [Nat.cast_nonneg (α:=ℝ) (l i)])
  have ha (i : Fin 2) : l i+U i ≤ a i := by
    have h : U i ≤ l i := hs.extra_le i
    have hh := hs.big i
    omega
  let D : Plan (Fin 0) k :=
    { a := a
      l := l
      U := U
      S := fun i => makeStar (a i) (U i)
      N := N
      r := 2*s-1
      θ := B
      d := b
      tail := L.tailMap b hg
      ℓ := Fin.elim0
      hr := by have := g.hs;omega
      hU := hp
      hm := hm
      ha := ha
      hchoose := hs.choose
      hd := L.truth_head hNB
      tail_front := L.tailMap_front b hg
      tail_congr := by
        intro M B' G hM hG co hB' hN' j
        rw [L.tailMap_apply b hg co]
        exact (L.shadow b M B' G co).modEq hB' hN' hrdy hd hg (Nat.zero_lt_one.trans hM) hG j
      tail_bound := by
        intro M B' G hM hB' hG co hGB j
        rw [L.tailMap_apply b hg co]
        exact (L.shadow b M B' G co).digit_size hk hdk hEk hhk hg hM hB' hG hGB j
      hp := fun j => Fin.elim0 j
      hN := fun j => Fin.elim0 j
      hbad := fun j => Fin.elim0 j }
  refine ⟨D,rfl,rfl,rfl,⟨hs,g.hη,hu,hs₀,hk₀⟩,rfl,fun _ => rfl,rfl,?_,hrdy,?_⟩
  · exact L.truth_lt (by omega) hBY
  · intro M B' G hM hG co
    change L.extra.Ready B' G (L.tailMap b hg M B' G)
    rw [L.tailMap_apply b hg co]
    exact (L.shadow b M B' G co).ready hd hg (Nat.zero_lt_one.trans hM) hG

end Setup

theorem friction_le {ι : Type*} {D : Plan ι k} (h : D.Large s q t η)
    (hL : 0 < D.L)
    (he : D.K * log (D.K:ℝ) / D.L ≤ min (1/64) (ε/40)) :
    32*D.friction ≤ D.L ∧ 20*D.friction ≤ ε*D.L := by
  have hk : 0 < (D.K:ℝ) := by linarith [h.Kbig]
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [h.Kbig] : 2 ≤ (D.K:ℝ))
  have hf : D.friction ≤ 2 * (D.K * log (D.K:ℝ)) := by
    rw [Plan.friction,Real.log_mul (by norm_num) hk.ne']
    linarith [mul_le_mul_of_nonneg_left ht hk.le]
  have h₁ := (div_le_iff₀ hL).mp (he.trans (min_le_left _ _))
  have h₂ := (div_le_iff₀ hL).mp (he.trans (min_le_right _ _))
  constructor <;> linarith


theorem eventually_radix (hk : 0 < k) (F : FixedSequence d) (C : ℕ) :
    ∀ᶠ n in atTop, C ≤ Expansion.radix (F.N n) k := by
  have hx := F.log_tendsto.eventually (eventually_ge_atTop (Real.log (max C 1 : ℕ)*k))
  filter_upwards [hx] with n hn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc : 0 < (max C 1 : ℕ) := (by omega)
  have he := Real.exp_le_exp.mpr ((le_div_iff₀ hk').mpr hn)
  rw [Real.exp_log (by exact_mod_cast hc)] at he
  have hrad : Real.exp (Real.log (F.N n)/k) < Expansion.radix (F.N n) k := by
    rw [Expansion.radix,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  exact (le_max_left _ _).trans (Nat.cast_le.mp (he.trans hrad.le))

theorem eventually_prepare (g : Setup s q t k R c₀ η α β) (hε : 0 < ε)
    (F : FixedSequence d) (hd : 0 < d) (L : Packed.Layout d k E (t-200*q))
    (hk : 12 ≤ k) (hdk : d ≤ k) (hEk : E ≤ k) (hhk : t-200*q ≤ k)
    (hg : 0 < (t-200*q)*k) :
    ∀ᶠ n in atTop, ∃ D : Plan (Fin R) k, D.a = (fun _ => F.b n) ∧
      D.l = (fun _ => F.K n) ∧ D.N = F.N n ∧ Window s q t c₀ η α β ε D ∧
      L.extra.Ready D.θ D.N D.d ∧ ∀ j, L.extra.Ready (D.radix j) (D.G j) (D.digit j) := by
  have hx := F.K_tendsto
  have hN := F.log_tendsto
  have hr := F.ratio_tendsto
  have hη' := (tendsto_natCast_atTop_atTop.comp hx).const_mul_atTop (r:=η) g.hη
  have hδ : (0:ℝ) < min (1/64) (ε/40) := by positivity
  filter_upwards [hx.eventually (eventually_ge_atTop 1200),hx.eventually (eventually_ge_atTop (t+wElimCost s q)),
    hx.eventually (eventually_ge_atTop s),hx.eventually (eventually_ge_atTop k),
    hη'.eventually (eventually_ge_atTop 2),hN.eventually (eventually_ge_atTop 50),
    hN.eventually (eventually_ge_atTop (log c₀)),hN.eventually (many_primes g.hα g.hβ R),
    hr.eventually (gt_mem_nhds hδ),eventually_radix g.hk F (max (d.factorial+1) ((2*d)^d))]
    with n hlong hfar hs hk' hlo hL hc₀ hp hsmall hrad
  have hshape := g.to_shape F n hlong hfar
  obtain ⟨D,ha,hl,hnum,hlarge,hprec,hfloors,hθ,hDigits,htrue,haux⟩ :=
    g.rawPlan hshape hlo hs hk' L hd (F.fixed_big n) (F.fixed_choose n) hrad hk hdk hEk hhk hg
  have hEq : D.L = log (F.N n) := by rw [Plan.L,hnum]
  have hEq' : D.K = F.K n := by rw [Plan.K,hl]
  have hr' : D.K * log (D.K:ℝ) / D.L ≤ min (1/64) (ε/40) := by
    rw [hEq,hEq']
    exact le_of_lt hsmall
  have hbig : 50 ≤ D.L := hEq.symm ▸ hL
  obtain ⟨h₁,h₂⟩ := friction_le hlarge (by linarith) hr'
  obtain ⟨D',ea,el,en,ew,eθ,ed,et⟩ := Plan.select (α:=α) (β:=β) (R:=R) hlarge
    hprec hfloors hθ hDigits g.hc₀ (by rw [hEq]; exact hc₀) hbig h₁ h₂ (by rw [hEq]; exact hp)
  refine ⟨D',ea.trans ha,el.trans hl,en.trans hnum,ew,?_,?_⟩
  · rw [eθ,en,ed]; exact htrue
  · intro j
    rw [show D'.digit j = D'.tail (D'.M j) (D'.radix j) (D'.G j) from rfl,et]
    exact haux _ _ _ (D'.M_gt j) (D'.G_pos j) (D'.coprime j).symm

/-- Both lower thresholds are arbitrary along the same fixed-column
sequence. -/
theorem prepare (g : Setup s q t k R c₀ η α β) (hε : 0 < ε)
    (F : FixedSequence d) (hd : 0 < d) (L : Packed.Layout d k E (t-200*q))
    (hk : 12 ≤ k) (hdk : d ≤ k) (hEk : E ≤ k) (hhk : t-200*q ≤ k)
    (hg : 0 < (t-200*q)*k) (L₀ : ℝ) (l₀ : ℕ) :
    ∃ D : Plan (Fin R) k, L₀ ≤ D.L ∧ l₀ ≤ D.l 0 ∧ Window s q t c₀ η α β ε D ∧
      L.extra.Ready D.θ D.N D.d ∧ ∀ j, L.extra.Ready (D.radix j) (D.G j) (D.digit j) := by
  obtain ⟨n,⟨D,_,hl,hnum,hw,htrue,haux⟩,hL,hl₀⟩ :=
    ((eventually_prepare g hε F hd L hk hdk hEk hhk hg).and
      ((F.log_tendsto.eventually (eventually_ge_atTop L₀)).and
        (F.K_tendsto.eventually (eventually_ge_atTop l₀)))).exists
  exact ⟨D,by rwa [Plan.L,hnum],by rw [hl]; exact hl₀,hw,htrue,haux⟩

end Singmaster.Roots
