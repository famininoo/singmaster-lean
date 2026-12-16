import Growing07.Roots.Select
import Singmaster.Asymptotic

/-! End-to-end arithmetic preparation of the simulation data.  Along
every outer conflict sequence the true table, the digits, the simulation
primes and all height hypotheses can be chosen simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open Real Filter

variable {s q t k R c₀ : ℕ} {η α β ε : ℝ}

namespace Setup
variable (g : Setup s q t k R c₀ η α β)

def increments (η : ℝ) (l : Fin 2 → ℕ) (i : Fin 2) : ℕ := ⌊η*l i⌋₊

include g in
theorem to_shape {n N : ℕ} {x y : ℕ × ℕ}
    (hn : Probes.threshold (wElimCost s q) < n) (hh : Conflict n N x y)
    (hx : 1200 ≤ x.2) (hf : t+wElimCost s q ≤ x.2) :
    Probes.Shape s q t N ![x.1,y.1] ![x.2,y.2] (increments η ![x.2,y.2]) η := by
  refine ⟨g.scale,g.ht,g.large,g.hη.le,g.hη'.trans (by norm_num),g.hηt,hx,hf,?_,?_,n,hn,hh⟩
  · intro i
    apply Nat.floor_le
    exact mul_nonneg g.hη.le (Nat.cast_nonneg _)
  · have hxy := hh.2.2.2.1
    exact Nat.add_le_add hxy.le (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxy.le) g.hη.le))

include g in
theorem rawPlan {N : ℕ} {a l : Fin 2 → ℕ}
    (hs : Probes.Shape s q t N a l (increments η l) η)
    (hl : 2 ≤ η*l 0) (hs₀ : s ≤ l 1) (hk₀ : k ≤ l 1) :
    ∃ D : Plan (Fin 0) k, D.a = a ∧ D.l = l ∧ D.N = N ∧
    D.Large s q t η ∧ D.r = 2*s-1 ∧ (∀ i, D.U i = ⌊η*D.l i⌋₊) ∧
    D.θ = Expansion.radix D.N k ∧ D.d = Expansion.digit D.N k := by
  let U := increments η l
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
      θ := Expansion.radix N k
      d := Expansion.digit N k
      ℓ := Fin.elim0
      hr := by have := g.hs;omega
      hU := hp
      hm := hm
      ha := ha
      hchoose := hs.choose
      hd := Expansion.repr hs.value_pos g.hk
      hp := fun j => Fin.elim0 j
      hN := fun j => Fin.elim0 j
      hbad := fun j => Fin.elim0 j }
  exact ⟨D,rfl,rfl,rfl,⟨hs,g.hη,hu,hs₀,hk₀⟩,rfl,fun _ => rfl,rfl,rfl⟩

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


theorem eventually_prepare (g : Setup s q t k R c₀ η α β) (hε : 0 < ε)
    (N : ℕ → ℕ) (x y : ℕ → ℕ × ℕ) (h : ∀ n, Conflict n (N n) (x n) (y n)) :
    ∀ᶠ n in atTop, ∃ D : Plan (Fin R) k, D.a = ![(x n).1,(y n).1] ∧
      D.l = ![(x n).2,(y n).2] ∧ D.N = N n ∧ Window s q t c₀ η α β ε D := by
  obtain ⟨hx,hN,hr⟩ := conflict_convergence N x y h
  have hη' := (tendsto_natCast_atTop_atTop.comp hx).const_mul_atTop (r:=η) g.hη
  have hδ : (0:ℝ) < min (1/64) (ε/40) := by positivity
  filter_upwards [eventually_gt_atTop (Probes.threshold (wElimCost s q)),
    hx.eventually (eventually_ge_atTop 1200),hx.eventually (eventually_ge_atTop (t+wElimCost s q)),
    hx.eventually (eventually_ge_atTop s),hx.eventually (eventually_ge_atTop k),
    hη'.eventually (eventually_ge_atTop 2),hN.eventually (eventually_ge_atTop 50),
    hN.eventually (eventually_ge_atTop (log c₀)),hN.eventually (many_primes g.hα g.hβ R),
    hr.eventually (gt_mem_nhds hδ)] with n hn hlong hfar hs hk hlo hL hc₀ hp hsmall
  have hxy := (h n).2.2.2.1
  have hshape := g.to_shape hn (h n) hlong hfar
  obtain ⟨D,ha,hl,hnum,hlarge,hprec,hfloors,hθ,hd⟩ :=
    g.rawPlan hshape hlo (hs.trans hxy.le) (hk.trans hxy.le)
  have hEq : D.L = log (N n) := by rw [Plan.L,hnum]
  have hEq' : D.K = (y n).2 := by rw [Plan.K,hl];rfl
  have hr' : D.K * log (D.K:ℝ) / D.L ≤ min (1/64) (ε/40) := by
    rw [hEq,hEq']
    exact le_of_lt hsmall
  have hbig : 50 ≤ D.L := hEq.symm ▸ hL
  obtain ⟨h₁,h₂⟩ := friction_le hlarge (by linarith) hr'
  obtain ⟨E,ea,el,en,ew⟩ := Plan.select (α:=α) (β:=β) (R:=R) hlarge
    hprec hfloors hθ hd g.hc₀ (by rw [hEq]; exact hc₀) hbig h₁ h₂ (by rw [hEq]; exact hp)
  exact ⟨E,ea.trans ha,el.trans hl,en.trans hnum,ew⟩

/-- A convenient existential form.  Both lower thresholds are arbitrary. -/
theorem prepare (g : Setup s q t k R c₀ η α β) (hε : 0 < ε) (ho : ¬ Outer)
    (L₀ : ℝ) (l₀ : ℕ) :
    ∃ D : Plan (Fin R) k, L₀ ≤ D.L ∧ l₀ ≤ D.l 0 ∧ Window s q t c₀ η α β ε D := by
  obtain ⟨N,x,y,h⟩ := Classical.not_not.mp ho
  obtain ⟨hx,hN,_⟩ := conflict_convergence N x y h
  obtain ⟨n,⟨D,_,hl,hnum,hw⟩,hL,hl₀⟩ :=
    ((eventually_prepare g hε N x y h).and
      ((hN.eventually (eventually_ge_atTop L₀)).and (hx.eventually (eventually_ge_atTop l₀)))).exists
  exact ⟨D,by rwa [Plan.L,hnum],by rw [hl]; exact hl₀,hw⟩

end Singmaster.Growing.Roots
