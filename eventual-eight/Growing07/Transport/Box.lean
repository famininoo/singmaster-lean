import Growing07.Transport.Paths
import Growing07.Transport.Fibers

/-!
# Uniform integral boxes in the graph lattice

As in ABC/Transport/BoxSpec and BoxBoundary (OAI d8a83e95f278), take
one-sided boxes; the entropy and interface estimates are unaffected.
Here the graph lattice is not necessarily the full integer grid. The map
(x mod c₀, x - x mod c₀) proves a uniform density bound without an
equidistribution assumption. Coordinate boundaries are counted in the
ambient cube first and only then restricted to the lattice.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport

abbrev Cube (σ : Type) (s M : ℕ) := (r : Root σ s) → Fin (M^step r)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s M K C N c₀ : ℕ} [NeZero s]

def mask (x : Cube σ s M) : G σ s ℤ := ofEntry fun r => ((x r).val : ℤ)

omit [DecidableEq σ] in
@[simp] theorem entry_mask (x : Cube σ s M) (r : Root σ s) :
    entry (mask x) r = ((x r).val:ℤ) := by rw [mask,entry_ofEntry]

structure Box (σ : Type) [Fintype σ] [DecidableEq σ] (s M : ℕ) [NeZero s] where
  coord : Cube σ s M
  good : mask coord ∈ lattice σ s

namespace Box

theorem coord_injective : Function.Injective (coord : Box σ s M → _) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ e
  cases e; rfl

instance : Fintype (Box σ s M) := Fintype.ofInjective coord coord_injective

def val (x : Box σ s M) : G σ s ℤ := mask x.coord

theorem mem (x : Box σ s M) : x.val ∈ lattice σ s := x.good

theorem entry_val (x : Box σ s M) (r : Root σ s) : entry x.val r = ((x.coord r).val : ℤ) :=
  entry_mask ..

theorem bounded (x : Box σ s M) : Bounded M x.val := by
  intro r
  rw [entry_val,Int.natAbs_natCast]
  exact (x.coord r).isLt.le

theorem val_injective : Function.Injective (val : Box σ s M → _) := by
  intro x y h
  apply coord_injective
  funext r
  apply Fin.ext
  have he := congrArg (fun g => entry g r) h
  simpa [entry_val] using he

theorem exists_val {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (h : ∀ r, 0 ≤ entry g r ∧ entry g r < ((M^step r:ℕ):ℤ)) :
    ∃ x : Box σ s M, x.val = g := by
  let X : Cube σ s M := fun r => ⟨(entry g r).toNat,by have := h r; omega⟩
  have he : mask X = g := by
    apply entry_injective
    funext r
    rw [entry_mask]
    exact Int.toNat_of_nonneg (h r).1
  exact ⟨⟨X,by rw [he]; exact hg⟩,he⟩

instance [NeZero M] : Nonempty (Box σ s M) := by
  obtain ⟨x,_⟩ := exists_val (M:=M) ((lattice σ s).one_mem) (by
    intro r
    rw [entry_one]
    exact ⟨le_rfl,by exact_mod_cast pow_pos (NeZero.pos M) (step r)⟩)
  exact ⟨x⟩

theorem cube_card (σ : Type) [Fintype σ] [DecidableEq σ] (s M : ℕ) :
    Fintype.card (Cube σ s M) = M^Fintype.card (Slot σ s) := by
  rw [Fintype.card_pi, Fintype.card_sigma]
  simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum]

theorem card_le : Fintype.card (Box σ s M) ≤ M^Fintype.card (Slot σ s) :=
  (Fintype.card_le_of_injective _ coord_injective).trans_eq (cube_card ..)

theorem density (h : UniformMonomials σ s c₀ C N) :
    Fintype.card (Cube σ s M) ≤ c₀ ^ Fintype.card (Root σ s) * Fintype.card (Box σ s M) := by
  let X (x : Cube σ s M) : Cube σ s M :=
    fun r => ⟨c₀*((x r).val/c₀),(Nat.mul_div_le ..).trans_lt (x r).isLt⟩
  have hx (x : Cube σ s M) : mask (X x) ∈ lattice σ s := by
    apply h.mem
    intro a
    change (c₀:ℤ) ∣ entry (mask (X x)) (.inr a)
    rw [entry_mask]
    exact_mod_cast dvd_mul_right c₀ ((x (.inr a)).val/c₀)
  let f : Cube σ s M → (Root σ s → Fin c₀) × Box σ s M := fun x =>
    ⟨fun r => ⟨(x r).val % c₀,Nat.mod_lt _ h.pos⟩,⟨X x,hx x⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    funext r
    apply Fin.ext
    have he₁ : (x r).val % c₀ = (y r).val % c₀ := congrArg (fun q => (q.1 r).val) he
    have he₂ : c₀*((x r).val/c₀) = c₀*((y r).val/c₀) :=
      congrArg (fun q => (q.2.coord r).val) he
    exact (Nat.div_add_mod (x r).val c₀).symm.trans ((congrArg₂ (·+·) he₂ he₁).trans
      (Nat.div_add_mod (y r).val c₀))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- At least one coordinate in a strip of the indicated integer width. -/
def boundary (K : ℕ) (x : Cube σ s M) : Prop :=
  ∃ r, (x r).val < K*M^(step r-1) ∨ M^step r ≤ (x r).val + K*M^(step r-1)

private theorem cube_boundary_axis (K : ℕ) (r : Root σ s) :
    M * Nat.card {x : Cube σ s M //
      (x r).val < K*M^(step r-1) ∨ M^step r ≤ (x r).val + K*M^(step r-1)} ≤
      (2*K)*Fintype.card (Cube σ s M) := by
  classical
  let p : Fin (M^step r) → Prop := fun j =>
    j.val < K*M^(step r-1) ∨ M^step r ≤ j.val+K*M^(step r-1)
  have he : EvenFibers (fun x : Cube σ s M => x r) :=
    EvenFibers.of_prod (Equiv.piSplitAt r fun i => Fin (M^step i)) fun _ => rfl
  refine even_pull (p:=p) he ?_
  rw [Fintype.card_fin]
  apply (Nat.mul_le_mul_left _ (fin_boundary (M^step r) (K*M^(step r-1)))).trans
  exact le_of_eq (by rw [← mul_assoc 2 K _,mul_left_comm, mul_pow_sub_one (step_pos r).ne'])

private theorem cube_boundary (K : ℕ) :
    M * Nat.card {x : Cube σ s M // boundary K x} ≤
      (Fintype.card (Root σ s)*(2*K))*Fintype.card (Cube σ s M) := by
  have hc := card_exists_le (ι:=Root σ s) (κ:=Cube σ s M)
    (fun r x => (x r).val < K*M^(step r-1) ∨ M^step r ≤ (x r).val + K*M^(step r-1))
  refine (Nat.mul_le_mul_left M hc).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_assoc] using
    Finset.sum_le_sum (s:=Finset.univ) (fun r _ => cube_boundary_axis (σ:=σ) (s:=s) (M:=M) K r)

/-- A dimension- and index-dependent constant, independent of M and K. -/
def area (σ : Type) [Fintype σ] (s c₀ : ℕ) :=
  Fintype.card (Root σ s) * 2 * c₀ ^ Fintype.card (Root σ s)

theorem boundary_count (h : UniformMonomials σ s c₀ C N) (K : ℕ) :
    M * Nat.card {x : Box σ s M // boundary K x.coord} ≤
      area σ s c₀ * K * Fintype.card (Box σ s M) := by
  let f : {x : Box σ s M // boundary K x.coord} → {x : Cube σ s M // boundary K x} :=
    fun x => ⟨x.val.coord,x.property⟩
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (coord_injective (congrArg Subtype.val e))
  apply (Nat.mul_le_mul_left M (Nat.card_le_card_of_injective _ hi)).trans
  apply (cube_boundary K).trans
  apply (Nat.mul_le_mul_left _ (density h)).trans
  exact le_of_eq (by unfold area; ac_rfl)

theorem match_of_motion (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {f : Box σ s M → G σ s ℤ} (hi : Function.Injective f)
    (hf : ∀ x, f x ∈ lattice σ s) (hn : ∀ x, Near M K (f x) x.val) :
    Match f val ((area σ s c₀:ℝ)*K/M) := by
  refine Match.of_partial hi (fun x => boundary K x.coord) ?_ ?_
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hM : (0:ℝ) < M),mul_comm]
    exact_mod_cast boundary_count h K
  · intro x hx
    apply exists_val (hf x)
    intro r
    have hr := hn x r
    rw [entry_val] at hr
    unfold boundary at hx
    push Not at hx
    specialize hx r
    omega

/-- Uniform coefficient in the boundary estimate, including the trivial
case when the right multiplier is too large. -/
def cost (σ : Type) [Fintype σ] (s c₀ : ℕ) := area σ s c₀ * gain σ s + 1

private theorem enlarge {x y : Box σ s M → G σ s ℤ}
    (hf : Match x y ((area σ s c₀:ℝ)*(gain σ s*K:ℕ)/M)) :
    Match x y ((cost σ s c₀:ℝ)*K/M) := by
  obtain ⟨e,he⟩ := hf
  refine ⟨e,he.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (area σ s c₀ * gain σ s))
    (Nat.cast_nonneg _)

theorem match_left (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {g : G σ s ℤ} (hg : g ∈ lattice σ s) (hn : Near M K g 1) :
    Match (fun x : Box σ s M => g*x.val) val ((cost σ s c₀:ℝ)*K/M) := by
  apply enlarge
  apply match_of_motion h hM
  · exact (mul_right_injective g).comp val_injective
  · exact fun x => (lattice σ s).mul_mem hg x.mem
  · intro x; simpa using hn.mul_right x.bounded

theorem match_right (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {g : G σ s ℤ} (hg : g ∈ lattice σ s) (hn : Near M K g 1) :
    Match (fun x : Box σ s M => x.val*g) val ((cost σ s c₀:ℝ)*K/M) := by
  by_cases hK : K ≤ M
  · apply enlarge
    apply match_of_motion h hM
    · exact (mul_left_injective g).comp val_injective
    · exact fun x => (lattice σ s).mul_mem x.mem hg
    · exact fun x => hn.right_change x.bounded hK
  · refine ⟨Equiv.refl _,?_⟩
    have h₁ : (1:ℝ) ≤ (cost σ s c₀:ℝ)*K/M := by
      rw [le_div_iff₀ (by exact_mod_cast hM : (0:ℝ) < M),one_mul]
      exact_mod_cast (Nat.le_of_not_ge hK).trans (Nat.le_mul_of_pos_left _
        (show 0 < cost σ s c₀ from Nat.succ_pos _))
    apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finite.card_subtype_le _)

end Box

omit [Fintype σ] [DecidableEq σ] in
theorem Near.rescale {g h : G σ s ℤ} {T A : ℕ} (hn : Near T K g h) (hA : 0 < A)
    (hT : T ≤ A*M) : Near M (K*A^s) g h := by
  intro r
  apply (hn.mono hT le_rfl r).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA
    ((Nat.sub_le ..).trans (step_le r))))

theorem match_offset (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {g : G σ s ℤ} {T A : ℕ} (hg : g ∈ lattice σ s) (hb : Bounded T g)
    (hi : Bounded T g⁻¹) (d : Direction σ s) (j : ℤ) (hj : j.natAbs ≤ T)
    (hA : 0 < A) (hT : T ≤ A*M) :
    Match (fun x : Box σ s M => x.val*g*line d j) (fun x => x.val*g)
      ((Box.cost σ s c₀:ℝ)*((gain σ s*(gain σ s*j.natAbs))*A^s:ℕ)/M) := by
  have hn := ((bounded_line d j le_rfl).near hj).conjugate hb hi hj
  have hm := Box.match_right h hM ((lattice σ s).mul_mem
    ((lattice σ s).mul_mem hg (line_mem d j)) ((lattice σ s).inv_mem hg)) (hn.rescale hA hT)
  simpa [mul_assoc] using hm.map (· * g)

end Singmaster.Growing.Transport
