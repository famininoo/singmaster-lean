import Growing07.Transport.Monomial
import Mathlib.Algebra.Field.ZMod

/-!
# The integral lattice, its congruence classes, and small representatives

A single `UniformMonomials` witness per group fixes c₀ throughout the
transport. We use the ring-homomorphic reduction of the entire graph group,
rather than reducing a word with an unknown length.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} {s L M c₀ C N : ℕ} [NeZero s]

/-- An integral coordinate bound at homogeneous scale M. -/
def Bounded (M : ℕ) (g : G σ s ℤ) : Prop :=
  ∀ r, (entry g r).natAbs ≤ M ^ step r

omit [NeZero s] in
theorem Bounded.mono {g : G σ s ℤ} {M' : ℕ} (h : Bounded M g) (hle : M ≤ M') :
    Bounded M' g := fun r => (h r).trans (Nat.pow_le_pow_left hle _)

omit [NeZero s] in
theorem Bounded.u {g : G σ s ℤ} (h : Bounded M g) (i : σ) : (g.u i).natAbs ≤ M := by
  simpa [step] using h (.inl i)

omit [NeZero s] in
theorem Bounded.poly {g : G σ s ℤ} (h : Bounded M g) (a : Mon σ (s-1)) :
    (g.poly.coeff a.val).natAbs ≤ M^(s-a.val.degree) := h (.inr a)

/-- Horizontal translation. -/
def hor (s : ℕ) [NeZero s] (u : σ → ℤ) : G σ s ℤ :=
  ⟨u,0,by simpa using Nat.pos_of_ne_zero (NeZero.ne s)⟩

@[simp] theorem hor_zero : hor s (0 : σ → ℤ) = 1 := rfl

theorem hor_add (u v : σ → ℤ) : hor s (u+v) = hor s u * hor s v := by
  apply G.ext <;> simp [hor]

/-- Reduction mod d of the whole group. -/
def reduce (d : ℕ) : G σ s ℤ →* G σ s (ZMod d) := Graph.map (Int.castRingHom (ZMod d))

theorem reduce_entry (d : ℕ) (g : G σ s ℤ) (r : Root σ s) :
    entry (reduce d g) r = ↑(entry g r) := entry_map _ _ _

theorem reduce_eq_iff (d : ℕ) (g h : G σ s ℤ) :
    reduce d g = reduce d h ↔ ∀ r, (d:ℤ) ∣ entry h r - entry g r := by
  rw [← entry_injective.eq_iff, funext_iff]
  simp only [reduce_entry, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]

theorem entry_one {R : Type*} [CommRing R] (r : Root σ s) :
    entry (1 : G σ s R) r = 0 := by
  cases r <;> simp

theorem reduce_one_iff (d : ℕ) (g : G σ s ℤ) :
    reduce d g = 1 ↔ ∀ r, (d:ℤ) ∣ entry g r := by
  rw [eq_comm]
  simpa [entry_one] using (reduce_eq_iff d 1 g)

theorem reduce_of_dvd {d k : ℕ} (hd : d ∣ k) {g h : G σ s ℤ}
    (e : reduce k g = reduce k h) : reduce d g = reduce d h :=
  (reduce_eq_iff ..).mpr fun r => (show (d:ℤ) ∣ (k:ℤ) by exact_mod_cast hd).trans
    ((reduce_eq_iff ..).mp e r)

variable [DecidableEq σ]

theorem hor_word [Fintype σ] (u : σ → ℤ)
    (hd : ∀ i, (L:ℤ) ∣ u i) (hL : 0 < L) (hu : ∀ i, (u i).natAbs ≤ L*M) :
    hor s u ∈ letters σ s L M ^ Fintype.card σ := by
  let x (i : σ) : σ → ℤ := Pi.single i (u i)
  have hsum (X : Finset σ) : hor s (∑ i ∈ X, x i) ∈ letters σ s L M ^ X.card := by
    induction X using Finset.induction_on with
    | empty => simp
    | insert i X hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.sum_insert hi, hor_add]
      apply Set.mul_mem_mul _ ih
      obtain ⟨t,ht⟩ := hd i
      have hb := hu i
      rw [ht,Int.natAbs_mul,Int.natAbs_natCast] at hb
      exact ⟨.inl i,t,Nat.le_of_mul_le_mul_left hb hL,by rw [← ht]; rfl⟩
  have h : (∑ i, x i) = u := by
    funext i
    simp only [Finset.sum_apply,x,Finset.sum_pi_single,Finset.mem_univ,ite_true]
  simpa [h] using hsum Finset.univ

variable [Fintype σ]

theorem hor_mem (u : σ → ℤ) : hor s u ∈ lattice σ s :=
  word_mem (hor_word (L:=1) (M:=Finset.univ.sup (fun i => (u i).natAbs)) u
    (by simp) one_pos (by
      intro i
      rw [one_mul]
      exact Finset.le_sup (f:=fun i => (u i).natAbs) (Finset.mem_univ i)))

theorem UniformMonomials.poly_mem (h : UniformMonomials σ s c₀ C N)
    (p : MvPolynomial σ ℤ) (hp : p.totalDegree < s)
    (hd : ∀ a : Mon σ (s-1), (c₀:ℤ) ∣ p.coeff a.val) :
    ∃ g ∈ lattice σ s, g.u = 0 ∧ g.poly = p := by
  let M := (Finset.univ.sup (fun a : Mon σ (s-1) => (p.coeff a.val).natAbs))+1
  have hb (a : Mon σ (s-1)) : (p.coeff a.val).natAbs ≤ (1*M)^(s-a.val.degree) := by
    rw [one_mul]
    refine le_trans (b:=M) ?_ (Nat.le_self_pow (step_pos (Sum.inr a : Root σ s)).ne' _)
    exact (Finset.le_sup (f:=fun a : Mon σ (s-1) => (p.coeff a.val).natAbs)
      (Finset.mem_univ a)).trans (Nat.le_succ _)
  obtain ⟨g,hg,hx⟩ := h.writes 1 M one_pos (Nat.succ_pos _) p hp (by simpa using hd) hb
  exact ⟨g,word_mem hg,hx⟩

theorem UniformMonomials.mem (h : UniformMonomials σ s c₀ C N)
    (g : G σ s ℤ) (hd : ∀ a : Mon σ (s-1), (c₀:ℤ) ∣ g.poly.coeff a.val) :
    g ∈ lattice σ s := by
  obtain ⟨x,hx,hxu,hxp⟩ := h.poly_mem g.poly g.degree_lt hd
  have h₁ : g = hor s g.u * x := by apply G.ext <;> simp [hor,hxu,hxp]
  rw [h₁]
  exact (lattice σ s).mul_mem (hor_mem _) hx

theorem UniformMonomials.mem_of_reduce (h : UniformMonomials σ s c₀ C N)
    {g x : G σ s ℤ} (hg : g ∈ lattice σ s) (he : reduce c₀ g = reduce c₀ x) :
    x ∈ lattice σ s := by
  have hx : g⁻¹*x ∈ lattice σ s := by
    apply h.mem
    have hh : reduce c₀ (g⁻¹*x) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    exact fun a => (reduce_one_iff ..).mp hh (.inr a)
  simpa using (lattice σ s).mul_mem hg hx

theorem UniformMonomials.graph_mem (h : UniformMonomials σ s c₀ C N)
    (D : MvPolynomial σ ℤ) (u : σ → ℤ) :
    graph s ((c₀:ℤ) • D) u ∈ lattice σ s := by
  apply h.mem
  intro a
  have ha := a.le.trans_lt (Nat.sub_one_lt (NeZero.ne s))
  rw [graph_poly, coeff_trunc, ite_eq_left ha, map_smul, coeff_smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- Canonical small representative independent of any place over ℓ. -/
def small (c₀ d : ℕ) (g : G σ s ℤ) : G σ s ℤ :=
  ofEntry fun r => entry g r % ((c₀*d:ℕ):ℤ)

omit [DecidableEq σ] in
theorem small_reduce (c₀ d : ℕ) (g : G σ s ℤ) :
    reduce (c₀*d) (small c₀ d g) = reduce (c₀*d) g := by
  apply (reduce_eq_iff ..).mpr
  intro r
  rw [small, entry_ofEntry]
  exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)

theorem UniformMonomials.small_mem (h : UniformMonomials σ s c₀ C N)
    (d : ℕ) {g : G σ s ℤ} (hg : g ∈ lattice σ s) : small c₀ d g ∈ lattice σ s :=
  h.mem_of_reduce hg (reduce_of_dvd (dvd_mul_right ..) (small_reduce c₀ d g).symm)

omit [DecidableEq σ] in
theorem small_range {d : ℕ} (hc : 0 < c₀) (hd : 0 < d) (g : G σ s ℤ)
    (r : Root σ s) :
    0 ≤ entry (small c₀ d g) r ∧ entry (small c₀ d g) r < ((c₀*d:ℕ):ℤ) := by
  rw [small,entry_ofEntry]
  have h : 0 < ((c₀*d:ℕ):ℤ) := by positivity
  exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

end Singmaster.Growing.Transport
