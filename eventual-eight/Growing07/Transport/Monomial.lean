import Growing07.Transport.Words

/-!
# Efficient pure monomials

Induct on weight. Quotient/remainder splitting supplies the base-M digits.
The scale in `Extraction` kills all lower byproducts exactly, so only two
recursive calls per moment are necessary. A single common multiple gives
simultaneous control for every coefficient of an integral polynomial.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} [DecidableEq σ] {s : ℕ} [NeZero s]

/-- Uniform cost: the multiplier k allows for prior extraction weights.
Every actual parameter is divisible by L; at weight w the desired output
therefore has a factor L^w. -/
def Efficient (s : ℕ) [NeZero s] (a : σ →₀ ℕ) (w : ℕ) (c : ℤ) (C N : ℕ) : Prop :=
  ∀ (L M A : ℕ), 0 < M → 0 < A → ∀ k : ℤ, k.natAbs ≤ A → ∀ z : ℕ, z ≤ M^w →
    Writes s L (C*A*M) N (monomial a (c*k*(z:ℤ)*(L:ℤ)^w))

theorem efficient_top (a : σ →₀ ℕ) (ha : a.degree + 1 = s) :
    Efficient s a 1 1 1 1 := by
  intro L M A _ _ k hk z hz
  let d : Direction σ s := .inr ⟨a,ha⟩
  let t := k*(z:ℤ)
  refine ⟨line d ((L:ℤ)*t), ?_, rfl, ?_⟩
  · rw [pow_one]
    refine ⟨d,t,?_,rfl⟩
    rw [pow_one] at hz
    simpa [t, Int.natAbs_mul] using Nat.mul_le_mul hk hz
  · change monomial a ((L:ℤ)*t) = _
    congr 1
    dsimp [t]; ring

def weightBound (s : ℕ) : ℕ := (Finset.univ.sup fun j => (wt s j).natAbs)+1

private theorem bound_wt (s : ℕ) (j : Fin (s+2)) : (wt s j).natAbs ≤ weightBound s :=
  (Finset.le_sup (f:=fun j => (wt s j).natAbs) (Finset.mem_univ j)).trans (Nat.le_succ _)

variable {a : σ →₀ ℕ} {w C N : ℕ} {c : ℤ}

theorem Efficient.multiply (i : σ) (ha : a.degree < s)
    (h : Efficient s (a + Finsupp.single i 1) w c C N)
    (L M A : ℕ) (hM : 0 < M) (hA : 0 < A) (k : ℤ) (hk : k.natAbs ≤ A)
    (z y : ℕ) (hz : z ≤ M^w) (hy : y ≤ M) :
    Writes s L ((C * weightBound s + (s+2))*A*M) ((s+2)*(1+N+1))
      (monomial a ((scale s * (a i + 1 : ℤ) * c)*k*((z*y:ℕ):ℤ)*(L:ℤ)^(w+1))) := by
  have : Nonempty σ := ⟨i⟩
  let b := c*k*(z:ℤ)*(L:ℤ)^w
  have he : (scale s * (a i + 1 : ℤ) * c)*k*((z*y:ℕ):ℤ)*(L:ℤ)^(w+1) =
      scale s * (a i + 1 : ℤ) * b * ((L:ℤ)*y) := by
    dsimp [b]; rw [pow_succ]; ring
  have hcard : (Finset.univ : Finset (Fin (s+2))).card = s+2 := by simp
  rw [he, ← extract_monomial _ _ _ _ ha, ← (congrArg (· * (1+N+1)) hcard)]
  apply Writes.sum
  intro j _
  rw [show wt s j * b = c*(wt s j*k)*(z:ℤ)*(L:ℤ)^w by dsimp [b]; ring,
    show (j.val:ℤ)*((L:ℤ)*y) = (L:ℤ)*((j.val:ℤ)*y) by ring]
  have hb : 0 < weightBound s * A := Nat.mul_pos (by unfold weightBound; omega) hA
  have hw := h L M (weightBound s * A) hM hb (wt s j*k)
    (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (bound_wt _ _) hk) z hz
  refine (hw.mono ?_ le_rfl).translate_single i _ ?_
  · rw [← mul_assoc C (weightBound s) A]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have hj : j.val ≤ (C * weightBound s + (s+2))*A :=
      j.isLt.le.trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ hA))
    simpa [Int.natAbs_mul] using Nat.mul_le_mul hj hy

theorem Efficient.down (i : σ) (ha : a.degree < s)
    (h : Efficient s (a + Finsupp.single i 1) w c C N) :
    Efficient s a (w+1) (scale s * (a i + 1 : ℤ) * c)
      (C * weightBound s + (s+2)) ((s+2)*(1+N+1)+(s+2)*(1+N+1)) := by
  intro L M A hM hA k hk z hz
  have hq : z / M ≤ M^w := Nat.div_le_of_le_mul (by rw [← pow_succ']; exact hz)
  have h₁ := h.multiply i ha L M A hM hA k hk (z/M) M hq le_rfl
  have h₂ := h.multiply i ha L M A hM hA k hk 1 (z%M) (Nat.one_le_pow _ _ hM) (Nat.mod_lt z hM).le
  have he : z = z/M*M+1*(z%M) := by rw [one_mul, Nat.div_add_mod']
  rw [he, Nat.cast_add, mul_add (_ : ℤ) _ _, add_mul (_ : ℤ) _ _, map_add]
  exact h₁.add h₂

theorem exists_efficient [Nonempty σ] (a : σ →₀ ℕ) (ha : a.degree < s) :
    ∃ (c : ℤ) (C N : ℕ), c ≠ 0 ∧ Efficient s a (s-a.degree) c C N := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  have h (w : ℕ) (a : σ →₀ ℕ) (hw : a.degree + (w+1) = s) :
      ∃ (c : ℤ) (C N : ℕ), c ≠ 0 ∧ Efficient s a (w+1) c C N := by
    induction w generalizing a with
    | zero => exact ⟨1,1,1,one_ne_zero,efficient_top a hw⟩
    | succ w ih =>
      obtain ⟨c,C,N,hc,he⟩ := ih (a + Finsupp.single i 1) (by
        rw [map_add, Finsupp.degree_single]; omega)
      exact ⟨_,_,_,mul_ne_zero (mul_ne_zero (scale_ne_zero s) (by positivity)) hc,
        he.down i (by omega)⟩
  rw [show s - a.degree = (s-a.degree-1)+1 by omega]
  exact h _ a (by omega)

variable [Fintype σ]

/-- The common c₀ in the lattice assertion. C and N are uniform in the
divisor, the parameters, the scale and the direction of the monomial. -/
structure UniformMonomials (σ : Type*) [DecidableEq σ] (s : ℕ) [NeZero s]
    (c₀ C N : ℕ) : Prop where
  pos : 0 < c₀
  cost : ∀ (a : Mon σ (s-1)) (L M : ℕ), 0 < M → ∀ z : ℤ, z.natAbs ≤ M^(s-a.val.degree) →
    Writes s L (C*M) N (monomial a.val ((c₀:ℤ)*z*(L:ℤ)^(s-a.val.degree)))

theorem exists_uniform_monomials (σ : Type*) [DecidableEq σ] [Nonempty σ] [Fintype σ]
    (s : ℕ) [NeZero s] : ∃ c₀ C N, UniformMonomials σ s c₀ C N := by
  have h (a : Mon σ (s-1)) := exists_efficient a.val
    (a.le.trans_lt (Nat.sub_one_lt (NeZero.ne s)))
  choose c C N hc he using h
  let c₀ := (∏ a, c a).natAbs
  have hp : 0 < c₀ := Nat.pos_of_ne_zero <| Int.natAbs_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun a _ => hc a
  have hd (a : Mon σ (s-1)) : c a ∣ (c₀:ℤ) :=
    Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem c (Finset.mem_univ a))
  choose k hk using hd
  let A (a : Mon σ (s-1)) := (k a).natAbs+1
  refine ⟨c₀, Finset.univ.sup (fun a => C a * A a), Finset.univ.sup N, hp, ?_⟩
  intro a L M hM z hz
  have hka : (k a*z.sign).natAbs ≤ A a := by
    rw [Int.natAbs_mul, Int.natAbs_sign]
    unfold A
    split <;> simp
  have h' := he a L M (A a) hM (Nat.succ_pos _) _ hka z.natAbs hz
  have eq : (c₀:ℤ)*z = c a*(k a*z.sign)*(z.natAbs:ℤ) := by
    rw [hk, mul_assoc (c a) (k a) z, mul_assoc, mul_assoc, Int.sign_mul_natAbs]
  rw [eq]
  exact h'.mono (Nat.mul_le_mul_right _ (Finset.le_sup (f:=fun a => C a * A a)
    (Finset.mem_univ a))) (Finset.le_sup (f:=N) (Finset.mem_univ a))

variable {c₀ : ℕ}

theorem UniformMonomials.writes (h : UniformMonomials σ s c₀ C N)
    (L M : ℕ) (hL : 0 < L) (hM : 0 < M) (p : MvPolynomial σ ℤ) (hp : p.totalDegree < s)
    (hd : ∀ a : Mon σ (s-1), (c₀:ℤ)*(L:ℤ)^(s-a.val.degree) ∣ p.coeff a.val)
    (hb : ∀ a : Mon σ (s-1), (p.coeff a.val).natAbs ≤ (L*M)^(s-a.val.degree)) :
    Writes s L (C*M) (Fintype.card (Mon σ (s-1))*N) p := by
  have hsum : p = ∑ a : Mon σ (s-1), monomial a.val (p.coeff a.val) := by
    simpa [fromCoeffs, coeffVec_apply] using
      (fromCoeffs_coeffVec (Nat.le_sub_one_of_lt hp)).symm
  rw [hsum, ← Finset.card_univ]
  apply Writes.sum
  intro a _
  obtain ⟨z,hz⟩ := hd a
  have hzb : z.natAbs ≤ M^(s-a.val.degree) := by
    have h₁ := hb a
    rw [hz, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Int.natAbs_natCast, mul_pow] at h₁
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ h₁) (pow_pos hL _)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h.pos)
  rw [hz, mul_right_comm]
  exact h.cost a L M hM z hzb

end Singmaster.Growing.Transport
