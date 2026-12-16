import Growing07.Transport.Dilation

/-!
# A bounded word for every lattice point, with divisible repair parameters

This closes the lattice lemma of the transport manuscript. The proof first
uses one element per reduction class, a finite family. It then subtracts the
*entire* representative polynomial at once, not one graded layer at a time.
The remaining pure monomials use the exact extraction words. Dilation gives
the divisible case, with uniform constants also when the divisor is larger
than the scale.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable {s c₀ C N : ℕ} [NeZero s]

/-- Finite choice of residue representatives with bounds on the coordinates,
word lengths, and individual shifts all independent of the element. -/
theorem finite_reps (σ : Type*) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s : ℕ) [NeZero s] (c₀ : ℕ) (hc : 0 < c₀) :
    ∃ K : ℕ, ∀ g ∈ lattice σ s, ∃ x ∈ letters σ s 1 K ^ K,
      reduce c₀ x = reduce c₀ g ∧ ∀ r, (entry x r).natAbs ≤ K := by
  classical
  have : NeZero c₀ := ⟨hc.ne'⟩
  have : Finite (G σ s (ZMod c₀)) := Finite.of_injective _ entry_injective
  let T := {y : G σ s (ZMod c₀) // ∃ x ∈ lattice σ s, reduce c₀ x = y}
  have chooseRep (i : T) : ∃ (x : G σ s ℤ) (K : ℕ),
      x ∈ letters σ s 1 K ^ K ∧ reduce c₀ x = i.val ∧ ∀ r, (entry x r).natAbs ≤ K := by
    obtain ⟨x,⟨b,n,hx⟩,e⟩ := i.property
    let Q := Finset.univ.sup (fun r => (entry x r).natAbs)
    refine ⟨x,b+n+Q,word_mono (by omega) (by omega) hx,e,fun r => ?_⟩
    exact (Finset.le_sup (f:=fun r => (entry x r).natAbs) (Finset.mem_univ r)).trans
      (Nat.le_add_left ..)
  choose x k hk he hb using chooseRep
  obtain ⟨K,hK⟩ := (Set.finite_range k).bddAbove
  refine ⟨K,fun g hg => ?_⟩
  let i : T := ⟨reduce c₀ g,g,hg,rfl⟩
  have hi : k i ≤ K := hK (Set.mem_range_self _)
  exact ⟨x i,word_mono hi hi (hk i),he i,fun r => (hb i r).trans hi⟩

theorem pow_sum_dom (m k : ℕ) {w : ℕ} (hw : 0 < w) :
    m^w+k^w ≤ (m+k)^w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _))

theorem UniformMonomials.bounded_words (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, ∀ (M : ℕ), 0 < M → ∀ g ∈ lattice σ s, Bounded M g →
      g ∈ letters σ s 1 (A*M) ^ n := by
  obtain ⟨K,hK⟩ := finite_reps σ s c₀ h.pos
  refine ⟨(C+1)*(1+K), Fintype.card σ+K+Fintype.card (Index σ s)*N, ?_⟩
  intro M hM g hg hb
  obtain ⟨x,hx,he,hb'⟩ := hK g hg
  have hsub : (g.poly - x.poly).totalDegree < s :=
    (totalDegree_sub ..).trans_lt (max_lt g.degree_lt x.degree_lt)
  have hd (a : Index σ s) :
      (c₀:ℤ)*(1:ℤ)^(s-a.val.degree) ∣ (g.poly-x.poly).coeff a.val := by
    rw [one_pow,mul_one,coeff_sub_apply]
    exact (reduce_eq_iff ..).mp he (.inr a)
  have hp (a : Index σ s) :
      ((g.poly-x.poly).coeff a.val).natAbs ≤ (1*(M+K))^(s-a.val.degree) := by
    have hw : 0 < s-a.val.degree := step_pos (Sum.inr a : Root σ s)
    rw [coeff_sub_apply,one_mul]
    exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hb.poly a)
      ((hb' (.inr a)).trans (Nat.le_self_pow hw.ne' _))).trans (pow_sum_dom _ _ hw))
  obtain ⟨y,hy,hyu,hyp⟩ := h.writes 1 (M+K) one_pos (by omega) _ hsub hd hp
  have hhor : hor s (g.u-x.u) ∈ letters σ s 1 (M+K) ^ Fintype.card σ := by
    apply hor_word _ (by simp) one_pos
    intro i
    rw [Pi.sub_apply,one_mul]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (hb.u i) (hb' (.inl i)))
  have hre : g = hor s (g.u-x.u) * x * y := by
    apply G.ext
    · simp [hor,hyu]
    · simp [hor,hyu,hyp]
  have hmk : M+K ≤ (1+K)*M := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hM) _
  have hb₁ : M+K ≤ (C+1)*(1+K)*M := by
    rw [mul_assoc]; exact hmk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hb₂ : C*(M+K) ≤ (C+1)*(1+K)*M := by
    rw [mul_assoc]; exact Nat.mul_le_mul (Nat.le_succ C) hmk
  rw [hre]
  exact mul_word (mul_word (word_mono hb₁ le_rfl hhor)
    (word_mono ((Nat.le_add_left ..).trans hb₁) le_rfl hx)) (word_mono hb₂ le_rfl hy)

omit [Fintype σ] [DecidableEq σ] [Nonempty σ] in
theorem trivial_of_big_divisor {M L : ℕ} (hML : M < L) {g : G σ s ℤ}
    (hb : Bounded M g) (hg : reduce (L^s) g = 1) : g = 1 := by
  apply entry_injective; funext r; rw [entry_one]
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr ((reduce_one_iff ..).mp hg r)
  rw [Int.natAbs_natCast] at hd
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have hl : M^step r < L^s := (Nat.pow_lt_pow_left hML (step_pos r).ne').trans_le
    (Nat.pow_le_pow_right (by omega) (step_le r))
  exact hl.not_ge (h.trans (hb r))

/-- Absolute parameter bound: the integer passed to a letter is L*t.
The floor in the conclusion ensures |L*t| ≤ A*M, uniformly in L. -/
theorem UniformMonomials.divisible_words (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, ∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
      ∀ g ∈ lattice σ s, Bounded M g → reduce (L^s) g = 1 →
        g ∈ letters σ s L (A*M/L) ^ n := by
  obtain ⟨A,n,hA⟩ := h.bounded_words
  refine ⟨A*2,n,?_⟩
  intro L M hL hM hcop g hg hb hd
  by_cases hML : M < L
  · rw [trivial_of_big_divisor hML hb hd]
    exact Set.one_mem_pow one_letters
  obtain ⟨x,rfl⟩ := exists_undilate hd
  have hx := hA _ (Nat.succ_pos _) x (h.undilate_mem hcop hg) (undilate_bound hL hb)
  refine word_mono ?_ le_rfl (dilation_div_word hx L)
  rw [Nat.le_div_iff_mul_le hL, mul_assoc, Nat.succ_eq_add_one, add_mul, one_mul, mul_assoc A 2 M, two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) (by omega))

end Singmaster.Growing.Transport
