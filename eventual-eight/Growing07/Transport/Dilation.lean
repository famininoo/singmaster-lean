import Growing07.Transport.Lattice

/-!
# Graded dilation and division of lattice words

Dilation is proved coefficientwise, including all off-diagonal Hasse terms.
Dividing by ℓ is not assumed to preserve the lattice: we prove that by
Bézout modulo c₀, for coordinates satisfying the required divisibility.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} [Fintype σ] {s L M c₀ C N : ℕ} [NeZero s]

abbrev Index (σ : Type*) (s : ℕ) := Mon σ (s-1)

def evalPower (u : σ → ℤ) (m : σ →₀ ℕ) : ℤ := m.prod fun i n => u i ^ n

omit [NeZero s] in
theorem coeff_translate_sum {p : MvPolynomial σ ℤ} (hp : p.totalDegree < s) (u : σ → ℤ)
    (a : Index σ s) :
    (translate u p).coeff a.val = ∑ b : Index σ s,
      ((b.val.choose a.val : ℤ)*p.coeff b.val) * evalPower u (b.val-a.val) := by
  have he : p = ∑ b : Index σ s, monomial b.val (p.coeff b.val) := by
    simpa [fromCoeffs_apply,coeffVec_apply] using
      (fromCoeffs_coeffVec (Nat.le_sub_one_of_lt hp)).symm
  conv_lhs => rw [he, map_sum, coeff_sum_apply]
  simp only [coeff_translate_monomial,evalPower]

omit [Fintype σ] [NeZero s] in
theorem deg_decomp {a b : Index σ s} (h : a.val ≤ b.val) :
    s-a.val.degree = s-b.val.degree + (b.val-a.val).degree := by
  have hd : (b.val-a.val).degree + a.val.degree = b.val.degree := by
    rw [← map_add, tsub_add_cancel_of_le h]
  have := b.le
  omega

omit [Fintype σ] in
theorem evalPower_scale (d : ℤ) (u : σ → ℤ) (m : σ →₀ ℕ) :
    evalPower (fun i => d*u i) m = d^m.degree * evalPower u m := by
  simp only [evalPower, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]

def dilation (d : ℤ) (g : G σ s ℤ) : G σ s ℤ :=
  ofEntry (fun r => d^step r * entry g r)

theorem entry_dilation (d : ℤ) (g : G σ s ℤ) (r : Root σ s) :
    entry (dilation d g) r = d^step r * entry g r := by rw [dilation,entry_ofEntry]

theorem dilation_u (d : ℤ) (g : G σ s ℤ) :
    (dilation d g).u = fun i => d*g.u i := by
  funext i; simpa [step] using entry_dilation d g (.inl i)

theorem dilation_poly (d : ℤ) (g : G σ s ℤ) (a : Index σ s) :
    (dilation d g).poly.coeff a.val = d^(s-a.val.degree) * g.poly.coeff a.val :=
  entry_dilation d g (.inr a)

theorem dilation_translate (d : ℤ) (g h : G σ s ℤ) (a : Index σ s) :
    (translate (dilation d h).u (dilation d g).poly).coeff a.val =
      d^(s-a.val.degree)*(translate h.u g.poly).coeff a.val := by
  rw [coeff_translate_sum (dilation d g).degree_lt _ a,coeff_translate_sum g.degree_lt _ a,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a.val ≤ b.val
  · rw [dilation_poly _ _ b, dilation_u, evalPower_scale, deg_decomp hab, pow_add]
    ring
  · simp [Finsupp.choose_eq_zero_iff.mpr hab]

theorem dilation_mul (d : ℤ) (g h : G σ s ℤ) :
    dilation d (g*h) = dilation d g * dilation d h := by
  apply entry_injective
  funext r
  cases r with
  | inl i => simp [dilation_u, mul_add]
  | inr a =>
    simp only [entry_inr, dilation_poly _ _ a, mul_poly, coeff_add_apply,
      dilation_translate _ _ _ a, mul_add]

@[simp] theorem dilation_one (d : ℤ) : dilation d (1 : G σ s ℤ) = 1 := by
  apply entry_injective; funext r; simp [entry_dilation,entry_one]

theorem dilation_comp (d e : ℤ) (g : G σ s ℤ) :
    dilation d (dilation e g) = dilation (d*e) g := by
  apply entry_injective; funext r; simp [entry_dilation,mul_pow,mul_assoc]

theorem exists_undilate {g : G σ s ℤ} (hg : reduce (L^s) g = 1) :
    ∃ x : G σ s ℤ, dilation (L:ℤ) x = g := by
  have hd (r : Root σ s) : (L:ℤ)^step r ∣ entry g r := by
    have h := (reduce_one_iff ..).mp hg r
    rw [Nat.cast_pow] at h
    exact (pow_dvd_pow _ (step_le r)).trans h
  choose a ha using hd
  refine ⟨ofEntry a,entry_injective ?_⟩
  funext r
  rw [entry_dilation,entry_ofEntry,← ha]

theorem undilate_bound {g : G σ s ℤ} (hL : 0 < L)
    (hg : Bounded M (dilation (L:ℤ) g)) : Bounded (M/L+1) g := by
  intro r
  have h := hg r
  rw [entry_dilation, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  have hlt : M < L * (M/L+1) := by
    rw [mul_add,mul_one]
    have h₁ := Nat.div_add_mod M L
    have h₂ := Nat.mod_lt M hL
    omega
  have hh := Nat.pow_le_pow_left hlt.le (step r)
  rw [mul_pow] at hh
  exact Nat.le_of_mul_le_mul_left (h.trans hh) (pow_pos hL _)

variable [DecidableEq σ]

theorem dilation_line (d : ℤ) (i : Direction σ s) (t : ℤ) :
    dilation d (line i t) = line i (d*t) := by
  apply entry_injective
  funext r
  rw [entry_dilation]
  cases i with
  | inl i =>
    cases r with
    | inl j => by_cases he : j = i <;> simp [line,step,he]
    | inr a => simp [line]
  | inr a =>
    cases r with
    | inl j => simp [line]
    | inr b =>
      by_cases he : a.val = b.val
      · have h : s-b.val.degree = 1 := by rw [← he]; have := a.property; omega
        simp [line,step,h,he]
      · simp [line,he]

theorem dilation_word {g : G σ s ℤ} (h : g ∈ letters σ s 1 M ^ N) (d : ℤ) :
    dilation d g ∈ letters σ s 1 (d.natAbs*M) ^ N := by
  induction N generalizing g with
  | zero => simp only [pow_zero,Set.mem_one] at h ⊢; rw [h,dilation_one]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨x,hx,y,⟨i,t,ht,rfl⟩,rfl⟩ := h
    rw [dilation_mul, dilation_line]
    refine Set.mul_mem_mul (ih hx) ⟨i,d*t,?_,by simp⟩
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ ht

theorem dilation_div_word {g : G σ s ℤ} (h : g ∈ letters σ s 1 M ^ N) (L : ℕ) :
    dilation (L:ℤ) g ∈ letters σ s L M ^ N := by
  induction N generalizing g with
  | zero => simp only [pow_zero,Set.mem_one] at h ⊢; rw [h,dilation_one]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨x,hx,y,⟨i,t,ht,rfl⟩,rfl⟩ := h
    rw [dilation_mul, dilation_line]
    exact Set.mul_mem_mul (ih hx) ⟨i,t,ht,by simp⟩

theorem dilation_mem {g : G σ s ℤ} (hg : g ∈ lattice σ s) (d : ℤ) :
    dilation d g ∈ lattice σ s := by
  obtain ⟨_,_,hw⟩ := hg
  exact word_mem (dilation_word hw d)

theorem UniformMonomials.undilate_mem (h : UniformMonomials σ s c₀ C N)
    {g : G σ s ℤ} (hcop : L.Coprime c₀) (hg : dilation (L:ℤ) g ∈ lattice σ s) :
    g ∈ lattice σ s := by
  obtain ⟨d,e,hde⟩ := hcop.isCoprime
  have he : d*(L:ℤ) ≡ 1 [ZMOD (c₀:ℤ)] := Int.modEq_iff_dvd.mpr
    ⟨e,by rw [mul_comm (c₀:ℤ) e]; exact sub_eq_iff_eq_add'.mpr hde.symm⟩
  apply h.mem_of_reduce (dilation_mem hg d)
  rw [dilation_comp,reduce_eq_iff]
  intro r
  rw [entry_dilation]
  exact Int.modEq_iff_dvd.mp (by simpa using (he.pow (step r)).mul_right (entry g r))

end Singmaster.Growing.Transport
