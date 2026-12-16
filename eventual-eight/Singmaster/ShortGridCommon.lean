import Singmaster.GridFinite

set_option autoImplicit false

open MvPolynomial

namespace Singmaster

variable {K : Type*} [Field K]

private theorem short_shift_zero_left (R : MvPolynomial (Fin 2) K)
    (hR : R.degreeOf 0 = 0) (u : K) : shift₂ u 0 R = R := by
  classical
  conv_lhs => rw [R.as_sum]
  conv_rhs => rw [R.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have h0 : s 0 = 0 := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hR.le s hs)
  rw [monomial_eq, Finsupp.prod_fintype s (fun i j => X i ^ j) (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp [h0]

private theorem short_cast_inj (p : ℕ) [CharP K p] {a b : ℕ}
    (ha : a < p) (hb : b < p) (h : (a : K) = (b : K)) : a = b := by
  have h' := (CharP.cast_eq_iff_mod_eq K p).mp h
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h'

private theorem short_n_lt {n p : ℕ} (hn : 0 < n) (hp : 10*n^2 < p) : n < p := by
  have h := Nat.le_mul_of_pos_right n hn
  rw [pow_two] at hp
  omega

/-- The short first side rules out every mixed common factor: if a common
factor has positive X-degree, count its translates along the long side. -/
theorem short_common_line {m n A e : ℕ} {R B : MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hmn : m ≤ n)
    (hp : 10*n^2 < p) (he : 0 < e)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n)) (hirr : Irreducible R)
    (hR : ∀ z : Fin m × Fin n, R^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B)
    (x y : K) (hz : R ∈ pointIdeal x y) :
    e ≤ A ∧ ∃ b d : ℤ, Admissible m n A b d ∧
      Associated R (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y)) := by
  classical
  have hn : 0 < n := by omega
  have hnp := short_n_lt hn hp
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hbox
  let z : Fin m × Fin n := (⟨0,hm⟩,⟨0,hn⟩)
  have hdvd : R ∣ B := (dvd_pow_self _ he.ne').trans (by simpa [z] using hR z)
  have hboxR := box_of_dvd hB hdvd hbox
  have hAp : A ≤ n := (Nat.le_mul_of_pos_right A hm).trans hl.le
  have hD : R.totalDegree < p := by
    apply (affine_total_degree R).trans_lt
    have h := mem_box_iff.mp hboxR
    have hab := Nat.mul_le_mul_right n hAp
    have hn2 := Nat.le_mul_of_pos_right n hn
    rw [pow_two] at hp
    omega
  have hv : Associated R (line₂ (1:K) 0 x) ∨ Associated R (line₂ 0 (1:K) y) := by
    by_cases h0 : R.degreeOf 0 = 0
    · apply Or.inr
      have h := period_line_associated p (1:K) 0 x y (Or.inl one_ne_zero) R hD
        (short_shift_zero_left R h0 1) (mem_pointIdeal.mp hz) hirr
      have h' := line₂_scaled_associated (0:K) 1 x y (-1) (neg_ne_zero.mpr one_ne_zero)
      exact (by simpa only [line₂] using h.trans (by simpa [line₂] using h'))
    · apply Or.inl
      let f (j : Fin n) := shift₂ 0 (-(j.val:K)) R
      have hfdvd (j : Fin n) : (f j)^e ∣ B := by
        have hh := map_dvd (shift₂ 0 (-(j.val:K))) (hR (⟨0,hm⟩,j))
        simpa [f,shift₂_add] using hh
      have hfI (j : Fin n) : Irreducible (f j) := hirr.map (shift₂ _ _)
      have hnot : ¬ Pairwise (fun i j => ¬ Associated (f i) (f j)) := by
        intro hpair
        have hcount := sum_degreeOf_le_of_pow_dvd f B hB e 0 hfI hpair hfdvd
        have hsum : n ≤ ∑ j : Fin n, (f j).degreeOf 0 := by
          have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun _ => (1:ℕ)) (g := fun j => (f j).degreeOf 0) (fun j _ => by
              simpa only [f,shift₂_degreeOf] using Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero h0))
          simpa using h
        exact (hl.not_ge ((hsum.trans
          ((Nat.le_mul_of_pos_left _ he).trans hcount)).trans h₁))
      simp only [Pairwise, not_forall, not_not] at hnot
      obtain ⟨i,j,hij,hassoc⟩ := hnot
      let v : K := (i.val:K) - (j.val:K)
      have hv : v ≠ 0 := by
        intro hv
        exact hij (Fin.ext (short_cast_inj p (i.isLt.trans hnp) (j.isLt.trans hnp)
          (sub_eq_zero.mp hv)))
      have hA : Associated R (shift₂ 0 v R) := by
        have h := hassoc.map (shift₂ 0 (i.val:K))
        simpa [f,v,shift₂_add,sub_eq_add_neg] using h
      have hshift := shift₂_eq_of_associated p 0 v R hirr.ne_zero hA.symm
      have h := period_line_associated p 0 v x y (Or.inr hv) R hD hshift
        (mem_pointIdeal.mp hz) hirr
      have h' := line₂_scaled_associated (1:K) 0 x y v hv
      exact (by simpa only [line₂] using h.trans (by simpa [line₂] using h'))
  have hn1 : (1:ℤ).natAbs ≤ n := by simpa using Nat.succ_le_iff.mpr hn
  have hA1 : (1:ℤ).natAbs ≤ A := by simpa using Nat.succ_le_iff.mpr ha
  have hfin (b d : ℤ) (hax : (b = 1 ∧ d = 0) ∨ (b = 0 ∧ d = 1))
      (hA : Associated R (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y))) :
      e ≤ A ∧ Admissible m n A b d := by
    have hb : b.natAbs ≤ n := by rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    have hd : d.natAbs ≤ n := by rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    have hne : b ≠ 0 ∨ d ≠ 0 := by rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    obtain ⟨hleft,hright⟩ := line_degree_count p hmn hp hnp hb hd hne hB
      (hA.irreducible hirr) (fun z => hA.pow_pow.dvd_iff_dvd_left.mp (hR z))
    have hL : b ≠ 0 → e * (normalValues m n b d).card ≤ A*m :=
      fun hb => (hleft hb).trans h₁
    have hR' : d ≠ 0 → e * (normalValues m n b d).card ≤ A*n :=
      fun hd => (hright hd).trans h₂
    have hEA : e ≤ A := by
      rcases hne with hnz | hnz
      · exact Nat.le_of_mul_le_mul_right
          ((Nat.mul_le_mul_left _ (le_normalValues_card_left hn hnz)).trans (hL hnz)) hm
      · exact Nat.le_of_mul_le_mul_right
          ((Nat.mul_le_mul_left _ (le_normalValues_card_right hm hnz)).trans (hR' hnz)) hn
    refine ⟨hEA,?_,?_,hne,fun hb => (Nat.le_mul_of_pos_left _ he).trans (hL hb),
      fun hd => (Nat.le_mul_of_pos_left _ he).trans (hR' hd)⟩
    · rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    · rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  rcases hv with hx | hy
  · have hx' : Associated R (line₂ ((1:ℤ):K) ((0:ℤ):K)
      (((1:ℤ):K)*x+((0:ℤ):K)*y)) := by simpa using hx
    obtain ⟨he',hg⟩ := hfin 1 0 (Or.inl ⟨rfl,rfl⟩) hx'
    exact ⟨he',1,0,hg,hx'⟩
  · have hy' : Associated R (line₂ ((0:ℤ):K) ((1:ℤ):K)
      (((0:ℤ):K)*x+((1:ℤ):K)*y)) := by simpa using hy
    obtain ⟨he',hg⟩ := hfin 0 1 (Or.inr ⟨rfl,rfl⟩) hy'
    exact ⟨he',0,1,hg,hy'⟩

/-- A point beyond the rectangle misses the multiplier. In a sufficiently
long rectangle an admissible line has only one nonzero normal coordinate. -/
theorem short_eval_multiplier {m n A a b p : ℕ} [CharP K p]
    (_ha : 0 < A) (hm : 0 < m) (hl : A*m < n) (hp : 10*n^2 < p)
    (ham : m ≤ a) (hbn : n ≤ b) (hap : a < p) (hbp : b < p) :
    MvPolynomial.eval ![(a:K),(b:K)] (multiplier K m n A) ≠ 0 := by
  have hn : 0 < n := by omega
  have hnp := short_n_lt hn hp
  have hAp : A < p := ((Nat.le_mul_of_pos_right A hm).trans_lt hl).trans hnp
  let E := MvPolynomial.eval ![(a:K),(b:K)]
  have hEC (r : K) : E (C r) = r := by simp [E]
  have hE₀ : E (X 0) = (a:K) := by simp [E]
  have hE₁ : E (X 1) = (b:K) := by simp [E]
  have h₀ {r : ℕ} (hr : r < m) : (a:K) - (r:K) ≠ 0 := by
    intro hz
    have he := short_cast_inj p hap (hr.trans_le ham |>.trans hap) (sub_eq_zero.mp hz)
    omega
  have h₁ {r : ℕ} (hr : r < n) : (b:K) - (r:K) ≠ 0 := by
    intro hz
    have he := short_cast_inj p hbp (hr.trans_le hbn |>.trans hbp) (sub_eq_zero.mp hz)
    omega
  change E (multiplier K m n A) ≠ 0
  simp only [multiplier, allLines, lineBlock, map_mul, map_pow, map_prod, map_sub,
    map_add, hEC, hE₀, hE₁]
  apply mul_ne_zero
  · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
      (fun r hr => h₀ (Finset.mem_range.mp hr)))
  · apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    obtain ⟨c,d⟩ := z
    have had := mem_normals.mp hz
    have hcd : c = 0 ∨ d = 0 := by
      by_contra! hh
      exact hl.not_ge ((le_normalValues_card_right hm hh.2).trans (had.2.2.2.1 hh.1))
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    apply pow_ne_zero
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [show (c:K)*(a:K)+(d:K)*(b:K) - ((c:K)*(i:K)+(d:K)*(j:K)) =
      (c:K)*((a:K)-(i:K))+(d:K)*((b:K)-(j:K)) by ring]
    rcases hcd with hc | hd
    · have hd : d ≠ 0 := had.2.2.1.resolve_left (not_not_intro hc)
      simpa [hc] using mul_ne_zero
        (small_int_cast_ne_zero p (had.2.1.trans_lt hAp) hd) (h₁ (Finset.mem_range.mp hj))
    · have hc : c ≠ 0 := had.2.2.1.resolve_right (not_not_intro hd)
      simpa [hd] using mul_ne_zero
        (small_int_cast_ne_zero p (had.1.trans_lt hAp) hc) (h₀ (Finset.mem_range.mp hi))

end Singmaster

