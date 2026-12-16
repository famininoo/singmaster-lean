import Singmaster.Affine
import Singmaster.Collision

open MvPolynomial
open scoped Classical
set_option autoImplicit false
namespace Singmaster
variable {K : Type*} [Field K]

/-- Normals selected independently of the polynomial. -/
def Admissible (m n A : ℕ) (b d : ℤ) : Prop :=
  b.natAbs ≤ A ∧ d.natAbs ≤ A ∧ (b ≠ 0 ∨ d ≠ 0) ∧
    (b ≠ 0 → (normalValues m n b d).card ≤ A*m) ∧
    (d ≠ 0 → (normalValues m n b d).card ≤ A*n)

theorem affine_total_degree (B : MvPolynomial (Fin 2) K) :
    B.totalDegree ≤ B.degreeOf 0 + B.degreeOf 1 := by
  rw [totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [Finsupp.sum_fintype s _ (by simp), Fin.sum_univ_two]
  exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl s hs) (degreeOf_le_iff.mp le_rfl s hs)

theorem normal_cast_inj (K : Type*) [Field K] (p : ℕ) [CharP K p]
    {m n : ℕ} {b d : ℤ} (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hb : b.natAbs ≤ n) (hd : d.natAbs ≤ n) :
    Set.InjOn (fun t : ℤ => (t:K)) ↑(normalValues m n b d) := by
  intro t ht s hs hh
  obtain ⟨⟨x,y⟩,hz,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨⟨x',y'⟩,hz',rfl⟩ := Finset.mem_image.mp hs
  simp only [Finset.mem_product,Finset.mem_range] at hz hz'
  apply (normal_mod_eq_iff (x := x) (x' := x') (y := y) (y' := y') hp hb hd
    (by omega) (by omega) (by omega) (by omega)).mp
  exact (CharP.intCast_eq_intCast K p).mp hh

theorem translated_line {m n e : ℕ} {b d : ℤ} {w : K}
    {B : MvPolynomial (Fin 2) K}
    (hIr : Irreducible (line₂ (b:K) (d:K) w))
    (hline : ∀ z : Fin m × Fin n,
      (line₂ (b:K) (d:K) w)^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B)
    {t : ℤ} (ht : t ∈ normalValues m n b d) :
    Irreducible (line₂ (b:K) (d:K) (w+(t:K))) ∧
      (line₂ (b:K) (d:K) (w+(t:K)))^e ∣ B := by
  obtain ⟨⟨x,y⟩,hz,rfl⟩ := Finset.mem_image.mp ht
  simp only [Finset.mem_product,Finset.mem_range] at hz
  let z : Fin m × Fin n := (⟨x,hz.1⟩,⟨y,hz.2⟩)
  have he : shift₂ (-(x:K)) (-(y:K)) (line₂ (b:K) (d:K) w) =
      line₂ (b:K) (d:K) (w+((b*(x:ℤ)+d*(y:ℤ):ℤ):K)) := by
    rw [shift₂_line₂]
    congr 1
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  change Irreducible (line₂ (b:K) (d:K) (w+((b*(x:ℤ)+d*(y:ℤ):ℤ):K))) ∧
    line₂ (b:K) (d:K) (w+((b*(x:ℤ)+d*(y:ℤ):ℤ):K)) ^ e ∣ B
  rw [←he]
  refine ⟨hIr.map _, ?_⟩
  have h := map_dvd (shift₂ (-(x:K)) (-(y:K))) (hline z)
  simpa [z,shift₂_add] using h

theorem line_degree_count {m n e : ℕ} {b d : ℤ} {w : K}
    {B : MvPolynomial (Fin 2) K} (p : ℕ) [CharP K p]
    (hmn : m ≤ n) (hp : 10*n^2 < p) (hnp : n < p)
    (hb : b.natAbs ≤ n) (hd : d.natAbs ≤ n) (hne : b ≠ 0 ∨ d ≠ 0)
    (hB : B ≠ 0) (hIr : Irreducible (line₂ (b:K) (d:K) w))
    (hline : ∀ z : Fin m × Fin n,
      (line₂ (b:K) (d:K) w)^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B) :
    (b ≠ 0 → e * (normalValues m n b d).card ≤ B.degreeOf 0) ∧
    (d ≠ 0 → e * (normalValues m n b d).card ≤ B.degreeOf 1) := by
  let S := normalValues m n b d
  let f : S → MvPolynomial (Fin 2) K := fun t => line₂ (b:K) (d:K) (w+(t.val:K))
  have hirr : ∀ t, Irreducible (f t) :=
    fun t => (translated_line hIr hline t.property).1
  have hdvd : ∀ t, (f t)^e ∣ B :=
    fun t => (translated_line hIr hline t.property).2
  have hb' : b ≠ 0 → (b:K) ≠ 0 := small_int_cast_ne_zero p (hb.trans_lt hnp)
  have hd' : d ≠ 0 → (d:K) ≠ 0 := small_int_cast_ne_zero p (hd.trans_lt hnp)
  have hpair : Pairwise fun s t => ¬Associated (f s) (f t) := by
    intro s t hst ha
    have he := (line₂_associated_iff (hne.imp hb' hd')).mp ha
    have hcast := add_left_cancel he
    exact hst (Subtype.ext ((normal_cast_inj K p hmn hp hb hd) s.property t.property hcast))
  constructor
  · intro h
    have hsum := sum_degreeOf_le_of_pow_dvd f B hB e 0 hirr hpair hdvd
    simpa [f,line₂_degree_left,hb' h,S] using hsum
  · intro h
    have hsum := sum_degreeOf_le_of_pow_dvd f B hB e 1 hirr hpair hdvd
    simpa [f,line₂_degree_right,hd' h,S] using hsum

theorem admissible_of_degree_count {m n A e : ℕ} {b d : ℤ}
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (he : 0 < e)
    (hne : b ≠ 0 ∨ d ≠ 0) (hcop : Nat.Coprime b.natAbs d.natAbs)
    (hleft : b ≠ 0 → e * (normalValues m n b d).card ≤ A*m)
    (hright : d ≠ 0 → e * (normalValues m n b d).card ≤ A*n) :
    e ≤ A ∧ Admissible m n A b d := by
  have hl := Nat.le_mul_of_pos_left (normalValues m n b d).card he
  have hbd : e ≤ A := by
    rcases hne with hb | hd
    · have hcard : m ≤ (normalValues m n b d).card :=
        le_normalValues_card_left (by omega) hb
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ hcard).trans (hleft hb)) (by omega)
    · have hcard : n ≤ (normalValues m n b d).card :=
        le_normalValues_card_right (by omega) hd
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ hcard).trans (hright hd)) (by omega)
  have hh : b.natAbs ≤ A ∧ d.natAbs ≤ A := by
    by_cases hb : b = 0
    · rw [hb, Int.natAbs_zero,Nat.coprime_zero_left] at hcop
      rw [hb,Int.natAbs_zero,hcop]
      omega
    by_cases hd : d = 0
    · rw [hd, Int.natAbs_zero,Nat.coprime_zero_right] at hcop
      rw [hd,Int.natAbs_zero,hcop]
      omega
    exact (normal_coeff_bounds hm.le hmn ha he hb hd hcop (hleft hb)).2.2
  exact ⟨hbd,hh.1,hh.2,hne,fun hb => hl.trans (hleft hb),fun hd => hl.trans (hright hd)⟩

theorem common_power_line {m n A e : ℕ} {R B : MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p) (he : 0 < e)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n)) (hirr : Irreducible R)
    (hR : ∀ z : Fin m × Fin n, R^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B)
    (x y : K) (hz : R ∈ pointIdeal x y) :
    e ≤ A ∧ ∃ b d : ℤ, Admissible m n A b d ∧
      Associated R (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y)) := by
  have hnp : n < p := by
    have hh := Nat.le_mul_of_pos_right n (show 0 < n by omega)
    rw [Nat.pow_two] at hp
    omega
  have hmn' : m*n < p := by
    have hh := Nat.mul_le_mul_right n hmn
    rw [Nat.pow_two] at hp
    omega
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hbox
  have hdeg : B.degreeOf 0 + B.degreeOf 1 < m*n := by
    have h₃ := Nat.mul_le_mul_left A hmn
    have h₄ := Nat.mul_lt_mul_of_pos_right hm (show 0 < n by omega)
    rw [Nat.mul_assoc] at h₄
    omega
  have hR' (z : Fin m × Fin n) : R ∣ shift₂ (z.1.val:K) (z.2.val:K) B :=
    (dvd_pow_self _ he.ne').trans (hR z)
  obtain ⟨i,j,hi,hj,hij,hij',hs⟩ := shift_collision_period_nondegenerate p m n
    (hmn.trans hnp.le) hnp.le R B hirr hB hdeg hR'
  let z : Fin m × Fin n := (⟨0,by omega⟩,⟨0,by omega⟩)
  have hdvd : R ∣ B := by simpa [z] using hR' z
  have hboxR := box_of_dvd hB hdvd (show B ∈ box K (B.degreeOf 0) (B.degreeOf 1)
    from mem_box_iff.mpr ⟨le_rfl,le_rfl⟩)
  have hD : R.totalDegree < p :=
    (affine_total_degree R).trans_lt ((Nat.add_le_add (mem_box_iff.mp hboxR).1
      (mem_box_iff.mp hboxR).2).trans_lt (hdeg.trans hmn'))
  have hline := period_line_associated p (i:K) (j:K) x y hij' R hD hs
    (mem_pointIdeal.mp hz) hirr
  have hi' : (-i).natAbs ≤ n := by rw [Int.natAbs_neg]; omega
  obtain ⟨b,d,hcop,hne,hb,hd,heq⟩ := primitive_line p hnp hj.le hi'
    (by omega) x y
  rw [Int.cast_neg] at heq
  have hA := hline.trans heq
  have hdiv : ∀ z : Fin m × Fin n,
      (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y))^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B :=
    fun z => hA.pow_pow.dvd_iff_dvd_left.mp (hR z)
  obtain ⟨hleft,hright⟩ := line_degree_count p hmn hp hnp hb hd hne hB (hA.irreducible hirr) hdiv
  obtain ⟨he',hg⟩ := admissible_of_degree_count ha hm hmn he hne hcop
    (fun hb => (hleft hb).trans h₁) (fun hd => (hright hd).trans h₂)
  exact ⟨he',b,d,hg,hA⟩

end Singmaster
