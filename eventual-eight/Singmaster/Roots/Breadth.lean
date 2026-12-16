import Singmaster.Roots.Layout
/-! One common bound on the coordinate degrees of all four factors.
Here and below the dimensions are independent of N and of both column sizes,
including when the two columns have incomparable sizes. -/


set_option autoImplicit false
noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}

variable {n m : ℕ} {P Q : MvPolynomial (Vars k) R}

def stretch (l : Fin 2 → ℕ) {k : ℕ} : Vars k → ℕ
  | .inl (.inl i) => l i
  | _ => 1

theorem stretch_pos (hl : ∀ i, 0 < l i) (v : Vars k) : 0 < stretch l v := by
  rcases v with ((i|i)|v)
  · exact hl i
  · exact Nat.one_pos
  · exact Nat.one_pos

def FitsRect (l : Fin 2 → ℕ) (n : ℕ) (P : MvPolynomial (Vars k) R) : Prop :=
  ∀ v, degreeOf v P ≤ n * stretch l v

theorem FitsRect.mono (hp : FitsRect l n P) (hn : n ≤ m) : FitsRect l m P :=
  fun v => (hp v).trans (Nat.mul_le_mul_right _ hn)

theorem FitsRect.mul (hp : FitsRect l n P) (hq : FitsRect l m Q) :
    FitsRect l (n+m) (P*Q) := by
  intro v
  rw [Nat.add_mul]
  exact (degreeOf_mul_le ..).trans (Nat.add_le_add (hp v) (hq v))

theorem FitsRect.sub (hp : FitsRect l n P) (hq : FitsRect l n Q) :
    FitsRect l n (P-Q) :=
  fun v => (degreeOf_sub_le ..).trans (max_le (hp v) (hq v))

theorem FitsRect.support (hp : FitsRect l n P) (hl : ∀ i, 0 < l i) :
    P.support ⊆ rect l k n := by
  intro a ha
  apply mem_rect.mpr
  have h (v : Vars k) := (le_degreeOf_of_mem_support v ha).trans (hp v)
  refine ⟨fun i => ?_,fun i => ?_,?_,fun i => ?_⟩
  · have hv : a (x i) ≤ n*l i := h (x i)
    rw [Nat.mul_comm, Nat.succ_mul]
    exact hv.trans_lt (Nat.lt_add_of_pos_right (hl i))
  · simpa [stretch,y] using h (y i)
  · simpa [stretch,theta] using h theta
  · simpa [stretch,digit] using h (digit i)

theorem fits_zero : FitsRect l n (0 : MvPolynomial (Vars k) R) :=
  fun v => by simp

theorem fits_monomial {a : Vars k →₀ ℕ} (ha : ∀ v, a v ≤ n * stretch l v) :
    FitsRect l n (monomial a (1:R)) := by
  intro v
  rw [degreeOf_le_iff]
  intro b hb
  obtain rfl := mem_singleton.mp (support_monomial_subset hb)
  exact ha v

theorem fits_rectPoly (a : Rect U k r) (hU : ∀ i, U i ≤ l i) :
    FitsRect l (r+1) (rectPoly (R:=R) a) := by
  obtain ⟨hx,hy,hθ,hd⟩ := mem_rect.mp a.property
  apply fits_monomial
  rintro ((i|i)|(_|i))
  · change a.val (x i) ≤ (r+1)*l i
    rw [Nat.mul_comm]
    exact (hx i).le.trans (Nat.mul_le_mul_right _ (hU i))
  · simpa [stretch,y] using (hy i).trans (Nat.le_succ r)
  · simpa [stretch,theta] using hθ.trans (Nat.le_succ r)
  · simpa [stretch,digit] using (hd i).trans (Nat.le_succ r)

theorem degree_digitPoly :
    (digitPoly R (σ:=Vars k) theta prefixDigit).totalDegree ≤ k := by
  rcases subsingleton_or_nontrivial R with hR|_
  · rw [Subsingleton.elim (digitPoly R (σ:=Vars k) theta prefixDigit) 0]; simp
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans ((Nat.add_le_add_right (totalDegree_pow ..) _).trans ?_)
  rw [totalDegree_X,totalDegree_X,mul_one]
  exact i.isLt

theorem fits_digit (hl : ∀ i, 0 < l i) :
    FitsRect l (B*T*k)
      (digitPoly R (σ:=Vars k) theta prefixDigit ^ (B*(T-2*J))) := by
  intro v
  refine (degreeOf_le_totalDegree ..).trans ((totalDegree_pow ..).trans ?_)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) degree_digitPoly).trans
    (Nat.le_mul_of_pos_right _ (stretch_pos hl v))

def probeRadius (k B C₀ : ℕ) : ℕ := 20*(B+C₀+1)*(k+1)
def boxRate (k B C₀ : ℕ) : ℕ := probeRadius k B C₀ + B*k + 2

theorem supp₁_width {a : Vars k →₀ ℕ} (ha : a ∈ support₁ l η k B C₀ T) :
    ∀ v, a v ≤ supportWidth l k B C₀ T v := by
  obtain ⟨f,-,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  intro v
  simpa using (f v).isLt

theorem supp₂_width {a : Vars k →₀ ℕ} (ha : a ∈ support₂ l η k B C₀ T) :
    ∀ v, a v ≤ supportWidth l k B C₀ T v := by
  obtain ⟨f,-,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  intro v
  simpa using (f v).isLt

theorem width_le (l : Fin 2 → ℕ) (k B C₀ T : ℕ) (v : Vars k) :
    supportWidth l k B C₀ T v ≤ probeRadius k B C₀ * T * stretch l v := by
  have hs : supportScale l v ≤ (k+1)*stretch l v := by
    rcases v with ((i|i)|(_|i)) <;> simp [supportScale,stretch]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine (Nat.mul_le_mul_left (supportRadius B C₀ T) hs).trans ?_
  unfold supportRadius probeRadius
  exact le_of_eq (by ring)

theorem fits_probe₁ (u : Probe l η k B C₀ T) :
    FitsRect l (boxRate k B C₀*T) (probe₁ (R:=R) u) := by
  rcases u with a|b
  · apply FitsRect.mono (n:=probeRadius k B C₀*T)
    · apply fits_monomial
      exact fun v => (supp₁_width a.property v).trans (width_le ..)
    · exact Nat.mul_le_mul_right _ (by unfold boxRate; omega)
  · exact fits_zero

theorem fits_probe₂ (hl : ∀ i, 0 < l i) (u : Probe l η k B C₀ T) :
    FitsRect l (boxRate k B C₀*T) (probe₂ (R:=R) J u) := by
  rcases u with a|b
  · exact fits_zero
  · have hh : FitsRect l (probeRadius k B C₀*T) (monomial b.val (1:R)) :=
      fits_monomial fun v => (supp₂_width b.property v).trans (width_le ..)
    refine ((fits_digit (J:=J) (T:=T) (B:=B) hl).mul hh).mono ?_
    unfold boxRate
    nlinarith

theorem fits_v (a : Rect U k r) (hU : ∀ i, U i ≤ l i) (hr : r ≤ T) (ht : 0 < T) :
    FitsRect l (boxRate k B C₀*T) (rectPoly (R:=R) a) := by
  refine (fits_rectPoly a hU).mono ?_
  have hh : 2 ≤ boxRate k B C₀ := by unfold boxRate; omega
  exact (show r+1 ≤ 2*T by omega).trans (Nat.mul_le_mul_right _ hh)

end Singmaster.Roots
