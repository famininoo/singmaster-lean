import Growing07.ProbeScaled

/-! Explicit support layout for the three supplementary rectangles and
the two ordinary probe blocks. Compatible by definition with the rows
of firstProbe / secondProbe in arbitrary coefficient rings. -/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}

def box {σ : Type} [Fintype σ] (w : σ → ℕ) : Finset (σ →₀ ℕ) :=
  univ.image fun f : (i : σ) → Fin (w i) =>
    Finsupp.equivFunOnFinite.symm fun i => (f i).val

theorem mem_box {σ : Type} [Fintype σ] {w : σ → ℕ} {a : σ →₀ ℕ} :
    a ∈ box w ↔ ∀ i, a i < w i := by
  rw [box, mem_image]
  constructor
  · rintro ⟨f,-,rfl⟩ i
    simp
  · intro h
    refine ⟨fun i => ⟨a i,h i⟩,mem_univ _,?_⟩
    ext i
    simp

theorem card_box {σ : Type} [Fintype σ] (w : σ → ℕ) :
    (box w).card = ∏ i, w i := by
  unfold box
  rw [card_image_of_injective,card_univ,Fintype.card_pi]
  · simp
  · intro f g h
    funext i; apply Fin.ext
    simpa using congrArg (fun a : σ →₀ ℕ => a i) h

def rectWidth (U : Fin 2 → ℕ) (k r : ℕ) : Vars k → ℕ
  | .inl (.inl i) => U i * (r+1)
  | _ => r+1

def rect (U : Fin 2 → ℕ) (k r : ℕ) := box (rectWidth U k r)
abbrev Rect (U : Fin 2 → ℕ) (k r : ℕ) := ↥(rect U k r)

theorem mem_rect {a : Vars k →₀ ℕ} :
    a ∈ rect U k r ↔ (∀ i, a (x i) < U i * (r+1)) ∧
      (∀ i, a (y i) ≤ r) ∧ a theta ≤ r ∧ (∀ i, a (digit i) ≤ r) := by
  rw [rect,mem_box]
  constructor
  · intro h
    exact ⟨fun i => h (x i), fun i => Nat.le_of_lt_succ (h (y i)),
      Nat.le_of_lt_succ (h theta), fun i => Nat.le_of_lt_succ (h (digit i))⟩
  · rintro ⟨hx,hy,hθ,hd⟩ ((i|i)|(_|i))
    · exact hx i
    · exact Nat.lt_succ_of_le (hy i)
    · exact Nat.lt_succ_of_le hθ
    · exact Nat.lt_succ_of_le (hd i)

theorem card_rect (U : Fin 2 → ℕ) (k r : ℕ) :
    Fintype.card (Rect U k r) = Fintype.card (Dir U k r) := by
  rw [card_dir,Fintype.card_coe,rect,card_box]
  simp [Fintype.prod_sum_type,rectWidth,Fin.prod_univ_two,
    pow_add]
  ring

def rectPoly (a : Rect U k r) : MvPolynomial (Vars k) R := monomial a.val 1

theorem map_rectPoly (f : R →+* S) (a : Rect U k r) :
    MvPolynomial.map f (rectPoly a) = rectPoly a := by
  simp [rectPoly]

abbrev Probe (l : Fin 2 → ℕ) (η : ℝ) (k B C₀ T : ℕ) :=
  ↥(support₁ l η k B C₀ T) ⊕ ↥(support₂ l η k B C₀ T)

def probe₁ (u : Probe l η k B C₀ T) : MvPolynomial (Vars k) R :=
  Sum.elim (fun i => monomial i.val 1) (fun _ => 0) u

def probe₂ (J : ℕ) (u : Probe l η k B C₀ T) : MvPolynomial (Vars k) R :=
  Sum.elim (fun _ => 0) (fun i =>
    digitPoly R theta digit ^ (B*(T-2*J)) * monomial i.val 1) u

theorem map_probe₁ (f : R →+* S) (u : Probe l η k B C₀ T) :
    MvPolynomial.map f (probe₁ u) = probe₁ u := by
  cases u <;> simp [probe₁]

theorem map_probe₂ (f : R →+* S) (u : Probe l η k B C₀ T) :
    MvPolynomial.map f (probe₂ J u) = probe₂ J u := by
  cases u <;> simp [probe₂,digitPoly]

theorem translate_probe₁ (z : Vars k → R) (h : Vars k →₀ ℕ)
    (u : Probe l η k B C₀ T) :
    (translate z (probe₁ u)).coeff h =
    firstProbe (support₁ l η k B C₀ T) (support₂ l η k B C₀ T) z h u := by
  cases u <;> simp [probe₁,firstProbe]

theorem translate_probe₂ (z : Vars k → R) (h : Vars k →₀ ℕ)
    (u : Probe l η k B C₀ T) :
    (translate z (probe₂ J u)).coeff h =
    secondProbe (support₁ l η k B C₀ T) (support₂ l η k B C₀ T)
      (digitPoly R theta digit ^ (B*(T-2*J))) z h u := by
  cases u <;> simp [probe₂,secondProbe]

end Singmaster.Growing.Roots
