import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Transport.Match

/-!
# Repeating and gluing formal interface lists

The indices, rather than (possibly colliding) specialized mask values,
are the symbols being matched. Along a chain we may use the product of
the layer lengths, not a product over all the parallel edges. This extends
the equal-fiber lemmas of ABC/Transport/EvenFibers (d8a83e95f278) to
non-uniform lists having the same empirical distribution.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open OAI.NumberTheory.ABC.Transport

variable {ι κ α τ : Type}

def SameLaw (x : ι → α) (y : κ → α) : Prop :=
  ∀ a, Nat.card {i // x i = a} * Nat.card κ = Nat.card {j // y j = a} * Nat.card ι

theorem fiber_card [Fintype ι] [Fintype κ] {f : ι → κ} (hf : EvenFibers f)
    (p : κ → Prop) :
    Nat.card {i // p (f i)} = Nat.card {j // p j} * (Fintype.card ι / Fintype.card κ) := by
  obtain ⟨e,he⟩ := hf.exists_prod
  let e' := e.subtypeEquiv (p:=fun i => p (f i)) (q:=fun j => p j.1)
    (by intro j; simp only [he])
  rw [Nat.card_congr (e'.trans (Equiv.prodSubtypeFstEquivSubtypeProd (p:=p))),
    Nat.card_prod,Nat.card_fin]

theorem card_exists_le [Fintype ι] [Finite κ] (p : ι → κ → Prop) :
    Nat.card {j // ∃ i, p i j} ≤ ∑ i, Nat.card {j // p i j} := by
  let f : (Σ i, {j // p i j}) → {j // ∃ i, p i j} :=
    fun x => ⟨x.2.val, x.1, x.2.property⟩
  rw [← Nat.card_sigma]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨j,i,hi⟩
  exact ⟨⟨i,j,hi⟩,rfl⟩

theorem card_aligned [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [Fintype τ] {x : ι → α} {y : κ → α} (h : SameLaw x y)
    {f : τ → ι} {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) (a : α) :
    Nat.card {t // x (f t) = a} = Nat.card {t // y (g t) = a} := by
  rw [fiber_card hf (fun i => x i = a),fiber_card hg (fun j => y j = a)]
  let A := Fintype.card ι
  let B := Fintype.card κ
  let T := Fintype.card τ
  let I := Nat.card {i // x i = a}
  let J := Nat.card {j // y j = a}
  have hs : I * B = J * A := by simpa [A,B,I,J,Nat.card_eq_fintype_card] using h a
  have h₁ : (T/A)*A = T := Nat.div_mul_cancel hf.dvd
  have h₂ : (T/B)*B = T := Nat.div_mul_cancel hg.dvd
  have hAB : 0 < A*B := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_left hAB
  change A*B*(I*(T/A)) = A*B*(J*(T/B))
  calc
    _ = I * B * ((T / A) * A) := by ac_rfl
    _ = J * A * ((T / B) * B) := by rw [hs,h₁,h₂]
    _ = _ := by ac_rfl

/-- A gluing permutation using only the formal symbols, valid under every
simultaneous specialization of the two lists. -/
theorem SameLaw.perm [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [Fintype τ] {x : ι → α} {y : κ → α} (h : SameLaw x y)
    {f : τ → ι} {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm τ, ∀ t, x (f t) = y (g (e t)) := by
  classical
  let E (a : α) : {t // x (f t) = a} ≃ {t // y (g t) = a} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card_aligned h hf hg a)
  let e := (Equiv.sigmaFiberEquiv (x ∘ f)).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (y ∘ g)))
  exact ⟨e,fun t => (E _ ⟨t,rfl⟩).property.symm⟩

theorem SameLaw.repeated [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [Fintype τ] {x : ι → α} {y : κ → α} (h : SameLaw x y)
    (hι : Fintype.card ι ∣ Fintype.card τ) (hκ : Fintype.card κ ∣ Fintype.card τ) :
    ∃ (f : τ → ι) (g : τ → κ), EvenFibers f ∧ EvenFibers g ∧ ∀ t, x (f t) = y (g t) := by
  obtain ⟨f,hf⟩ := EvenFibers.exists_of_dvd hι
  obtain ⟨g,hg⟩ := EvenFibers.exists_of_dvd hκ
  obtain ⟨e,he⟩ := h.perm hf hg
  exact ⟨f,g ∘ e,hf,hg.comp (EvenFibers.equiv _),he⟩

theorem SameLaw.of_even [Fintype ι] [Fintype κ] [Fintype α]
    {x : ι → α} {y : κ → α} (hx : EvenFibers x) (hy : EvenFibers y) :
    SameLaw x y := by
  intro a
  rw [Nat.card_eq_fintype_card (α:=κ),Nat.card_eq_fintype_card (α:=ι),
    ← hy.card_mul a, ← hx.card_mul a]
  ac_rfl

/-- The product length provides simultaneous uniform repetition maps. -/
theorem uniform_layers {D : ι → Type} [Fintype ι] [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] :
    let n := ∏ i, Fintype.card (D i)
    0 < n ∧ ∃ f : ∀ i, Fin n → D i, ∀ i, EvenFibers (f i) := by
  dsimp only
  refine ⟨Finset.prod_pos (fun _ _ => Fintype.card_pos),?_⟩
  have h (i : ι) : ∃ f : Fin (∏ i, Fintype.card (D i)) → D i, EvenFibers f := by
    apply EvenFibers.exists_of_dvd
    rw [Fintype.card_fin]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose f hf using h
  exact ⟨f,hf⟩

/-- Number of points in two boundary strips, including overlapping strips
and empty strips. -/
theorem fin_boundary (n m : ℕ) :
    Nat.card {j : Fin n // j.val < m ∨ n ≤ j.val+m} ≤ 2*m := by
  let f : {j : Fin n // j.val < m ∨ n ≤ j.val+m} → Bool × Fin m :=
    fun j => if h : j.val.val < m then (true,⟨j.val.val,h⟩)
      else (false,⟨n-1-j.val.val,by have := j.property; have := j.val.isLt; omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨j,hj⟩ ⟨k,hk⟩ he
    apply Subtype.ext; apply Fin.ext
    change j.val = k.val
    simp only [f] at he
    split_ifs at he <;> simp [Fin.ext_iff] at he <;> omega
  simpa [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- Pull a relative-count estimate backwards along a uniform map. -/
theorem even_pull [Fintype ι] [Fintype κ] {f : ι → κ} (hf : EvenFibers f)
    {p : κ → Prop} {a b : ℕ} (h : a * Nat.card {j // p j} ≤ b * Fintype.card κ) :
    a * Nat.card {i // p (f i)} ≤ b * Fintype.card ι := by
  rw [fiber_card hf,← mul_assoc]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [mul_assoc,Nat.mul_div_cancel' hf.dvd]

end Singmaster.Growing.Transport
