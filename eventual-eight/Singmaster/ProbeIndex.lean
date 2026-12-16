import Singmaster.ProbeCoords

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes

abbrev Idx (k r : ℕ) := Vars k → Fin (r+1)

def multi {k r : ℕ} (i : Idx k r) : Vars k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v).val

@[simp] theorem multi_apply {k r : ℕ} (i : Idx k r) (v : Vars k) :
    multi i v = (i v).val := by simp [multi]

theorem multi_injective {k r : ℕ} : Function.Injective (@multi k r) := by
  intro i j h
  funext v
  apply Fin.ext
  simpa using congrArg (fun m : Vars k →₀ ℕ => m v) h

theorem card_vars (k : ℕ) : Fintype.card (Vars k) = data k+5 := by simp; omega

theorem multi_degree_le {k r : ℕ} (i : Idx k r) :
    (multi i).degree ≤ (data k+5)*r := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _v : Vars k, r := Finset.sum_le_sum fun v _ => by
      simpa using (i v).isLt
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_vars, nsmul_eq_mul]; rfl

theorem card_idx (k r : ℕ) : Fintype.card (Idx k r) = (r+1)^(data k+5) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_vars]

abbrev Labels (U : Fin 2 → ℕ) := (i : Fin 2) → Fin (U i)

theorem card_labels (U : Fin 2 → ℕ) : Fintype.card (Labels U) = U 0 * U 1 := by
  simp [Fintype.card_pi, Fin.prod_univ_two]

abbrev Dir (U : Fin 2 → ℕ) (k r : ℕ) := Labels U × Idx k r

theorem card_dir (U : Fin 2 → ℕ) (k r : ℕ) :
    Fintype.card (Dir U k r) = U 0 * U 1 * (r+1)^(data k+5) := by
  rw [Fintype.card_prod, card_labels, card_idx]

theorem labels_add_injective {R : Type*} [CommRing R] [CharZero R]
    {U : Fin 2 → ℕ} (a : Fin 2 → R) :
    Function.Injective (fun u : Labels U => fun i => a i + ((u i).val : R)) := by
  intro u v h
  funext i
  apply Fin.ext
  exact Nat.cast_injective (R := R) (add_left_cancel (congrFun h i))

theorem labels_add_injective_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    {U : Fin 2 → ℕ} (hU : ∀ i, U i ≤ p) (a : Fin 2 → R) :
    Function.Injective (fun u : Labels U => fun i => a i + ((u i).val : R)) := by
  intro u v h
  funext i
  apply Fin.ext
  have hmod := (CharP.cast_eq_iff_mod_eq R p).mp (add_left_cancel (congrFun h i))
  rwa [Nat.mod_eq_of_lt ((u i).isLt.trans_le (hU i)),
    Nat.mod_eq_of_lt ((v i).isLt.trans_le (hU i))] at hmod

end Singmaster.Probes
