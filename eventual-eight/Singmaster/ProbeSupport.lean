import Singmaster.ProbeBudget

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open scoped BigOperators

def supportRadius (j c T : ℕ) : ℕ := 2*10*(j+c+1)*T

def supportScale {k : ℕ} (l : Fin 2 → ℕ) : Vars k → ℕ
  | .inl (.inl i) => l i
  | .inl (.inr _) => 1
  | .inr none => k
  | .inr (some _) => 1

def supportWidth (l : Fin 2 → ℕ) (k j c T : ℕ) (r : Vars k) : ℕ :=
  supportRadius j c T * supportScale l r

private def supportBox (l : Fin 2 → ℕ) (k j c T : ℕ) : Finset (Vars k →₀ ℕ) :=
  Finset.univ.image (fun f : (r : Vars k) → Fin (supportWidth l k j c T r + 1) =>
    Finsupp.equivFunOnFinite.symm fun r => (f r).val)

private theorem mem_supportBox {l : Fin 2 → ℕ} {k j c T : ℕ} {a : Vars k →₀ ℕ} :
    a ∈ supportBox l k j c T ↔ ∀ r, a r ≤ supportWidth l k j c T r := by
  classical
  rw [supportBox, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩ r
    simpa using (f r).isLt
  · intro h
    refine ⟨fun r => ⟨a r, Nat.lt_succ_of_le (h r)⟩, Finset.mem_univ _, ?_⟩
    ext r
    simp

def support₁ (l : Fin 2 → ℕ) (η : ℝ) (k j c T : ℕ) : Finset (Vars k →₀ ℕ) := by
  classical
  exact (supportBox l k j c T).filter fun a =>
    ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₁ l k j c T i

def support₂ (l : Fin 2 → ℕ) (η : ℝ) (k j c T : ℕ) : Finset (Vars k →₀ ℕ) := by
  classical
  exact (supportBox l k j c T).filter fun a =>
    ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₂ l k j c T i

private def coordinateTest {k : ℕ} : Vars k → Test
  | .inl i => some (.inl i)
  | .inr none => some (.inr false)
  | .inr (some _) => some (.inr true)

private theorem coordinateTest_spec {l : Fin 2 → ℕ} {η : ℝ} {k : ℕ} (r : Vars k) :
    coordinateTest r ≠ none ∧
    unitCost l k (coordinateTest r) = (supportScale l r : ℝ) ∧
    tgt l η k (coordinateTest r) r = 1 ∧ ∀ u, 0 ≤ tgt l η k (coordinateTest r) u := by
  rcases r with (i|(_|r))
  · rcases i with i|i <;> simp [coordinateTest, unitCost, supportScale, tgt]
    all_goals constructor <;> split <;> norm_num
  · simp [coordinateTest, unitCost, supportScale, tgt, theta]
    intro u; split <;> norm_num
  · simp [coordinateTest, unitCost, supportScale, tgt]
    intro u; rcases u with _|(_|u) <;> simp

private theorem mem_supportBox_of_bounds {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ}
    {a : Vars k →₀ ℕ}
    (h : ∀ i ≠ none, Finsupp.weight (tgt l η k i) a ≤ allow₂ l k j c T i) :
    a ∈ supportBox l k j c T := by
  apply mem_supportBox.mpr
  intro r
  obtain ⟨hne, hcost, hself, hn⟩ := coordinateTest_spec (l:=l) (η:=η) r
  have hs : (a r : ℝ) ≤ Finsupp.weight (tgt l η k (coordinateTest r)) a := by
    rw [Finsupp.weight_eq_sum]
    have h' := Finset.single_le_sum (s := (Finset.univ : Finset (Vars k)))
      (f := fun u => a u • tgt l η k (coordinateTest r) u)
      (fun u _ => nsmul_nonneg (hn u) _) (Finset.mem_univ r)
    simpa [hself, nsmul_eq_mul] using h'
  have hc : allow₂ l k j c T (coordinateTest r) = (supportWidth l k j c T r : ℝ) := by
    simp [allow₂, broad, budget, supportWidth, supportRadius, hcost]
    ring
  have hb := hs.trans (h _ hne)
  rw [hc] at hb
  exact_mod_cast hb

theorem mem_support₁ {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ} {a : Vars k →₀ ℕ} :
    a ∈ support₁ l η k j c T ↔ ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₁ l k j c T i := by
  classical
  rw [support₁, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨mem_supportBox_of_bounds (η:=η) (fun i hi => ?_), h⟩⟩
  simpa [allow₁, allow₂, hi] using h i

theorem mem_support₂ {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ} {a : Vars k →₀ ℕ} :
    a ∈ support₂ l η k j c T ↔ ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₂ l k j c T i := by
  classical
  rw [support₂, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_supportBox_of_bounds (fun i _ => h i), h⟩⟩

private theorem card_supportBox_le {l : Fin 2 → ℕ} {k j c T : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) :
    (supportBox l k j c T).card ≤ (supportRadius j c T + 1)^(data k+5)*k*l 0*l 1 := by
  classical
  let B := supportRadius j c T
  have hb : (supportBox l k j c T).card ≤ ∏ r : Vars k, (supportWidth l k j c T r + 1) := by
    unfold supportBox
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_fin]
  refine hb.trans ?_
  have hscale (r : Vars k) : 1 ≤ supportScale l r := by
    rcases r with ((i|i)|(_|i))
    · exact hl i
    · exact le_rfl
    · exact hk
    · exact le_rfl
  calc
    _ ≤ ∏ r : Vars k, (B + 1) * supportScale l r := by
      apply Finset.prod_le_prod
      intro r _
      change B * supportScale l r + 1 ≤ _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (hscale r) _
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [Fintype.prod_sum_type, Fintype.prod_option, supportScale, Fin.prod_univ_two,
        Fintype.card_sum, Fintype.card_option, B]
      ring

theorem card_support₁_le {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) :
    (support₁ l η k j c T).card ≤ (supportRadius j c T + 1)^(data k+5)*k*l 0*l 1 := by
  classical
  unfold support₁
  exact (Finset.card_filter_le _ _).trans (card_supportBox_le hl hk)

theorem card_support₂_le {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) :
    (support₂ l η k j c T).card ≤ (supportRadius j c T + 1)^(data k+5)*k*l 0*l 1 := by
  classical
  unfold support₂
  exact (Finset.card_filter_le _ _).trans (card_supportBox_le hl hk)

end Singmaster.Probes
