import Singmaster.Core

/-!
# A power-scale bridge for the two regions

There are no logarithms in the reduction. The hypotheses are stated separately:
one outer exclusion for growing columns and an interior bound for each fixed
power of the column. Neither hypothesis is postulated as an axiom.
-/

set_option autoImplicit false
namespace Singmaster

def inside (t d : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | x.1 ≤ x.2 ^ d}

def outside (t m : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | m + 2 ≤ x.2 ∧ x.2 ^ (m+2) < x.1}

def Conflict (m t : ℕ) (u v : ℕ × ℕ) : Prop :=
  u ∈ half t ∧ v ∈ half t ∧ m + 2 ≤ u.2 ∧ u.2 < v.2 ∧ v.2 ^ (m * v.2) ≤ t

def Outer : Prop :=
  ¬ ∃ (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ), ∀ m, Conflict m (t m) (u m) (v m)

def Interior : Prop :=
  ∀ d : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀, (inside t d).ncard ≤ 2

theorem outer_iff_cutoff : Outer ↔ ∃ m, ∀ t u v, ¬ Conflict m t u v := by
  constructor
  · intro ho
    by_contra! h
    choose t u v hs using h
    exact ho ⟨t,u,v,hs⟩
  · rintro ⟨m,hm⟩ ⟨t,u,v,h⟩
    exact hm (t m) (u m) (v m) (h m)

/-- A large row forces precisely the integer inequality used by the outer input. -/
theorem power_le_choose {a k m : ℕ} (hk : 2 ≤ k) (ha : k ^ (m+2) < a) :
    k ^ (m * k) ≤ a.choose k := by
  have hp : 0 < k := by omega
  have hk' : k ≤ k ^ (m+1) := by
    simpa using Nat.pow_le_pow_right hp (show 1 ≤ m+1 by omega)
  have h2 := Nat.mul_le_mul_left (k^(m+1)) hk
  have hsub : k^(m+1) ≤ a+1-k := by
    rw [show m+2 = (m+1)+1 by omega, Nat.pow_succ] at ha
    omega
  apply Nat.le_of_mul_le_mul_left (c := k ^ k) _ (Nat.pow_pos hp)
  calc
    k ^ k * k ^ (m * k) = (k ^ (m + 1)) ^ k := by
      rw [← Nat.pow_add, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm k]
    _ ≤ (a+1-k)^k := Nat.pow_le_pow_left hsub k
    _ ≤ a.descFactorial k := Nat.pow_sub_le_descFactorial a k
    _ = k.factorial * a.choose k := Nat.descFactorial_eq_factorial_mul_choose a k
    _ ≤ k ^ k * a.choose k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)

theorem outside_unique {m : ℕ} (hm : ∀ t u v, ¬ Conflict m t u v) (t : ℕ) :
    (outside t m).ncard ≤ 1 := by
  have hf := (half_finite_bound t).1.subset
    (show outside t m ⊆ half t from fun _ hx => hx.1)
  apply (Set.ncard_le_one hf).2
  intro u hu v hv
  have absurdPair : ∀ x ∈ outside t m, ∀ y ∈ outside t m, x.2 < y.2 → False := by
    rintro x ⟨hx,hx',_⟩ y ⟨hy,hy',hy''⟩ h
    have ht := power_le_choose (show 2 ≤ y.2 by omega) hy''
    exact hm t x y ⟨hx,hy,hx',h,ht.trans_eq hy.2.2⟩
  rcases lt_trichotomy u.2 v.2 with h | h | h
  · exact (absurdPair u hu v hv h).elim
  · exact column_inj t hu.1 hv.1 h
  · exact (absurdPair v hv u hu h).elim

theorem half_from_regions {m t : ℕ} (hout : (outside t m).ncard ≤ 1)
    (hin : (inside t (m+2)).ncard ≤ 2) : (half t).ncard ≤ m+5 := by
  let low := {x ∈ half t | x.2 < m+2}
  obtain ⟨hlf,hl⟩ := bounded_columns (t := t) (m := m+2)
    (s := low) (fun _ hx => hx.1) (fun _ hx => hx.2)
  have hif := (half_finite_bound t).1.subset
    (show inside t (m+2) ⊆ half t from fun _ hx => hx.1)
  have hof := (half_finite_bound t).1.subset
    (show outside t m ⊆ half t from fun _ hx => hx.1)
  have hcov : half t ⊆ low ∪ inside t (m+2) ∪ outside t m := by
    intro x hx
    by_cases h : x.2 < m+2
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    rcases le_or_gt x.1 (x.2 ^ (m+2)) with hh | hh
    · exact Or.inl (Or.inr ⟨hx,hh⟩)
    · exact Or.inr ⟨hx,le_of_not_gt h,hh⟩
  have h1 := Set.ncard_le_ncard hcov ((hlf.union hif).union hof)
  have h2 := Set.ncard_union_le low (inside t (m+2))
  have h3 := Set.ncard_union_le (low ∪ inside t (m+2)) (outside t m)
  omega

/-- Conditional on precisely the two displayed hypotheses, not a proof of `Statement`. -/
theorem of_regions (ho : Outer) (hi : Interior) : Statement := by
  obtain ⟨m,hm⟩ := outer_iff_cutoff.mp ho
  obtain ⟨t₀,ht₀⟩ := hi (m+2)
  refine ⟨2 * (m+5+t₀), ?_⟩
  intro t _
  obtain ⟨hf,hb⟩ := solutions_finite_bound t
  refine ⟨hf,?_⟩
  by_cases ht : t₀ ≤ t
  · have h := half_from_regions (outside_unique hm t) (ht₀ t ht)
    omega
  · have h := (half_finite_bound t).2
    omega

end Singmaster
