import Singmaster.SharpConditional

set_option autoImplicit false
namespace Singmaster

private theorem choose_seven_or_larger {n k : ℕ} (hk : 7 ≤ k) (hn : 2*k ≤ n) :
    3003 < n.choose k := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact lt_of_lt_of_le (by decide : 3003 < Nat.choose 14 7)
      (Nat.choose_le_choose 7 (by omega))
  | succ k _ ih =>
    exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem avoid_between {n t k : ℕ} (v : ℕ) (h : v.choose k < t)
    (h' : t < (v+1).choose k) : n.choose k ≠ t := by
  rcases le_or_gt n v with hn | hn
  · exact ne_of_lt ((Nat.choose_le_choose _ hn).trans_lt h)
  · exact ne_of_gt (h'.trans_le (Nat.choose_le_choose _ hn))

theorem solutions_eq_N {t : ℕ} (ht : 2 ≤ t) : (solutions t).ncard = N t := by
  have he : (reps t : Set (ℕ × ℕ)) = solutions t := by
    ext u
    rw [Finset.mem_coe,mem_reps ht]
    exact ⟨fun hu => ⟨(pos_lt_of_choose_eq ht hu).1,
       (pos_lt_of_choose_eq ht hu).2,hu⟩,fun hu => hu.2.2⟩
  rw [← he,Set.ncard_coe_finset]; rfl

/-- The eight witnesses in the classical example exhaust the full rows. -/
theorem exactly_eight : (solutions 3003).ncard = 8 ∧ N 3003 = 8 := by
  let S : Finset ℕ := {1,2,5,6}
  have hS : (↑S : Set ℕ).ncard = 4 := by rw [Set.ncard_coe_finset]; decide
  have hhalf : (half 3003).ncard ≤ 4 := by
    rw [← hS]
    apply Set.ncard_le_ncard_of_injOn Prod.snd _ (column_inj 3003) (Finset.finite_toSet _)
    rintro ⟨a,k⟩ ⟨hk,ha,he⟩
    change 1 ≤ k at hk
    change 2*k ≤ a at ha
    change a.choose k = 3003 at he
    change k ∈ S
    have hk7 : k < 7 := by
      by_contra! h
      exact (choose_seven_or_larger h ha).ne he.symm
    have hk3 : k ≠ 3 := by
      rintro rfl
      exact avoid_between 27 (by decide) (by decide) he
    have hk4 : k ≠ 4 := by
      rintro rfl
      exact avoid_between 17 (by decide) (by decide) he
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hm := (solutions_finite_bound 3003).2
  rw [solutions_eq_N (by decide : 2 ≤ 3003)] at hm ⊢
  have h := eight_le_N_3003
  constructor <;> omega

end Singmaster
