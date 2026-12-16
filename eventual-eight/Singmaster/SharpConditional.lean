import Singmaster.Roots.Fixed
import Singmaster.LeftHalf

set_option autoImplicit false

namespace Singmaster

/-- The nontrivial left-half points outside the published interior region. -/
def outerRange (t : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | 2 ≤ x.2 ∧ x ∉ innerRange t}

/-- The sole fixed-column input: for each pair of distinct fixed nontrivial
columns the common values are eventually absent. This is the part supplied
on paper by Beukers–Shorey–Tijdeman and Siegel; it is a hypothesis here. -/
def FixedPairFinite : Prop :=
  ∀ d k : ℕ, 2 ≤ d → d < k →
    ∃ T : ℕ, ∀ t ≥ T, ∀ u v : ℕ × ℕ, u ∈ half t → v ∈ half t →
      u.2 = d → v.2 = k → False

/-- An eventually large outer point is beyond every fixed power of its
column. The bound also holds when its column remains bounded. -/
theorem outerRange_power {m : ℕ} :
    ∃ T : ℕ, ∀ t ≥ T, ∀ x ∈ outerRange t, x.2 ^ (m * x.2) ≤ t := by
  let d := m+2
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp ((d:ℝ)^7+1))
  refine ⟨B^(d*B)+1, ?_⟩
  intro t ht x hx
  obtain ⟨hh,hx₂,hout⟩ := hx
  have hb : 0 < B := by
    exact_mod_cast (Real.exp_pos _ |>.trans hB)
  have hrow : x.2 ^ d < x.1 := by
    by_contra! hpow
    have hkB : B < x.2 := by
      by_contra! h
      have hub : t ≤ B^(d*B) := by
        calc
          t = x.1.choose x.2 := hh.2.2.symm
          _ ≤ x.1 ^ x.2 := Nat.choose_le_pow _ _
          _ ≤ (B^d)^x.2 := Nat.pow_le_pow_left
            (hpow.trans (Nat.pow_le_pow_left h _)) _
          _ ≤ (B^d)^B := Nat.pow_le_pow_right (Nat.pow_pos hb) h
          _ = _ := (Nat.pow_mul B d B).symm
      omega
    have hle : Real.exp ((d:ℝ)^7+1) ≤ (x.2:ℝ) :=
      hB.le.trans (Nat.cast_le.mpr hkB.le)
    have hg : (d:ℝ)^7+1 ≤ Real.log (x.2:ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
    exact hout ⟨hh,log_power_range hh.1 hh.2.1 hpow hg⟩
  exact (power_le_choose hx₂ hrow).trans_eq hh.2.2

private theorem fixed_cutoff {d : ℕ} (h : ¬ Nonempty (Roots.FixedSequence d)) :
    ∃ M : ℕ, ∀ t a b k : ℕ, ¬ (2*d ≤ a ∧ 2*k ≤ b ∧ d < k ∧
      a.choose d = t ∧ b.choose k = t ∧ M+2 ≤ k ∧ k^(M*k) ≤ t) := by
  by_contra! hh
  choose t a b k hs using hh
  exact h ⟨⟨t,a,b,k,hs⟩⟩

/-- The double-growing, fixed-growing and fixed-fixed cases jointly leave
at most one nontrivial outer point for all sufficiently large values. -/
theorem eventual_outer_one (hG : Outer)
    (hF : ∀ d : ℕ, 2 ≤ d → ¬ Nonempty (Roots.FixedSequence d))
    (hBST : FixedPairFinite) :
    ∃ T : ℕ, ∀ t ≥ T, (outerRange t).ncard ≤ 1 := by
  classical
  obtain ⟨m,hm⟩ := outer_iff_cutoff.mp hG
  have hfix (d : ℕ) : ∃ M : ℕ, ∀ t a b k : ℕ, ¬ (2 ≤ d ∧
      2*d ≤ a ∧ 2*k ≤ b ∧ d < k ∧
      a.choose d = t ∧ b.choose k = t ∧ M+2 ≤ k ∧ k^(M*k) ≤ t) := by
    by_cases hd : 2 ≤ d
    · obtain ⟨M,hM⟩ := fixed_cutoff (hF d hd)
      exact ⟨M,fun t a b k hc => hM t a b k hc.2⟩
    · exact ⟨0,fun _ _ _ _ hc => hd hc.1⟩
  choose cutoff hcut using hfix
  let R := max (m+2) ((Finset.range (m+2)).sup (fun d => cutoff d+2))
  have hmR : m ≤ R := (Nat.le_add_right _ _).trans (le_max_left _ _)
  have hqR {d : ℕ} (hd : d < m+2) : cutoff d+2 ≤ R :=
    (Finset.le_sup (f := fun d => cutoff d+2) (Finset.mem_range.mpr hd)).trans (le_max_right _ _)
  have hpair (w : ℕ × ℕ) : ∃ T : ℕ, ∀ t ≥ T, ∀ u v : ℕ × ℕ, u ∈ half t → v ∈ half t →
      2 ≤ w.1 → w.1 < w.2 → u.2 = w.1 → v.2 = w.2 → False := by
    by_cases h : 2 ≤ w.1 ∧ w.1 < w.2
    · obtain ⟨T,hT⟩ := hBST w.1 w.2 h.1 h.2
      exact ⟨T,fun t ht u v hu hv _ _ => hT t ht u v hu hv⟩
    · exact ⟨0,fun _ _ _ _ _ _ h₁ h₂ _ _ => h ⟨h₁,h₂⟩⟩
  choose pairT hpairT using hpair
  let BS := ((Finset.range R) ×ˢ (Finset.range R)).sup pairT
  obtain ⟨Tp,hTp⟩ := outerRange_power (m:=R)
  refine ⟨max BS Tp, fun t ht => ?_⟩
  have hf : (outerRange t).Finite := (half_finite_bound t).1.subset (fun _ hx => hx.1)
  have noPair {u v : ℕ × ℕ} (hu : u ∈ outerRange t) (hv : v ∈ outerRange t)
      (hlt : u.2 < v.2) : False := by
    have hp := hTp t ((le_max_right _ _).trans ht) v hv
    have hmono {q : ℕ} (hq : q ≤ R) : v.2^(q*v.2) ≤ t :=
      (Nat.pow_le_pow_right (by have := hv.2.1; omega) (Nat.mul_le_mul_right _ hq)).trans hp
    by_cases hg : m+2 ≤ u.2
    · exact hm t u v ⟨hu.1,hv.1,hg,hlt,hmono hmR⟩
    have hg' : u.2 < m+2 := by omega
    by_cases hlarge : R ≤ v.2
    · have hq := hqR hg'
      exact hcut u.2 t u.1 v.1 v.2
        ⟨hu.2.1,hu.1.2.1,hv.1.2.1,hlt,hu.1.2.2,hv.1.2.2,
          hq.trans hlarge,hmono ((Nat.le_add_right _ _).trans hq)⟩
    have hmem : (u.2,v.2) ∈ (Finset.range R) ×ˢ (Finset.range R) := by
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
    have hbs : pairT (u.2,v.2) ≤ BS := Finset.le_sup hmem
    exact hpairT (u.2,v.2) t (hbs.trans ((le_max_left _ _).trans ht)) u v hu.1 hv.1 hu.2.1 hlt rfl rfl
  apply (Set.ncard_le_one hf).mpr
  intro u hu v hv
  rcases lt_trichotomy u.2 v.2 with h | h | h
  · exact (noPair hu hv h).elim
  · exact column_inj t hu.1 hv.1 h
  · exact (noPair hv hu h).elim

/-- Eventually the multiplicity is at most eight, conditional on exactly
the displayed inputs. This does not bound the exceptional finite range. -/
theorem eventual_sharp8_of (hG : Outer)
    (hF : ∀ d : ℕ, 2 ≤ d → ¬ Nonempty (Roots.FixedSequence d))
    (hBST : FixedPairFinite) (hin : PublishedInner) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t ≥ T, (solutions t).ncard ≤ 8 ∧ N t ≤ 8 := by
  obtain ⟨To,hTo⟩ := eventual_outer_one hG hF hBST
  obtain ⟨Ti,hTi⟩ := hin
  refine ⟨max 2 (max To Ti),le_max_left _ _,fun t ht => ?_⟩
  have hT : max To Ti ≤ t := (le_max_right _ _).trans ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  let first : Set (ℕ × ℕ) := {x ∈ half t | x.2 = 1}
  have hfh := (half_finite_bound t).1
  have hfF : first.Finite := hfh.subset (fun _ hx => hx.1)
  have hfI : (innerRange t).Finite := hfh.subset (fun _ hx => hx.1)
  have hfO : (outerRange t).Finite := hfh.subset (fun _ hx => hx.1)
  have hFirst : first.ncard ≤ 1 := (Set.ncard_le_one hfF).mpr
    (fun u hu v hv => column_inj t hu.1 hv.1 (hu.2.trans hv.2.symm))
  have hcov : half t ⊆ (first ∪ innerRange t) ∪ outerRange t := by
    intro x hx
    by_cases h1 : x.2 = 1
    · exact Or.inl (Or.inl ⟨hx,h1⟩)
    by_cases hi : x ∈ innerRange t
    · exact Or.inl (Or.inr hi)
    exact Or.inr ⟨hx,by have := hx.1; omega,hi⟩
  have h₁ := Set.ncard_le_ncard hcov ((hfF.union hfI).union hfO)
  have h₂ := Set.ncard_union_le first (innerRange t)
  have h₃ := Set.ncard_union_le (first ∪ innerRange t) (outerRange t)
  have hI := hTi t ((le_max_right _ _).trans hT)
  have hO := hTo t ((le_max_left _ _).trans hT)
  have hhalf : (half t).ncard ≤ 4 := by omega
  have hsol : (solutions t).ncard ≤ 8 := ((solutions_finite_bound t).2).trans (by omega)
  have he : (reps t : Set (ℕ × ℕ)) = solutions t := by
    ext u
    rw [Finset.mem_coe,mem_reps ht2]
    exact ⟨fun hu => ⟨(pos_lt_of_choose_eq ht2 hu).1,
       (pos_lt_of_choose_eq ht2 hu).2,hu⟩,fun hu => hu.2.2⟩
  exact ⟨hsol,by simpa only [← he,Set.ncard_coe_finset,N] using hsol⟩

/-- The classical eight occurrences of 3003. The lower bound uses
only these witnesses, with no exhaustive search through its whole box. -/
theorem eight_le_N_3003 : 8 ≤ N 3003 := by
  let A : Finset (ℕ × ℕ) :=
    {(3003,1),(3003,3002),(78,2),(78,76),(15,5),(15,10),(14,6),(14,8)}
  have hc : A.card = 8 := by decide
  have h15 : Nat.choose 15 5 = 3003 := by decide
  have h14 : Nat.choose 14 6 = 3003 := by decide
  have h78 : Nat.choose 78 2 = 3003 := by norm_num [Nat.choose_two_right]
  have h1 : Nat.choose 3003 1 = 3003 := Nat.choose_one_right _
  have h15' : Nat.choose 15 10 = 3003 := (Nat.choose_symm (by decide : 5 ≤ 15)).trans h15
  have h14' : Nat.choose 14 8 = 3003 := (Nat.choose_symm (by decide : 6 ≤ 14)).trans h14
  have h78' : Nat.choose 78 76 = 3003 := (Nat.choose_symm (by decide : 2 ≤ 78)).trans h78
  have h1' : Nat.choose 3003 3002 = 3003 := (Nat.choose_symm (by decide : 1 ≤ 3003)).trans h1
  have ht : 2 ≤ (3003:ℕ) := by norm_num
  have hs : A ⊆ reps 3003 := by
    intro x hx
    rw [mem_reps ht]
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1,h1',h78,h78',h15,h15',h14,h14']
  exact hc.symm.trans_le (Finset.card_le_card hs)

end Singmaster

