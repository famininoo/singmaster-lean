import Growing07.Transport.BoundedWords

/-!
# Graded coefficient estimates

The expansion and repair stages both need bounds for translating a
polynomial and for *changes* under a small translation. Every bound here
is quantitative, over the integers, and permits a zero perturbation.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {s T K : ℕ}

private def absHom : ℤ →* ℕ where
  toFun := Int.natAbs
  map_one' := rfl
  map_mul' := Int.natAbs_mul

theorem evalPower_bound {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ T) (m : σ →₀ ℕ) :
    (evalPower u m).natAbs ≤ T^m.degree := by
  change absHom _ ≤ _
  rw [evalPower,Finsupp.prod,map_prod,Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  change (u i ^ m i).natAbs ≤ _
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_left (hu i) _

theorem evalPower_increment {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ K)
    (hK : K ≤ T) (m : σ →₀ ℕ) :
    (evalPower u m - evalPower 0 m).natAbs ≤ K*T^(m.degree-1) := by
  by_cases h : m.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h]
    simp [evalPower]
  have h₀ := evalPower_bound (u:=0) (T:=0) (σ:=σ) (by simp) m
  rw [zero_pow h] at h₀
  rw [Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h₀),sub_zero]
  exact (evalPower_bound hu _).trans ((mul_pow_sub_one h K).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)))

/-- Uniform number of terms times a uniform binomial majorant. -/
def mult (σ : Type*) [Fintype σ] (s : ℕ) := Fintype.card (Index σ s) * 2^s

def PolySmall (s T K : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  ∀ a : Index σ s, (p.coeff a.val).natAbs ≤ K * T^(s-a.val.degree-1)

variable [Fintype σ] [NeZero s] {p : MvPolynomial σ ℤ}

omit [Fintype σ] [NeZero s] in
theorem choose_bound (b a : Index σ s) : b.val.choose a.val ≤ 2^s :=
  (Finsupp.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (b.le.trans (Nat.sub_le ..)))

omit [NeZero s] in
theorem sum_bound {f : Index σ s → ℤ} {A : ℕ}
    (hf : ∀ b, (f b).natAbs ≤ 2^s*A) :
    (∑ b, f b).natAbs ≤ mult σ s * A := by
  apply (Int.natAbs_sum_le ..).trans
  simpa [mult,mul_assoc] using
    Finset.sum_le_sum (s:=Finset.univ) (f:=fun b => (f b).natAbs)
      (g:=fun _ => 2^s*A) (fun b _ => hf b)

theorem PolySmall.translated (h : PolySmall s T K p) (hp : p.totalDegree < s)
    {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ T) :
    PolySmall s T (mult σ s*K) (translate u p) := by
  intro a
  rw [coeff_translate_sum hp _ a, mul_assoc]
  apply sum_bound
  intro b
  by_cases hab : a.val ≤ b.val
  · have hw : 0 < s-b.val.degree := step_pos (Sum.inr b : Root σ s)
    have hd : s-a.val.degree-1 = (s-b.val.degree-1)+(b.val-a.val).degree := by
      rw [deg_decomp hab]; omega
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hd,pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (choose_bound ..) (h b))
      (evalPower_bound hu _)).trans (by rw [mul_assoc, mul_assoc K])
  · simp [Finsupp.choose_eq_zero_iff.mpr hab]

omit [NeZero s] in
theorem small_variation (hp : p.totalDegree < s)
    (h : ∀ a : Index σ s, (p.coeff a.val).natAbs ≤ T^(s-a.val.degree))
    {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ K) (hK : K ≤ T) :
    PolySmall s T (mult σ s*K) (translate u p - p) := by
  intro a
  rw [coeff_sub_apply]
  have h₀ := coeff_translate_sum hp 0 a
  rw [translate_zero,AlgHom.id_apply] at h₀
  rw [coeff_translate_sum hp _ a]
  conv_lhs => arg 1; rhs; rw [h₀]
  rw [← Finset.sum_sub_distrib,mul_assoc]
  apply sum_bound
  intro b
  rw [← mul_sub]
  by_cases hab : a.val ≤ b.val
  · by_cases hm : (b.val-a.val).degree = 0
    · rw [(Finsupp.degree_eq_zero_iff _).mp hm]
      simp [evalPower]
    have hd : s-a.val.degree-1 = (s-b.val.degree)+((b.val-a.val).degree-1) := by
      rw [deg_decomp hab]; omega
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hd,pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (choose_bound ..) (h b))
      (evalPower_increment hu hK _)).trans (by exact le_of_eq (by ac_rfl))
  · simp [Finsupp.choose_eq_zero_iff.mpr hab]

/-- Coordinatewise distance on the scale of the box. -/
def Near (T K : ℕ) (g h : G σ s ℤ) : Prop :=
  ∀ r, (entry g r - entry h r).natAbs ≤ K * T^(step r-1)

variable {g h x : G σ s ℤ}

omit [Fintype σ] [NeZero s] in
theorem Near.mono {T' K' : ℕ} (hn : Near T K g h) (hT : T ≤ T') (hK : K ≤ K') :
    Near T' K' g h := fun r =>
  (hn r).trans (Nat.mul_le_mul hK (Nat.pow_le_pow_left hT _))

omit [Fintype σ] [NeZero s] in
theorem Near.symm (hn : Near T K g h) : Near T K h g := by
  intro r
  rw [← neg_sub,Int.natAbs_neg]
  exact hn r

omit [Fintype σ] [NeZero s] in
theorem Near.trans {K' : ℕ} (h₁ : Near T K g h) (h₂ : Near T K' h x) :
    Near T (K+K') g x := by
  intro r
  rw [add_mul, ← sub_add_sub_cancel (entry g r) (entry h r) (entry x r)]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h₁ r) (h₂ r))

omit [Fintype σ] [NeZero s] in
theorem Near.u (hn : Near T K g h) (i : σ) : (g.u i - h.u i).natAbs ≤ K := by
  simpa [step] using hn (.inl i)

omit [Fintype σ] [NeZero s] in
theorem Near.poly (hn : Near T K g h) : PolySmall s T K (g.poly - h.poly) := by
  intro a
  rw [coeff_sub_apply]
  exact hn (.inr a)

omit [Fintype σ] in
theorem Bounded.near (hb : Bounded K g) (hK : K ≤ T) : Near T K g 1 := by
  intro r
  rw [entry_one,sub_zero]
  exact (hb r).trans ((mul_pow_sub_one (step_pos r).ne' _).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)))

omit [Fintype σ] in
theorem Near.bounded (hn : Near T K g 1) (hK : T ≤ K) : Bounded K g := by
  intro r
  have h := hn r
  rw [entry_one,sub_zero] at h
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)).trans
    (mul_pow_sub_one (step_pos r).ne' _).le)

omit [Fintype σ] in
theorem Near.one_poly (hn : Near T K g 1) : PolySmall s T K g.poly := by
  simpa using hn.poly

omit [Fintype σ] in
theorem Near.one_u (hn : Near T K g 1) (i : σ) : (g.u i).natAbs ≤ K := by
  simpa using hn.u i

def gain (σ : Type*) [Fintype σ] (s : ℕ) := mult σ s + 1

omit [NeZero s] in
theorem gain_ge (σ : Type*) [Fintype σ] (s K : ℕ) : K ≤ gain σ s * K :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Right multiplication by an ordinary mask preserves small distances. -/
theorem Near.mul_right (hn : Near T K g h) (hx : Bounded T x) :
    Near T (gain σ s*K) (g*x) (h*x) := by
  intro r
  cases r with
  | inl i =>
    simpa [step] using (hn.u i).trans (gain_ge σ s K)
  | inr a =>
    have ht := hn.poly.translated
      ((totalDegree_sub ..).trans_lt (max_lt g.degree_lt h.degree_lt)) hx.u a
    rw [map_sub,coeff_sub_apply] at ht
    simp only [entry_inr,mul_poly,coeff_add_apply,add_sub_add_right_eq_sub,step]
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

/-- How far a right multiplier moves a box element. -/
theorem Near.right_change (hn : Near T K g 1) (hx : Bounded T x) (hK : K ≤ T) :
    Near T (gain σ s*K) (x*g) x := by
  intro r
  cases r with
  | inl i =>
    simpa [step] using (hn.one_u i).trans (gain_ge σ s K)
  | inr a =>
    have hv := small_variation x.degree_lt hx.poly hn.one_u hK a
    rw [coeff_sub_apply] at hv
    simp only [entry_inr,mul_poly,coeff_add_apply,step,gain,add_mul,one_mul]
    rw [add_sub_right_comm]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hv (hn.one_poly a))

theorem Near.conjugate (hn : Near T K g 1) (hx : Bounded T x)
    (hi : Bounded T x⁻¹) (hK : K ≤ T) :
    Near T (gain σ s*(gain σ s*K)) (x*g*x⁻¹) 1 := by
  simpa using (hn.right_change hx hK).mul_right hi

theorem Bounded.mul (hg : Bounded T g) (hh : Bounded T h) :
    Bounded ((gain σ s+1)*T) (g*h) := by
  have hm := ((hg.near le_rfl).mul_right hh)
  rw [one_mul] at hm
  rw [add_mul,one_mul]
  exact (hm.trans (hh.near le_rfl)).bounded (Nat.le_add_left ..)

theorem Bounded.inv (hg : Bounded T g) : Bounded (gain σ s*T) g⁻¹ := by
  have hn : Near T (gain σ s*T) g⁻¹ 1 := by
    intro r
    rw [entry_one,sub_zero]
    cases r with
    | inl i =>
      simpa [step] using (hg.u i).trans (gain_ge σ s T)
    | inr a =>
      rw [entry_inr,inv_poly,coeff_neg_apply,Int.natAbs_neg]
      have ht := (hg.near le_rfl).one_poly.translated g.degree_lt (u := -g.u)
        (by intro i; simpa using hg.u i) a
      exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  exact hn.bounded (gain_ge ..)

end Singmaster.Growing.Transport
