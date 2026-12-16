import Growing07.Transport.Sizes

/-!
# Bounded prefix paths and conjugated offsets

The prefix extraction below adapts `BoxAux.prefixes` in
`OAI/NumberTheory/ABC/Transport/BoxWord.lean` (d8a83e95f278) to our
divisible graph generators and records the direction and integer shift
of every individual step. All constants are independent of the modulus.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open MvPolynomial Singmaster.Growing.Graph
open scoped Pointwise

variable {σ : Type*} {s L M B K N c₀ C : ℕ} [NeZero s]

theorem bounded_one (M : ℕ) : Bounded M (1 : G σ s ℤ) := by
  intro r; simp [entry_one]

variable [DecidableEq σ]

theorem bounded_line (d : Direction σ s) (t : ℤ) (ht : t.natAbs ≤ M) :
    Bounded M (line d t) := by
  intro r
  cases d with
  | inl i =>
    cases r with
    | inl j => by_cases he : j = i <;> simp [line,step,he,ht]
    | inr a => simp [line]
  | inr a =>
    cases r with
    | inl j => simp [line]
    | inr b =>
      by_cases he : a.val = b.val
      · have h : s-b.val.degree = 1 := by rw [← he]; have := a.property; omega
        simp [line,step,h,he,ht]
      · simp [line,he]

variable [Fintype σ]

theorem bounded_word {g : G σ s ℤ} (h : g ∈ letters σ s L B ^ N) (hb : L*B ≤ M) :
    Bounded ((gain σ s+1)^N*M) g := by
  induction N generalizing g with
  | zero =>
    simp only [pow_zero,Set.mem_one] at h; rw [h]; exact bounded_one _
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨x,hx,_,⟨d,t,ht,rfl⟩,rfl⟩ := h
    rw [pow_succ',mul_assoc]
    apply (ih hx).mul
    apply bounded_line
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact ((Nat.mul_le_mul_left _ ht).trans hb).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))

variable [Nonempty σ]

omit [Fintype σ] in
theorem prefixes {g : G σ s ℤ} (h : g ∈ letters σ s L B ^ N) :
    ∃ F : ℕ → G σ s ℤ, F 0 = 1 ∧ F N = g ∧ (∀ k, F k ∈ letters σ s L B ^ N) ∧
     ∀ k, ∃ d : Direction σ s, ∃ t : ℤ, t.natAbs ≤ B ∧
       F (k+1) = F k * line d ((L:ℤ)*t) := by
  induction N generalizing g with
  | zero =>
    simp only [pow_zero,Set.mem_one] at h
    obtain ⟨i⟩ := ‹Nonempty σ›
    exact ⟨fun _ => 1,rfl,h.symm,fun _ => Set.one_mem_pow one_letters,
      fun _ => ⟨.inl i,0,by simp,by simp⟩⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨F,h₀,hn,hp,hs⟩ := ih hb
    let F' : ℕ → G σ s ℤ
      | 0 => 1
      | k+1 => a*F k
    refine ⟨F',rfl,congrArg (a * ·) hn,?_,?_⟩
    · rintro (_|k)
      · exact Set.one_mem_pow one_letters
      rw [pow_succ']
      exact Set.mul_mem_mul ha (hp _)
    · rintro (_|k)
      · obtain ⟨d,t,ht,he⟩ := ha
        exact ⟨d,t,ht,by simp [F',he,h₀]⟩
      obtain ⟨d,t,ht,he⟩ := hs k
      exact ⟨d,t,ht,by simp [F',he,mul_assoc]⟩

/-- The geometric information needed at every interpolation layer. -/
structure Path (g : G σ s ℤ) (L M N : ℕ) where
  mask : ℕ → G σ s ℤ
  dir : ℕ → Direction σ s
  t : ℕ → ℤ
  start : mask 0 = 1
  finish : mask N = g
  step_eq : ∀ k, mask (k+1) = mask k * line (dir k) (t k)
  step_dvd : ∀ k, (L:ℤ) ∣ t k
  step_bound : ∀ k, (t k).natAbs ≤ M
  integral : ∀ k, mask k ∈ lattice σ s
  prefix_bound : ∀ k, Bounded M (mask k)
  inverse_bound : ∀ k, Bounded M (mask k)⁻¹

omit [Nonempty σ] in
theorem Path.offset {g : G σ s ℤ} (P : Path g L M N) (k : ℕ)
    (d : Direction σ s) (j : ℤ) (hj : j.natAbs ≤ M) :
    Near M (gain σ s*(gain σ s*j.natAbs))
      (P.mask k*line d j*(P.mask k)⁻¹) 1 :=
  ((bounded_line _ _ le_rfl).near hj).conjugate (P.prefix_bound k) (P.inverse_bound k) hj

/-- Uniform path theorem, including L=1 (ordinary) and L=ℓ (repairs). -/
theorem UniformMonomials.paths (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, 0 < A ∧ ∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
      ∀ g ∈ lattice σ s, Bounded M g → reduce (L^s) g = 1 →
        Nonempty (Path g L (A*M) n) := by
  obtain ⟨B,n,hB⟩ := h.divisible_words
  let D := (gain σ s+1)^n * B
  let A := gain σ s * D + 1
  have hD : B ≤ D := Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  have hA : gain σ s * D ≤ A := Nat.le_succ _
  have hA' : D ≤ A := (gain_ge ..).trans hA
  refine ⟨A,n,Nat.succ_pos _,?_⟩
  intro L M hL hM hc g hg hbound hd
  obtain ⟨F,h₀,hn,hp,hs⟩ := prefixes (hB L M hL hM hc g hg hbound hd)
  choose d t ht he using hs
  have hf (k : ℕ) : Bounded (D*M) (F k) := by
    rw [show D*M = (gain σ s+1)^n * (B*M) by unfold D; rw [mul_assoc]]
    exact bounded_word (hp k) (Nat.mul_div_le ..)
  refine ⟨F,d,(fun k => (L:ℤ)*t k),h₀,hn,he,(fun k => dvd_mul_right ..),
    ?_,(fun k => word_mem (hp k)),(fun k => (hf k).mono (Nat.mul_le_mul_right _ hA')),?_⟩
  · intro k
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact ((Nat.mul_le_mul_left _ (ht k)).trans (Nat.mul_div_le ..)).trans
      (Nat.mul_le_mul_right _ (hD.trans hA'))
  · intro k
    apply (hf k).inv.mono
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hA

theorem UniformMonomials.paths_both (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, 0 < A ∧
      (∀ M : ℕ, 0 < M → ∀ g ∈ lattice σ s, Bounded M g → Nonempty (Path g 1 (A*M) n)) ∧
      (∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
        ∀ g ∈ lattice σ s, Bounded M g → reduce (L^s) g = 1 →
          Nonempty (Path g L (A*M) n)) := by
  obtain ⟨A,n,hA,hp⟩ := h.paths
  refine ⟨A,n,hA,?_,hp⟩
  intro M hM g hg hb
  exact hp 1 M one_pos hM (Nat.coprime_one_left _) g hg hb (by rw [reduce_one_iff]; simp)

/-- The two masks bordering a damaged edge can be joined with uniformly
bounded shifts divisible by ℓ. The translated prefixes include the left
endpoint; this is what is needed for the conjugation into the buffer. -/
theorem UniformMonomials.repair_paths (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, 0 < A ∧ ∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
      ∀ (u v : G σ s ℤ), u ∈ lattice σ s → v ∈ lattice σ s → Bounded M u → Bounded M v →
        reduce (L^(2*s-1)) u = reduce (L^(2*s-1)) v →
        ∃ P : Path (u⁻¹*v) L (A*M) n, ∀ k,
          Bounded ((gain σ s+1)*(A*M)) (u*P.mask k) := by
  obtain ⟨A,n,hA,hp⟩ := h.paths
  let D := (gain σ s+1)*gain σ s
  have hg : 0 < gain σ s := Nat.succ_pos _
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos _) hg
  have hAD := Nat.mul_pos hA hD
  refine ⟨A*D,n,hAD,?_⟩
  intro L M hL hM hc u v hu hv hbu hbv he
  have hr : reduce (L^s) u = reduce (L^s) v :=
    reduce_of_dvd (pow_dvd_pow _ (by have := NeZero.pos s; omega)) he
  have hd : reduce (L^s) (u⁻¹*v) = 1 := by rw [map_mul,map_inv,hr,inv_mul_cancel]
  have hb : Bounded (D*M) (u⁻¹*v) := by
    rw [show D*M = (gain σ s+1)*(gain σ s*M) by unfold D; rw [mul_assoc]]
    exact hbu.inv.mul (hbv.mono (gain_ge ..))
  have hx := hp L (D*M) hL (Nat.mul_pos hD hM) hc _ ((lattice σ s).mul_mem
    ((lattice σ s).inv_mem hu) hv) hb hd
  rw [← mul_assoc] at hx
  obtain ⟨P⟩ := hx
  exact ⟨P, fun k => (hbu.mono (Nat.le_mul_of_pos_left _ hAD)).mul (P.prefix_bound k)⟩

end Singmaster.Growing.Transport
