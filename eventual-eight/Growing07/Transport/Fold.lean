import Growing07.Transport.Routing

/-!
# Folding the lattice route in every auxiliary characteristic

Representatives depend only on the displayed masks and the prime, never
on a true translate or its matching auxiliary root label. The two repairs
per line act in parallel on all its nodes, not sequentially.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Window
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport
open Real (exp)
open scoped Classical

variable {σ I D R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
  [CharZero R] {s : ℕ} [NeZero s] {P : Profile σ s} [Fintype D] {L : I → ℕ}
  (w : Window P)

def modulus (s ℓ : ℕ) := ℓ^(2*s-1)

theorem dvd_modulus (ℓ : ℕ) : ℓ ∣ modulus s ℓ :=
  dvd_pow_self ℓ (by have := NeZero.pos s; omega)

def rep (ℓ : ℕ) (g : G σ s ℤ) := small w.geom.c₀ (modulus s ℓ) g

theorem rep_reduce (ℓ : ℕ) (g : G σ s ℤ) :
    reduce (modulus s ℓ) (w.rep ℓ g) = reduce (modulus s ℓ) g :=
  reduce_of_dvd (dvd_mul_left ..) (small_reduce ..)

theorem rep_bounded {ℓ : ℕ} (h : 0 < ℓ) (g : G σ s ℤ) :
    Bounded (w.geom.c₀*modulus s ℓ) (w.rep ℓ g) := by
  intro r
  apply le_trans _ (Nat.le_self_pow (step_pos r).ne' _)
  obtain ⟨h₀,h₁⟩ := small_range w.geom.basis.pos (show 0 < modulus s ℓ from pow_pos h _) g r
  unfold rep
  omega

theorem rep_mem (ℓ : ℕ) {g : G σ s ℤ} (hg : g ∈ lattice σ s) :
    w.rep ℓ g ∈ lattice σ s := w.geom.basis.small_mem _ hg

def folded (L : I → ℕ) : Display σ s I w.Pad (Γ σ s) where
  main j g := w.edge g.val j
  aux i j g := w.edge (w.rep (L i) g.val) j

def route (R : Type) [CommRing R] [IsDomain R] (L : I → ℕ) :=
  (w.folded L).route R P L w.b

def liftEdge (x : D → G σ s ℤ) (k : D × w.Pad) := w.edge (x k.1) k.2

theorem switch (hl : ∀ i, w.Allowed (L i)) (x : D → G σ s ℤ)
    (u v : I → D → G σ s ℤ)
    (hu : ∀ i j, w.End (u i j)) (hv : ∀ i j, w.End (v i j))
    (he : ∀ i j, reduce (modulus s (L i)) (u i j) = reduce (modulus s (L i)) (v i j)) :
    Joint R P L w.b (w.liftEdge x) (w.liftEdge x)
      (fun i => w.liftEdge (u i)) (fun i => w.liftEdge (v i))
      (w.fee,w.fee) w.err := by
  refine Joint.first fun j => ⟨w.pad R,?_,fun i => ?_⟩
  · exact (w.pad_edge (x j)).mono le_rfl w.err_nonneg
  · exact w.repair (hl i) (hu i j) (hv i j) (he i j)

/-- `k` bounds one additional right factor. -/
structure Room (L : I → ℕ) (k : ℕ) : Prop where
  good : ∀ i, w.Allowed (L i)
  bound : ∀ i, (gain σ s+1)*(w.geom.c₀*modulus s (L i)+k) ≤ w.M

variable {w} {k : ℕ}

theorem Room.rep_end (u : w.Room L k) (i : I) {g : G σ s ℤ} (hg : g ∈ lattice σ s) :
    w.End (w.rep (L i) g) := by
  refine ⟨w.rep_mem _ hg,(w.rep_bounded (u.good i).pos g).mono ?_⟩
  exact (Nat.le_add_right ..).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (gain σ s))).trans (u.bound i))

theorem Room.mul_end (u : w.Room L k) (i : I) {g y : G σ s ℤ}
    (hg : g ∈ lattice σ s) (hy : y ∈ lattice σ s) (hb : Bounded k y) :
    w.End (w.rep (L i) g * y) := by
  refine ⟨(lattice σ s).mul_mem (w.rep_mem _ hg) hy,?_⟩
  exact (((w.rep_bounded (u.good i).pos g).mono (Nat.le_add_right _ k)).mul
    (hb.mono (Nat.le_add_left ..))).mono (u.bound i)

theorem Room.mono (u : w.Room L k) {n : ℕ} (hn : n ≤ k) : w.Room L n := by
  exact ⟨u.good,fun i => (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)).trans (u.bound i)⟩

theorem Room.le_exp (u : w.Room L k) (i : I) : (k:ℝ) ≤ exp w.T := by
  have h := (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (gain σ s))).trans (u.bound i))
  exact (Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_left _ w.geom.repair_pos))).trans w.steps

def jump (s ℓ : ℕ) (z : ℤ) := z % (modulus s ℓ:ℤ)

omit [Fintype σ] in
theorem jump_reduce (ℓ : ℕ) (d : Direction σ s) (z : ℤ) :
    reduce (modulus s ℓ) (line d (jump s ℓ z)) = reduce (modulus s ℓ) (line d z) := by
  simp only [reduce,map_line,Int.coe_castRingHom]
  exact congrArg (line d) ((ZMod.intCast_eq_intCast_iff ..).mpr (Int.mod_modEq _ _))

theorem jump_dvd (ℓ : ℕ) (z : ℤ) : (ℓ:ℤ) ∣ z - jump s ℓ z :=
  (show (ℓ:ℤ) ∣ (modulus s ℓ:ℤ) by exact_mod_cast dvd_modulus (s:=s) ℓ).trans
    (Int.modEq_iff_dvd.mp (Int.mod_modEq _ _))

theorem Room.line_end (u : w.Room L k) (i : I) {m : Mesh P}
    (hk : modulus s (L i) + m.m ≤ k) (d : Direction σ s) (g : Γ σ s) (z : ℤ) (j : m.Slots) :
    w.End (lineBlock d (jump s (L i) z) (w.rep (L i) g.val) j) := by
  apply u.mul_end i g.property (line_mem ..)
  apply bounded_line
  exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add
    (natAbs_residue (show 0 < modulus s (L i) from pow_pos (u.good i).pos _) _)
    (by rw [Int.natAbs_natCast]; exact j.1.isLt.le)).trans hk)

theorem Room.line_switch (u : w.Room L k) {m : Mesh P}
    (hk : ∀ i, modulus s (L i) + m.m ≤ k) (d : Direction σ s) (g : Γ σ s) (z : ℤ) :
    let x := fun j => (g * row m d z j).val
    let a := fun i => w.liftEdge (fun j => w.rep (L i) (x j))
    let c := fun i => w.liftEdge (fun j : m.Slots =>
      lineBlock d (jump s (L i) z) (w.rep (L i) g.val) j)
    Joint R P L w.b (w.liftEdge x) (w.liftEdge x) a c (w.fee,w.fee) w.err ∧
    Joint R P L w.b (w.liftEdge x) (w.liftEdge x) c a (w.fee,w.fee) w.err := by
  let x := fun j => (g * row m d z j).val
  let a := fun i j => w.rep (L i) (x j)
  let c := fun i (j : m.Slots) => lineBlock d (jump s (L i) z) (w.rep (L i) g.val) j
  have ha (i j) : w.End (a i j) := u.rep_end i (g * row m d z j).property
  have hc (i j) : w.End (c i j) := u.line_end (m:=m) i (hk i) d g z j
  have he (i j) : reduce (modulus s (L i)) (a i j) = reduce (modulus s (L i)) (c i j) := by
    change reduce _ (w.rep _ (g.val * line d (z+(j.1.val:ℤ)))) =
      reduce _ (w.rep _ g.val * line d (jump _ _ z+(j.1.val:ℤ)))
    rw [w.rep_reduce,line_add,line_add,map_mul,map_mul,map_mul,map_mul,w.rep_reduce,jump_reduce]
  exact ⟨w.switch u.good x a c ha hc he,w.switch u.good x c a hc ha (fun i j => (he i j).symm)⟩

def lineFee (w : Window P) (m : Mesh P) (T : ℝ) : ℝ × ℝ :=
  (w.fee,w.fee) + (m.fee T,w.W + m.fee w.T) + (w.fee,w.fee)

def lineErr (w : Window P) (m : Mesh P) (ε : ℝ) : ℝ :=
  w.err + (m.err + dimCap σ s P.a * ε) + w.err

theorem Room.line_forward (u : w.Room L k) (m : Mesh P) {T ε : ℝ}
    (hk : ∀ i, modulus s (L i) + m.m ≤ k) (hb : w.b ≤ m.ν)
    (he : (w.b:ℝ) ≤ ε * m.ν)
    (hT : 0 ≤ T) (hm : (m.m:ℝ) ≤ exp T)
    (d : Direction σ s) (g : Γ σ s) (z : ℤ) (hz : (z.natAbs:ℝ) ≤ exp T) :
    (w.folded L).Forward R P L w.b (g * row m d 0 ·) (g * row m d z ·)
      (w.lineFee m T) (w.lineErr m ε) := by
  have h₀ := (u.line_switch (R:=R) (m:=m) hk d g 0).1
  have h₁ := (u.line_switch (R:=R) (m:=m) hk d g z).2
  have hr : 0 ≤ dimCap σ s P.a*ε := by
    have hp := P.pos
    have hε : 0 ≤ ε := by
      by_contra! hh
      have hv : (0:ℝ) < m.ν := by exact_mod_cast m.orders
      exact (mul_neg_of_neg_of_pos hh hv).not_ge ((Nat.cast_nonneg _).trans he)
    unfold dimCap Graph.cap
    positivity
  refine Joint.trans (Joint.trans (k:=(m.fee T,w.W + m.fee w.T))
    (t:=m.err + dimCap σ s P.a*ε) h₀ ?_) h₁
  refine Joint.block fun a => ⟨plainLine R m.m m.ν z,?_,fun i => ?_⟩
  · exact ((plain_works (P:=P) d g.val m.fit m.orders hT hm hz).left a.2.val).mono le_rfl
      (le_add_of_nonneg_right hr)
  · have hgood := u.good i
    have hkm : (m.m:ℝ) ≤ exp w.T :=
      (Nat.cast_le.mpr ((Nat.le_add_left ..).trans (hk i))).trans (u.le_exp i)
    have hkz : ((jump s (L i) z).natAbs:ℝ) ≤ exp w.T := by
      exact (Nat.cast_le.mpr
        ((natAbs_residue (show 0 < modulus s (L i) from pow_pos hgood.pos _) _).trans
        ((Nat.le_add_right ..).trans (hk i)))).trans (u.le_exp i)
    refine ⟨_,?_,repairLine_copies (jump_dvd (s:=s) (L i) z)⟩
    have v := (repair_works (P:=P) (R:=R) (z':=z) d (w.rep (L i) g.val) m.fit
      hgood.pos w.bpos hb w.Tpos hkm hkz hgood.cost he).left a.2.val
    have hj : jump s (L i) 0 = 0 := Int.zero_emod _
    dsimp only
    rw [hj]
    exact v

theorem Room.line_ride (u : w.Room L k) (m : Mesh P) {T ε : ℝ}
    (hk : ∀ i, modulus s (L i) + m.m ≤ k) (hb : w.b ≤ m.ν)
    (he : (w.b:ℝ) ≤ ε * m.ν)
    (hT : 0 ≤ T) (hm : (m.m:ℝ) ≤ exp T)
    (d : Direction σ s) (z : ℤ) (hz : (z.natAbs:ℝ) ≤ exp T) :
    (w.route R L).ride (row m d 0) (row m d z)
      (w.lineFee m T) (w.lineErr m ε) := by
  apply row_ride
  intro g t ht
  exact u.line_forward m hk hb he hT hm d g t (ht ▸ hz)

end Singmaster.Growing.Transport.Window
