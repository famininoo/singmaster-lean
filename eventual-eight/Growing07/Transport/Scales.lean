import Growing07.Transport.Box

/-!
# Logarithmic scales, entropy and offset matching

The radius is rounded once before taking graded powers. This loses at
most one unit of log-radius, uniformly in the dimension and the length
of the schedule. Constants in the exponentially small errors depend only
on the fixed group and word witnesses, not on the terminal scale.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport Real

def radius (L : ℝ) := ⌈exp L⌉₊

theorem radius_pos (L : ℝ) : 0 < radius L := Nat.ceil_pos.mpr (exp_pos _)
instance radius_neZero (L : ℝ) : NeZero (radius L) := ⟨(radius_pos _).ne'⟩

theorem exp_le_radius (L : ℝ) : exp L ≤ (radius L : ℝ) := Nat.le_ceil _

theorem radius_le {L : ℝ} (hL : 0 ≤ L) : (radius L : ℝ) ≤ exp (1+L) := by
  calc
    _ ≤ exp L+1 := (Nat.ceil_lt_add_one (exp_pos L).le).le
    _ ≤ (1+1)*exp L := by linarith only [one_le_exp hL]
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

theorem radius_mono : Monotone radius := fun _ _ h => Nat.ceil_mono (exp_monotone h)

theorem radius_add (X Y : ℝ) : radius (X+Y) ≤ radius X * radius Y := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,exp_add]
  exact mul_le_mul (exp_le_radius _) (exp_le_radius _) (exp_pos _).le (Nat.cast_nonneg _)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s A c₀ C N : ℕ} [NeZero s]

abbrev Level (σ : Type) [Fintype σ] [DecidableEq σ] (s : ℕ) [NeZero s] (L : ℝ) :=
  Box σ s (radius L)

theorem log_card_level {L : ℝ} (hL : 0 ≤ L) :
    log (Fintype.card (Level σ s L)) ≤ Fintype.card (Slot σ s) * (1+L) := by
  have hc : 0 < (Fintype.card (Level σ s L):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (log_le_iff_le_exp hc).mpr
  rw [exp_nat_mul]
  have hb : (Fintype.card (Level σ s L):ℝ) ≤ (radius L:ℝ)^Fintype.card (Slot σ s) := by
    exact_mod_cast Box.card_le
  exact hb.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (radius_le hL) _)

theorem log_alphabet {L B : ℝ} (hL : 1 ≤ L) (hB : 2*Fintype.card (Slot σ s)*L ≤ B) :
    log (Fintype.card (Level σ s L)) ≤ B := by
  apply (log_card_level (σ:=σ) (s:=s) (zero_le_one.trans hL)).trans
  calc
    _ ≤ (Fintype.card (Slot σ s):ℝ) * (2*L) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring
    _ ≤ _ := hB

theorem match_mono {ι α : Type} [Fintype ι] {x y : ι → α} {a b : ℝ}
    (hm : Match x y a) (hle : a ≤ b) : Match x y b := by
  obtain ⟨e,he⟩ := hm
  exact ⟨e,he.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))⟩

theorem scaled_ratio {L Y : ℝ} (hL : 0 ≤ L) (D : ℕ) :
    (D:ℝ)*radius L/radius Y ≤ (D:ℝ)*exp 1*exp (L-Y) := by
  calc
    _ ≤ (D:ℝ)*exp (1+L)/exp Y := by
      gcongr
      · exact radius_le hL
      · exact exp_le_radius _
    _ = _ := by rw [exp_add,exp_sub]; ring

theorem match_left_level (h : UniformMonomials σ s c₀ C N) {L Y : ℝ}
    (hL : 0 ≤ L) (hLY : L ≤ Y) {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (hb : Bounded (radius L) g) :
    Match (fun x : Level σ s Y => g*x.val) Box.val
      ((Box.cost σ s c₀:ℝ)*exp 1*exp (L-Y)) :=
  match_mono (Box.match_left h (radius_pos _) hg (hb.near (radius_mono hLY))) (scaled_ratio hL _)

theorem match_right_level (h : UniformMonomials σ s c₀ C N) {L Y : ℝ}
    (hL : 0 ≤ L) (hLY : L ≤ Y) {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (hb : Bounded (radius L) g) :
    Match (fun x : Level σ s Y => x.val*g) Box.val
      ((Box.cost σ s c₀:ℝ)*exp 1*exp (L-Y)) :=
  match_mono (Box.match_right h (radius_pos _) hg (hb.near (radius_mono hLY))) (scaled_ratio hL _)

def offsetCost (σ : Type) [Fintype σ] (s c₀ A : ℕ) : ℝ :=
  (Box.cost σ s c₀:ℝ) * (gain σ s:ℝ)^2 * (A:ℝ)^s * exp (s:ℝ)

omit [DecidableEq σ] [NeZero s] in
theorem scaled_offset {L d J : ℝ} (hd : 0 ≤ d) {j : ℤ} (hj : (j.natAbs:ℝ) ≤ exp J) :
    (Box.cost σ s c₀:ℝ) *
        ((gain σ s*(gain σ s*j.natAbs))*(A*radius d)^s:ℕ) / radius L ≤
      offsetCost σ s c₀ A * exp (J + s*d - L) := by
  push_cast
  calc
    _ ≤ (Box.cost σ s c₀:ℝ) *
        ((gain σ s:ℝ)*(gain σ s*exp J)*((A:ℝ)*exp (1+d))^s) / exp L := by
      gcongr
      · exact radius_le hd
      · exact exp_le_radius _
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, mul_add (s:ℝ) 1 d, mul_one, exp_add,
        exp_sub,exp_add]
      unfold offsetCost; ring

theorem match_offset_level (h : UniformMonomials σ s c₀ C N) (hA : 0 < A)
    {L d J : ℝ} (hd : 0 ≤ d) (hJ : J ≤ L+d)
    {g : G σ s ℤ} (hg : g ∈ lattice σ s) (hb : Bounded (A*radius (L+d)) g)
    (hi : Bounded (A*radius (L+d)) g⁻¹) (i : Direction σ s) (j : ℤ)
    (hj : (j.natAbs:ℝ) ≤ exp J) :
    Match (fun x : Level σ s L => x.val*g*line i j) (fun x => x.val*g)
      (offsetCost σ s c₀ A * exp (J + s*d - L)) := by
  have ht : A * radius (L+d) ≤ A*radius d * radius L := by
    rw [mul_assoc, mul_comm (radius d)]
    exact Nat.mul_le_mul_left _ (radius_add _ _)
  have hle : j.natAbs ≤ A * radius (L+d) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hA)
    exact_mod_cast (hj.trans (exp_monotone hJ)).trans (exp_le_radius _)
  exact match_mono (match_offset h (radius_pos _) hg hb hi i j hle
    (Nat.mul_pos hA (radius_pos _)) ht) (scaled_offset hd hj)

def gap (s : ℕ) (L : ℝ) := L/(8*s)

theorem match_expansion_offset {n : ℕ} (h : UniformMonomials σ s c₀ C N) (hA : 0 < A)
    {L d : ℝ} (hL : 0 ≤ L) (hd₀ : d ≤ 15*L/16)
    {g : G σ s ℤ} (P : Path g 1 (A*radius (L+gap s L)) n)
    (k : ℕ) (i : Direction σ s) (j : ℤ) (hj : (j.natAbs:ℝ) ≤ exp (d+L/16)) :
    Match (fun x : Level σ s L => x.val*P.mask k*line i j) (fun x => x.val*P.mask k)
      (offsetCost σ s c₀ A * exp d * exp (-13*L/16)) := by
  have hd : 0 ≤ gap s L := by unfold gap; positivity
  have e : (d+L/16) + s*gap s L - L = d+ -13*L/16 := by
    have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
    unfold gap; field_simp; ring
  rw [mul_assoc,← exp_add,← e]
  exact match_offset_level h hA hd (by linarith) (P.integral k) (P.prefix_bound k)
    (P.inverse_bound k) i j hj

theorem match_repair_offset (h : UniformMonomials σ s c₀ C N)
    {L : ℝ} (hL : 0 ≤ L) {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (hb : Bounded (radius L) g) (hi : Bounded (radius L) g⁻¹)
    (i : Direction σ s) (j : ℤ) (hj : (j.natAbs:ℝ) ≤ exp (L/2)) :
    Match (fun x : Level σ s L => x.val*g*line i j) (fun x => x.val*g)
      (offsetCost σ s c₀ 1 * exp (-L/2)) := by
  have hm := match_offset_level (L:=L) h (A:=1) one_pos (d:=0) le_rfl
    (J:=L/2) (by linarith) hg (by simpa) (by simpa) i j hj
  rwa [show L/2 + s*(0:ℝ) - L = -L/2 by ring] at hm

end Singmaster.Growing.Transport
