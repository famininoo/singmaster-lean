import Growing07.Transport.Line

/-!
# Geometric and interpolation parameters for a repair window

The two uniform word lengths depend on the lattice only. In particular
neither differs across primes, channels, or labels.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Transport
open Real (exp)

structure Geometry (σ : Type) [Fintype σ] [DecidableEq σ] (s : ℕ) [NeZero s] where
  c₀ : ℕ
  C : ℕ
  N : ℕ
  basis : UniformMonomials σ s c₀ C N
  A : ℕ
  n : ℕ
  factor_pos : 0 < A
  path : ∀ M : ℕ, 0 < M → ∀ g ∈ lattice σ s, Bounded M g →
    Nonempty (Path g 1 (A*M) n)
  Ar : ℕ
  nr : ℕ
  repair_pos : 0 < Ar
  repair : ∀ L M : ℕ, 0 < L → 0 < M → L.Coprime c₀ →
    ∀ (u v : G σ s ℤ), u ∈ lattice σ s → v ∈ lattice σ s → Bounded M u → Bounded M v →
      reduce (L^(2*s-1)) u = reduce (L^(2*s-1)) v →
      ∃ Q : Path (u⁻¹*v) L (Ar*M) nr, ∀ k,
        Bounded ((gain σ s+1)*(Ar*M)) (u*Q.mask k)

theorem exists_geometry (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s : ℕ) [NeZero s] : Nonempty (Geometry σ s) := by
  obtain ⟨c₀,C,N,h⟩ := exists_uniform_monomials σ s
  obtain ⟨A,n,hA,hp,-⟩ := h.paths_both
  obtain ⟨Ar,nr,hr,hw⟩ := h.repair_paths
  exact ⟨c₀,C,N,h,A,n,hA,hp,Ar,nr,hr,hw⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}

structure Mesh (P : Profile σ s) where
  m : ℕ
  ν : ℕ
  ω : ℝ
  fit : Fit σ s 1 P.q m ν P.a ω
  nodes : 0 < m
  orders : 0 < ν

abbrev Mesh.Slots (I : Mesh P) := Hermite.Slot I.m I.ν

instance (I : Mesh P) : Nonempty I.Slots :=
  ⟨⟨⟨0,I.nodes⟩,⟨0,I.orders⟩⟩⟩

def Mesh.fee (I : Mesh P) (T : ℝ) := axisCost I.m I.ν T
def Mesh.err (I : Mesh P) := loss σ s P.a I.ω

structure Window (P : Profile σ s) where
  geom : Geometry σ s
  mesh : Mesh P
  B : ℝ
  Bpos : 0 ≤ B
  M : ℕ
  Mpos : 0 < M
  big : gain σ s * ((gain σ s+1)*(geom.Ar*M)) ≤ radius B
  margin : (mesh.m:ℝ) ≤ exp (B/2)
  T : ℝ
  Tpos : 0 ≤ T
  steps : (geom.Ar*M:ℕ) ≤ exp T
  nodes : (mesh.m:ℝ) ≤ exp T
  b : ℕ
  bpos : 0 < b
  bmax : b ≤ mesh.ν
  ε : ℝ
  precision : (b:ℝ) ≤ ε*mesh.ν
  W : ℝ
  Wpos : 0 ≤ W

namespace Window
variable (w : Window P)

abbrev H := Level σ s w.B
abbrev Pad := w.mesh.Slots × w.H

def edge (g : G σ s ℤ) (i : w.Pad) := i.2.val * g

def offset := offsetCost σ s w.geom.c₀ 1 * exp (-w.B/2)
def layerLoss := w.mesh.err + dimCap σ s P.a*w.ε + 2*w.offset
def layerCost := w.W + w.mesh.fee w.T
def err := w.geom.nr * w.layerLoss
def fee := w.geom.nr * w.layerCost

structure Allowed (L : ℕ) : Prop where
  pos : 0 < L
  coprime : L.Coprime w.geom.c₀
  cost : (L:ℝ)^w.b ≤ exp w.W

structure End (g : G σ s ℤ) : Prop where
  mem : g ∈ lattice σ s
  small : Bounded w.M g

theorem offset_match (u : G σ s ℤ) (hu : u ∈ lattice σ s)
    (hs : Bounded ((gain σ s+1)*(w.geom.Ar*w.M)) u)
    (d : Direction σ s) (j : Fin w.mesh.m) :
    Match (fun h : w.H => h.val*u*line d (j.val:ℤ)) (fun h => h.val*u) w.offset := by
  have he : ((j.val:ℤ).natAbs:ℝ) ≤ exp (w.B/2) := by
    rw [Int.natAbs_natCast]
    exact (Nat.cast_le.mpr j.isLt.le).trans w.margin
  exact match_repair_offset w.geom.basis w.Bpos hu (hs.mono ((gain_ge ..).trans w.big))
    (hs.inv.mono w.big) d _ he

theorem offset_nonneg : 0 ≤ w.offset := by unfold offset offsetCost; positivity

theorem fee_nonneg : 0 ≤ w.fee := by
  have := w.Tpos
  have := w.Wpos
  unfold fee layerCost Mesh.fee axisCost
  positivity

theorem layerLoss_nonneg : 0 ≤ w.layerLoss := by
  have he : 0 ≤ w.ε := by
    by_contra! hn
    have hv : (0:ℝ) < w.mesh.ν := by exact_mod_cast w.mesh.orders
    exact (mul_neg_of_neg_of_pos hn hv).not_ge ((Nat.cast_nonneg _).trans w.precision)
  have hw := w.mesh.fit.nonneg
  have ha := P.pos
  have hc := w.offset_nonneg
  unfold layerLoss Mesh.err loss dimCap Graph.cap
  positivity

theorem err_nonneg : 0 ≤ w.err :=
  mul_nonneg (Nat.cast_nonneg _) w.layerLoss_nonneg

end Window
end Singmaster.Growing.Transport
