import Growing07.Price.Extract

/-! # Packet operation and input mask restoration

The packet coordinates are an outer pair throughout, i.e. the ideal
term is literally `tmul (idealZero …) (wire B K)`. This avoids any
identification of the mask with the packet wire.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real
open scoped Classical

abbrev Sheet (C α D E δ J P : Type) :=
  C × (α × D × E × δ) × (J × J × J × P)

abbrev Bare (C B D E δ J O : Type) :=
  C × (B × D × E × δ) × (J × J × J × (B × O))

def sheetL (C α D E δ J P : Type) : Layout Site (Sheet C α D E δ J P) :=
  (Layout.atom Site.M C).prod
    ((maskL .A .L .M .T α D E δ).prod (maskL .L .L' .T' .T J J J P))

def landed (l G t : ℝ) (C α D E δ J P : Type) :=
  (sheetL C α D E δ J P).map (coords l G t)

variable {C α D E δ J P O V B K : Type}

lemma landed_eq (l G t : ℝ) :
    landed l G t C α D E δ J P =
      (Layout.atom (coords l G t .M) C).prod
        ((carry l G t α D E δ).prod (cornerL l G t J J J P)) := by
  simp only [landed,sheetL,Layout.map_prod,Layout.map_atom,map_maskL,carry,cornerL]

lemma landed_zero (l G t : ℝ) (U A H : Type) :
    landed l G t (Tag U (A × H)) α D E δ J (A × H) = zeroL l G t U A H J α D E δ :=
  landed_eq l G t

def changeProbe (x : Sheet C α D E δ J P) (o : O) : Sheet C α D E δ J O :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,o)

def act [CommSemiring K] [Fintype V] [Fintype P] (f : α → V → B → K)
    (g : δ → B → O → V → P → K) (Z : Sheet C α D E δ J P → K)
    (y : Sheet C α D E δ J O × (B × B)) : K :=
  ∑ v, ∑ p, Z (changeProbe y.1 p) * f y.1.2.1.1 v y.2.1 *
    g y.1.2.1.2.2.2 y.2.2 y.1.2.2.2.2.2 v p

def restore [Zero K] (f : D → α) (Z : Bare C B D E δ J O → K)
    (y : Sheet C α D E δ J O × (B × B)) : K :=
  if y.1.2.1.1 = f y.1.2.1.2.1 then
    Z (y.1.1,(y.2.1,y.1.2.1.2.1,y.1.2.1.2.2.1,y.1.2.1.2.2.2),
      (y.1.2.2.1,y.1.2.2.2.1,y.1.2.2.2.2.1,y.2.2,y.1.2.2.2.2.2))
  else 0

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite B] [Finite O] [Field K]

/-- Restore the input mask on an error after its four cuts. -/
theorem restore_res (l G t : ℝ) (f : D → α) (Z : Bare C B D E δ J O → K) :
    ((landed l G t C B D E δ J (B × O)).prod
      (Layout.wire (coords l G t .A) (coords l G t .L) α)).Res (tmul Z (wire α K))
    ((landed l G t C α D E δ J O).prod
      (Layout.wire (coords l G t .A) (coords l G t .T) B)) (restore f Z) := by
  rw [landed_eq,landed_eq]
  let Y := Sheet C α D E δ J O × (B × B)
  let F (y : Y) : Bare C B D E δ J O × (α × α) :=
    ((y.1.1,(y.2.1,y.1.2.1.2.1,y.1.2.1.2.2.1,y.1.2.1.2.2.2),
      (y.1.2.2.1,y.1.2.2.2.1,y.1.2.2.2.2.1,y.2.2,y.1.2.2.2.2.2)),
      (y.1.2.1.1,f y.1.2.1.2.1))
  have he : restore f Z = fun y => tmul Z (wire α K) (F y) := by
    funext y
    simp [restore,tmul,wire,F]
  rw [he]
  apply Layout.res_pull
  rintro _ x y ⟨⟨hi,⟨ha,hx,hy,hd⟩,h₁,h₂,h₃,ho⟩,hb,hb'⟩
  exact ⟨⟨hi,⟨hb,hx,hy,hd⟩,h₁,h₂,h₃,fun h => Prod.ext (hb' h) (ho h)⟩,
    ha,fun h => congrArg f (hx h)⟩

theorem restore_cheap {l G t c : ℝ} {R : UpperPrice K}
    (f : D → α) {Z : Bare C B D E δ J O → K}
    (hz : R.Cheap (landed l G t C B D E δ J (B × O)) Z c) :
    R.Cheap ((landed l G t C α D E δ J O).prod
      (Layout.wire (coords l G t .A) (coords l G t .T) B))
      (restore f Z) (c + sqrt (1+t^2) * log (Nat.card α)) := by
  rw [← dist_AL l G t]
  exact (hz.tmul (R.wire _ _ _)).res (restore_res l G t f Z)

end Singmaster.Growing.Price
