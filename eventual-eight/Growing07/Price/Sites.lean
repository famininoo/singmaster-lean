module

public import OAI.NumberTheory.Transcendence.Tensor.Price

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open OAI.NumberTheory.Transcendence.Tensor

/-- The six local legs, before grouping legs placed at the same point. -/
inductive Site | A | L | L' | M | T | T' deriving DecidableEq

instance : Fintype Site := 
  ⟨{.A, .L, .L', .M, .T, .T'}, by intro i; cases i <;> simp⟩

def xy (x y : ℝ) : Plane := !₂[x,y]

@[simp] theorem xy_fst (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_snd (x y : ℝ) : xy x y 1 = y := rfl

/-- Ordered as in assembly.tex; horizontal lengths 1, λ, G and height t. -/
def coords (l G t : ℝ) : Site → Plane
  | .A => xy (-1) 0
  | .L => xy 0 t
  | .L' => xy 0 0
  | .M => xy l t
  | .T => xy (l + G) 0
  | .T' => xy (l + G) t

end Singmaster.Growing.Price
