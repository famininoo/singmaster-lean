import Growing07.WittRoute

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

namespace Probes

abbrev Pair := Fin 2 ⊕ Fin 2
abbrev Source := Option Pair
abbrev Vars (k : ℕ) := Pair ⊕ Option (Fin k)
abbrev Test := Option (Pair ⊕ Bool)

def sx (i : Fin 2) : Source := some (.inl i)
def sy (i : Fin 2) : Source := some (.inr i)
def sg : Source := none
def x {k : ℕ} (i : Fin 2) : Vars k := .inl (.inl i)
def y {k : ℕ} (i : Fin 2) : Vars k := .inl (.inr i)
def theta {k : ℕ} : Vars k := .inr none
def digit {k : ℕ} (i : Fin k) : Vars k := .inr (some i)

def size (n : Fin 2 → ℕ) : Source → ℕ
  | none => 1
  | some (.inl i) => n i
  | some (.inr _) => 1

def rate (l : Fin 2 → ℕ) (η : ℝ) : Source → ℝ
  | none => 1
  | some (.inl i) => (l i:ℝ)⁻¹
  | some (.inr _) => 2*η

def src (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) : Test → Source → ℝ
  | none => rate l η
  | some (.inl i) => fun z => if z = some i then 1 else 0
  | some (.inr false) => fun z => if z = none then k else 0
  | some (.inr true) => fun z => if z = none then 1 else 0

def tgt (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) : Test → Vars k → ℝ
  | none => Sum.elim (fun i => rate l η (some i)) (fun _ => (k:ℝ)⁻¹)
  | some (.inl i) => fun z => if z = Sum.inl i then 1 else 0
  | some (.inr false) => fun z => if z = theta then 1 else 0
  | some (.inr true) => Sum.elim (fun _ => 0) (fun i => if i = none then 0 else 1)

def unitCost (l : Fin 2 → ℕ) (k : ℕ) : Test → ℝ
  | none => 1
  | some (.inl (.inl i)) => l i
  | some (.inl (.inr _)) => 1
  | some (.inr false) => k
  | some (.inr true) => 1

def budget (j c : ℕ) : ℝ := 10*(j+c+1:ℝ)

def broad (l : Fin 2 → ℕ) (k j c : ℕ) (i : Test) : ℝ :=
  budget j c * unitCost l k i

def narrow (l : Fin 2 → ℕ) (k j c : ℕ) (i : Test) : ℝ :=
  if i = none then (j:ℝ)-1/2 else broad l k j c i

def substitute (K : Type*) [Field K] (p s k : ℕ) [Fact p.Prime] :
    Source → W p s (WP (Vars k) s K)
  | none => wDigits K p s theta digit
  | some i => wx (Sum.inl i)

def digits (K : Type*) [Field K] (k : ℕ) := digitPoly (σ:=Vars k) K theta digit

end Probes
end Singmaster.Growing
