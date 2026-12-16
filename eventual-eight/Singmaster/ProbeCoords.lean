import Singmaster.WittRoute

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

namespace Probes

abbrev Pair := Fin 2 ⊕ Fin 2
abbrev Source := Option Pair
/-- Spare coordinates for the fixed column and the exact Euclidean divisions. -/
def data (k : ℕ) := k + k^4
def front {k : ℕ} (i : Fin k) : Fin (data k) := i.castLE (Nat.le_add_right _ _)
abbrev Vars (k : ℕ) := Pair ⊕ Option (Fin (data k))
abbrev Test := Option (Pair ⊕ Bool)

def sx (i : Fin 2) : Source := some (.inl i)
def sy (i : Fin 2) : Source := some (.inr i)
def sg : Source := none
def x {k : ℕ} (i : Fin 2) : Vars k := .inl (.inl i)
def y {k : ℕ} (i : Fin 2) : Vars k := .inl (.inr i)
def theta {k : ℕ} : Vars k := .inr none
def digit {k : ℕ} (i : Fin (data k)) : Vars k := .inr (some i)
def prefixDigit {k : ℕ} (i : Fin k) : Vars k := digit (front i)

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
  | none => wDigits K p s theta prefixDigit
  | some i => wx (Sum.inl i)

def digits (K : Type*) [Field K] (k : ℕ) := digitPoly (σ:=Vars k) K theta prefixDigit

end Probes
end Singmaster
