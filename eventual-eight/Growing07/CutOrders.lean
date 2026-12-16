import Growing07.CutJet
import Growing07.Roots.Dimension

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Growing.Graph (wired)

open Probes

variable {I T D α R : Type} [Fintype I] [CommMonoid R]

def bundle (W : T → I → Matrix D D R) (t : T) : Matrix (I → D) (I → D) R :=
  .of fun y x => ∏ i, W t i (y i) (x i)

def place (f : D → α) : (I → D) → I → α := fun x => f ∘ x


def orders (k J : ℕ) : Finset (Ord (Vars k)) :=
  (Roots.box (fun _ : Vars k => J+1)).filter fun i => i.degree ≤ J

theorem mem_orders {k J : ℕ} {i : Ord (Vars k)} :
    i ∈ orders k J ↔ i.degree ≤ J := by
  rw [orders,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro hi
  rw [Roots.mem_box]
  intro v
  apply Nat.lt_succ_of_le
  apply le_trans _ hi
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem card_orders (k J : ℕ) : (orders k J).card ≤ (J+1)^(k+5) := by
  unfold orders
  apply (Finset.card_filter_le ..).trans
  rw [Roots.card_box,Finset.prod_const,Finset.card_univ,card_vars]

end Singmaster.Growing.Cuts
