import Growing07.ProbePlan
import Growing07.ProbePoint
import Growing07.ProbeIndex

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p s q t N k J r T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}
local notation "A" => wElimCost s q
local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t

def lengths (l U : Fin 2 → ℕ) (i : Fin 2) := l i+U i
def threshold (A' : ℕ) := 3*(2+2*((A'+A')*(2*2)+A'+A'))

/-- The conditions preceding choice of the expansion digits, the tensor
parameter and the prime. In particular there is no comparison of the two
column lengths other than sorting them. -/
structure Shape (s q t N : ℕ) (a l U : Fin 2 → ℕ) (η : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hη : 0 ≤ η
  hη' : η ≤ 1/2
  hηt : η*t ≤ 1/16
  long : 1200 ≤ l 0
  far : t+wElimCost s q ≤ l 0
  increments : ∀ i, (U i:ℝ) ≤ η*l i
  sorted : lengths l U 0 ≤ lengths l U 1
  problem : ∃ w, threshold (wElimCost s q) < w ∧
    Conflict w N (a 0,l 0) (a 1,l 1)

def LargePrime (s q N : ℕ) (a l U : Fin 2 → ℕ) (p : ℕ) : Prop :=
  N < p ∧ 10*(lengths l U 1)^2 < p ∧
    wElimCost s q * (a 0+a 1+4*(2*l 1)) < p

namespace Shape
variable (h : Shape s q t N a l U η)
include h

theorem strict : l 0 < l 1 := by
  obtain ⟨_,_,hh⟩ := h.problem
  exact hh.2.2.2.1

theorem first (i : Fin 2) : l 0 ≤ l i := by
  fin_cases i
  · exact le_rfl
  · exact h.strict.le

theorem positive (i : Fin 2) : 0 < l i :=
  lt_of_lt_of_le (by decide) (h.long.trans (h.first i))

theorem choose (i : Fin 2) : (a i).choose (l i) = N := by
  obtain ⟨_,_,hh⟩ := h.problem
  fin_cases i
  · exact hh.1.2.2
  · exact hh.2.1.2.2

theorem big (i : Fin 2) : 2*l i ≤ a i := by
  obtain ⟨_,_,hh⟩ := h.problem
  fin_cases i
  · exact hh.1.2.1
  · exact hh.2.1.2.1

theorem value_pos : 0 < N :=
  lt_of_lt_of_le (h.positive 0)
    ((Nat.le_mul_of_pos_left (l 0) (by decide : 0 < 2)).trans
      ((h.big 0).trans ((row_le_choose (h.positive 0) (h.big 0)).trans (h.choose 0).le)))

theorem extra_le (i : Fin 2) : U i ≤ l i := by
  have hs : η ≤ 1 := h.hη'.trans (by norm_num)
  have hh := (h.increments i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hs)
  exact_mod_cast hh

theorem bound (i : Fin 2) : lengths l U i ≤ 2*l i := by
  have := h.extra_le i
  unfold lengths; omega

theorem real (i : Fin 2) : (lengths l U i:ℝ) ≤ (1+η)*l i := by
  unfold lengths
  rw [Nat.cast_add,add_mul,one_mul]
  exact add_le_add le_rfl (h.increments i)

theorem small : 2*A < lengths l U 0 := by
  obtain ⟨w,hw,hc⟩ := h.problem
  have he : w+2 ≤ l 0 := hc.2.2.1
  unfold threshold at hw
  unfold lengths
  omega

theorem below (hp : LargePrime s q N a l U p) (i : Fin 2) : lengths l U i ≤ p := by
  have h₁ : lengths l U 1 ≤ p := by
    have ht := hp.2.1
    have hsq : lengths l U 1 ≤ (lengths l U 1)^2 :=
      Nat.le_self_pow (by decide) _
    omega
  fin_cases i
  · exact h.sorted.trans h₁
  · exact h₁

theorem site (hp : LargePrime s q N a l U p) :
    WProbeSite p s q t (lengths l U 0) (lengths l U 1) sx sy sg
      (size (lengths l U)) (rate l η) (l 0:ℝ)⁻¹ η := by
  have he : ![lengths l U 0,lengths l U 1] = lengths l U :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have h0 : 0 < (l 0:ℝ) := by exact_mod_cast h.positive 0
  refine ⟨h.scale,h.ht,h.large,h.hη,h.hηt,?_,?_,le_rfl,?_,fun _ => le_rfl,
    ?_,?_,?_,?_,rfl,?_,?_⟩
  · rw [inv_mul_le_iff₀ h0,mul_one]; exact_mod_cast h.far
  · intro i j hij
    simpa [sx] using hij
  · rw [he]; exact fun _ => le_rfl
  · rw [he]; intro i
    exact (h.long.trans (h.first i)).trans (Nat.le_add_right _ _)
  · rw [he]; exact h.below hp
  · have := h.small
    have := h.below hp 0
    omega
  · have := h.hη
    rintro (_|(i|i)) <;> simp only [rate] <;> positivity
  · intro i
    change (l i:ℝ)⁻¹ ≤ (l 0:ℝ)⁻¹
    simpa only [one_div] using one_div_le_one_div_of_le h0
      (show (l 0:ℝ) ≤ l i by exact_mod_cast h.first i)
  · rw [he]
    intro i
    change (l i:ℝ)⁻¹ * _ ≤ _
    have hi : (0:ℝ) < l i := by exact_mod_cast h.positive i
    rw [inv_mul_le_iff₀ hi,mul_comm (l i:ℝ)]
    exact h.real i

end Shape
end Singmaster.Growing.Probes
