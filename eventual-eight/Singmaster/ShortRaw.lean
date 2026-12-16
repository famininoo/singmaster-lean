import Singmaster.ProbePolarScale
import Singmaster.ProbeExtra

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K]
variable {k p s j c T J : ℕ} {η : ℝ} {l : Fin 2 → ℕ}
local notation "P₀" => P p s
local notation "V" => tgt l η k
local notation "F₀" => WP (Vars k) s K

variable {a b : ℝ} {F H : WP (Vars k) s K}

/-- Joint rates, so the bound on all digits is independent of their number. -/
structure RBox (p : ℕ) (l : Fin 2 → ℕ) (η a : ℝ) (F : F₀) : Prop where
  en : Deg (energy p) a F
  dim : ∀ i : Test, Deg (scaledWt p (tgt l η k i)) (a * unitCost l k i) F

theorem unit_nn (l : Fin 2 → ℕ) (k : ℕ) (i : Test) : 0 ≤ unitCost l k i := by
  rcases i with _|((i|i)|b)
  all_goals try cases b
  all_goals simp [unitCost]

namespace RBox

theorem mono (h : RBox p l η a F) (hab : a ≤ b) : RBox p l η b F :=
  ⟨h.en.mono hab, fun i => (h.dim i).mono (mul_le_mul_of_nonneg_right hab (unit_nn l k i))⟩

theorem zero : RBox p l η a (0 : F₀) := ⟨Deg.zero,fun _ => Deg.zero⟩

theorem add (h : RBox p l η a F) (g : RBox p l η a H) : RBox p l η a (F+H) :=
  ⟨h.en.add g.en,fun i => (h.dim i).add (g.dim i)⟩

theorem sub (h : RBox p l η a F) (g : RBox p l η a H) : RBox p l η a (F-H) :=
  ⟨h.en.sub g.en,fun i => (h.dim i).sub (g.dim i)⟩

theorem mul (h : RBox p l η a F) (g : RBox p l η b H) : RBox p l η (a+b) (F*H) :=
  ⟨h.en.mul g.en,fun i => by rw [add_mul]; exact (h.dim i).mul (g.dim i)⟩

theorem pow (h : RBox p l η a F) (j : ℕ) : RBox p l η (j*a) (F^j) :=
  ⟨h.en.pow j,fun i => by rw [mul_assoc]; exact (h.dim i).pow j⟩

theorem sum {ι : Type*} {u : Finset ι} {G : ι → F₀}
    (h : ∀ i ∈ u, RBox p l η a (G i)) : RBox p l η a (∑ i ∈ u, G i) :=
  ⟨Deg.sum (fun j hj => (h j hj).en), fun i => Deg.sum (fun j hj => (h j hj).dim i)⟩

theorem phi (h : RBox p l η a F) (g : RBox p l η a H) (ht : 2*J ≤ T) :
    RBox p l η (T*a) (wPhi₁ T J F H) := by
  unfold wPhi₁
  apply sum
  intro i hi
  have hu : i ≤ T := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans ht
  rw [mul_assoc]
  have hm := (h.pow (T-i)).mul ((g.sub h).pow i)
  rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hu] at hm
  exact ⟨hm.en.C_mul _,fun j => (hm.dim j).C_mul _⟩

theorem broad_deg (h : RBox p l η a F) (hab : a ≤ budget j c * P₀) (i : Test) :
    Deg (scaledWt p (V i)) (broad l k j c i*P₀) F := by
  unfold broad
  rw [mul_right_comm]
  exact (h.mono hab).dim i

end RBox

variable [Fact p.Prime] [NeZero s]
def baseG (K : Type*) [Field K] (p s k : ℕ) [Fact p.Prime] [NeZero s] :
    WP (Vars k) s K := W.base (wDigits K p s theta prefixDigit)

local notation "Q" => baseG K p s k ^ (p^(s-1))

/-- Agreement is required only at the designated centers, not on the
whole locus of the short and long falling-factorial equations. -/
def Raw (l : Fin 2 → ℕ) (η : ℝ) (j c : ℕ) (S : Set (Vars k → W p s K))
    (ζ : Vars k → W p s K) : Prop :=
  ∃ F L : F₀, waeval ζ F ≠ 0 ∧ RBox p l η (c*P₀) F ∧ RBox p l η (c*P₀) L ∧
    Deg (scaledWt p (tgt l η k none)) (((j:ℝ)-1/2)*P₀) F ∧
    ∀ z ∈ S, Jet z (P₀/2) F (Q^j * L)

theorem digit_price (l : Fin 2 → ℕ) (η : ℝ) {k : ℕ} (hk : 0 < k)
    (i : Test) (u : Fin k) :
    (u.val:ℝ)*tgt l η k i theta+tgt l η k i (prefixDigit u) ≤ unitCost l k i := by
  cases i with
  | none =>
    simp only [tgt,theta,digit,Sum.elim_inr,prefixDigit,unitCost]
    rw [← add_one_mul, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))).mpr
    simpa using (Nat.cast_le.mpr u.isLt : ((u.val+1:ℕ):ℝ) ≤ k)
  | some i =>
    cases i with
    | inl r => cases r <;> simp [tgt,unitCost,theta,prefixDigit,digit]
    | inr r =>
      cases r
      · simp [tgt,unitCost,theta,prefixDigit,digit,u.isLt.le]
      · simp [tgt,unitCost,theta,prefixDigit,digit]

theorem baseG_bound (hk : 0 < k) : RBox p l η 1 (baseG K p s k) := by
  unfold baseG wDigits
  simp only [map_sum,map_mul,map_pow,base_wx]
  apply RBox.sum
  intro i _
  have h (w : Vars k × Fin s → ℝ) :
      Deg w ((i.val:ℝ)*w (theta,0)+w (prefixDigit i,0))
        (X (theta,(0:Fin s))^i.val*X (prefixDigit i,(0:Fin s)) : F₀) :=
    ((Deg.X le_rfl).pow _).mul (Deg.X le_rfl)
  constructor
  · exact (h _).mono (by simp [energy])
  · intro j
    exact (h _).mono (by simpa [scaledWt,wt] using digit_price l η hk j i)

theorem boxQ (hk : 0 < k) (j : ℕ) : RBox p l η (j*P₀) (Q^j) := by
  simpa [P] using ((baseG_bound (p:=p) (s:=s) (K:=K) (l:=l) (η:=η) hk).pow (p^(s-1))).pow j

end Singmaster.Probes
