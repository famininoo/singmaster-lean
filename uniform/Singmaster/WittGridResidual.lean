import Singmaster.WittOrdinary
import Singmaster.WittChunk
import Singmaster.WittJetProduct
import Singmaster.WittSplit
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} [DecidableEq σ] {K : Type*} [Field K] {p s : ℕ}
variable [Fact p.Prime] [CharP K p] [NeZero s]
local notation "P" => p^(s-1)
local notation "Pℝ" => ((p:ℝ)^(s-1))

/-- The ordinary grid ideal contribution in the chosen bounded representation. -/
def wGridResidual (m n T : ℕ) (Z : ℕ → MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
   ∑ j ∈ Finset.range (T+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(T-j) * Z j

/-- The lifted residual has a common factor of order (TP) at every
Witt equation center, with the displayed uniform quotient cost. -/
theorem wGridResidual_jetFactor (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ)
    (m n A T : ℕ) (hx : Function.Injective x)
    (hm : m ≤ M (x 0)) (hn : n ≤ M (x 1))
    (hy0 : 1 ≤ M (y 0)) (hy1 : 1 ≤ M (y 1))
    (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ T, Z j ∈ box K ((cost A+A+T)*m) ((cost A+A+T)*n)) :
    JetFactor (wCenters p s K x g y ![m,n]) M g (T*P) (Pℝ/2)
      ((cost A+A+2*T:ℝ)*Pℝ)
      (waeval (p := p) (fun j => wx (x j)) (wLift K s P (wGridResidual m n T Z))) := by
  let H : MvPolynomial (Fin 2) K →ₐ[K] WP σ s K :=
    (waeval (p := p) (fun j => wx (x j))).comp (wLift K s P)
  change JetFactor (wCenters p s K x g y ![m,n]) M g (T*P) (Pℝ/2)
    ((cost A+A+2*T:ℝ)*Pℝ) (H (wGridResidual m n T Z))
  have h0 : JetFactor (wCenters p s K x g y ![m,n]) M g P (Pℝ/2) Pℝ
      (H (gridFactor K 0 m)) := by
    simpa only [H, AlgHom.comp_apply, wLift_gridFactor, Nat.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one] using
      wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g ![m,n] M 0 hy0
  have h1 : JetFactor (wCenters p s K x g y ![m,n]) M g P (Pℝ/2) Pℝ
      (H (gridFactor K 1 n)) := by
    simpa only [H, AlgHom.comp_apply, wLift_gridFactor, Nat.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one] using
      wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g ![m,n] M 1 hy1
  rw [wGridResidual,map_sum]
  apply JetFactor.sum
  intro j hj
  have hj' : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm (i : Fin 2) : ![m,n] i ≤ M (x i) := by
    fin_cases i
    · exact hm
    · exact hn
  have hZbox : WBox p M ((cost A+A+T:ℝ)*Pℝ) (H (Z j)) := by
    have hB := wLift_box (p:=p) (s:=s) («P»:=P) (hZ j hj')
    simpa only [H,AlgHom.comp_apply,Nat.cast_add,Nat.cast_pow] using
      hB.waeval_axes (by positivity) hx hjm
  rw [map_mul,map_mul,map_pow,map_pow]
  have h := ((h0.pow j).mul (h1.pow (T-j))).mul_right hZbox
  have hexp : P*j+P*(T-j) = T*P := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hj',Nat.mul_comm]
  rw [hexp] at h
  have hcost : (j:ℝ)*Pℝ+((T-j:ℕ):ℝ)*Pℝ+(cost A+A+T:ℝ)*Pℝ =
      (cost A+A+2*T:ℝ)*Pℝ := by
    rw [Nat.cast_sub hj']
    ring
  exact hcost ▸ h

/-- A genuine common base power increases the requested factor degree
without increasing the cost of the quotient. -/
theorem wGridResidual_jetFactor_mul_base_pow (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ)
    (m n A T b : ℕ) (hx : Function.Injective x)
    (hm : m ≤ M (x 0)) (hn : n ≤ M (x 1))
    (hy0 : 1 ≤ M (y 0)) (hy1 : 1 ≤ M (y 1))
    (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ T, Z j ∈ box K ((cost A+A+T)*m) ((cost A+A+T)*n)) :
    JetFactor (wCenters p s K x g y ![m,n]) M g ((T+b)*P) (Pℝ/2)
      ((cost A+A+2*T:ℝ)*Pℝ)
      (X (g,(0:Fin s))^(b*P) *
        waeval (p := p) (fun j => wx (x j)) (wLift K s P (wGridResidual m n T Z))) := by
  have h := (JetFactor.base_pow (wCenters p s K x g y ![m,n]) M g (b*P) (Pℝ/2)).mul
    (wGridResidual_jetFactor x y g M m n A T hx hm hn hy0 hy1 Z hZ)
  simpa only [zero_add,Nat.add_mul,Nat.add_comm] using h

end Singmaster
