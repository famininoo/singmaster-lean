import Growing07.Transport.Grid
import Growing07.GraphPopulation
import Growing07.GraphPatch

/-!
# A cleared, corrected axis as a single numeric transport certificate
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport
open Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp)
open scoped Classical

variable {R S K σ : Type} [CommRing R] [CommRing S] [Field K]
variable [Fintype σ] {m ν b p s q E : ℕ}
  [NeZero s] [Fact p.Prime] {a ω : ℝ}

namespace Axis

/-- Input data for a shift and any required correction, before choosing p. -/
structure Op (R : Type) where
  num : R
  den : R
  width : ℕ
  coeff : ℕ → R

namespace Op

def mat (A : Op R) (m ν : ℕ) : Matrix (Hermite.Slot m ν) (Hermite.Slot m ν) R :=
  clear A.width A.coeff A.num A.den

def plain (n d : R) : Op R := ⟨n,d,1,fun _ => 1⟩

structure Small (A : Op R) (m ν : ℕ) (T W : ℝ) : Prop where
  den : A.den ≠ 0
  width : 0 < A.width
  start : A.coeff 0 = 1
  trunc : A.width ≤ ν
  nonneg : 0 ≤ T
  size : m ≤ exp T
  numerator : ∀ f : R →+* ℂ, ‖f A.num‖ ≤ exp T
  denominator : ∀ f : R →+* ℂ, ‖f A.den‖ ≤ exp T
  weights : ∀ (f : R →+* ℂ) (l : ℕ), l < A.width → ‖f (A.coeff l)‖ ≤ exp W

theorem design [CharZero K] (f : R →+* K) (hf : Function.Injective f)
    {A : Op R} {T W : ℝ} (h : A.Small m ν T W) :
    Design (A.mat m ν) (W + 6*m*ν*(T+1)) := by
  refine Design.mk' (clear_det f (fun _ _ h' => Fin.ext (Nat.cast_injective h')) ?_
    h.width h.start) (clear_cost h.nonneg h.size h.numerator h.denominator h.weights h.trunc)
  rw [← _root_.map_zero f]
  exact hf.ne h.den

theorem plain_map (f : R →+* S) {n d : R} {z : S} (hz : f n = f d * z) :
    ((plain n d).mat m ν).map f = (f d)^(m*ν) • Hermite.matrix z := by
  exact clear_simulate f hz (z':=z) (b:=1) (w:=fun _ => 1)
    (by simp) (by intro l hl; obtain rfl : l = 0 := (by omega); simp)

theorem simulate (f : R →+* S) {A : Op R} {n d : R} {u v : S}
    (hA : f A.num = f A.den * u) (hn : f n = f d * v)
    (hd : IsUnit (f d)) (he : IsUnit (f A.den))
    (hz : (v-u)^A.width = 0) (hc : ∀ l < A.width, f (A.coeff l) = (v-u)^l) :
    Models f (A.mat m ν) ((plain n d).mat m ν) := by
  have hh := hd.pow (m*ν)
  refine ⟨f A.den ^ (m*ν) * (↑hh.unit⁻¹:S), (he.pow _).mul (Units.isUnit _),?_⟩
  rw [plain_map f hn,mat,clear_simulate f hA hz hc,smul_smul,mul_assoc]
  have hi : (↑hh.unit⁻¹:S) * f d ^ (m*ν) = 1 := hh.unit.inv_mul
  rw [hi,mul_one]

variable {ε : ℝ}

theorem plain_sends {u : W p s (ZMod p) → G σ s (W p s (ZMod p))}
    (H : Move q m ν a ω u) (f : R →+* ZMod p) {n d : R}
    (z : W p s (ZMod p)) (hz : f n = f d * W.base z) :
    Sends f (fun j => sectionAt q a (u j.1.val)) (fun j => sectionAt q a (u (z+j.1.val)))
      ((plain n d).mat m ν) (loss σ s a ω) := by
  unfold Sends
  rw [plain_map f hz]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul, ← mul_assoc]
  have h : LowRank (loss σ s a ω * m * ν * Fintype.card (BIndex σ s p q a))
      (discrepancy (fun j : Hermite.Slot m ν => sectionAt q a (u j.1.val))
        (fun j => sectionAt q a (u (z+j.1.val))) (Hermite.matrix (W.base z))) := by
    rw [mul_assoc (loss σ s a ω)]
    exact H z
  convert h.smul ((f d)^(m*ν)) using 1
  ext i j
  simp only [discrepancy_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem sends {u : W p s (ZMod p) → G σ s (W p s (ZMod p))}
    (H : Move q m ν a ω u) (f : R →+* ZMod p) {A : Op R}
    (z : W p s (ZMod p)) (hz : f A.num = f A.den * W.base z)
    (ha : 0 < a) (hq : W₀ σ s ≤ q) (hb : A.width ≤ ε*ν) :
    Sends f (fun j => sectionAt q a (u j.1.val)) (fun j => sectionAt q a (u (z+j.1.val)))
      (A.mat m ν) (loss σ s a ω + dimCap σ s a*ε) := by
  unfold Sends
  rw [mat,map_clear_eq f _ _ hz]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have h := corrected_leak_rate (x:=fun j : Hermite.Slot m ν => sectionAt q a (u j.1.val))
    (y:=fun j : Fin m => sectionAt q a (u (z+j.val))) (z:=W.base z)
    (r:=loss σ s a ω) (f ∘ A.coeff) (H z) hb (card_V_le_B ha hq)
  convert h.smul ((f A.den)^(m*ν)) using 1
  ext i j
  simp only [discrepancy_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

end Op
end Axis
end Singmaster.Growing.Transport
