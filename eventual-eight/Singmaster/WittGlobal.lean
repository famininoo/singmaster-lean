import Singmaster.WittWindows
import Singmaster.WittCenters

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

variable {n : Fin 2 → ℕ} {x y : Fin 2 → σ}

/-- Exact Witt relation at a center. -/
def wCenters (p s : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (x : Fin 2 → σ) (i : σ) (y : Fin 2 → σ) (n : Fin 2 → ℕ) :
    Set (σ → W p s K) :=
  {z | ∀ j, (∏ k : Fin (n j), (z (x j) - (k.val : W p s K))) = z i * z (y j)}

omit [CharP K p] in
/-- Patch a rectangular family of polynomial quotients by two
univariate partitions. The local expressions themselves need not agree. -/
theorem jetFactor_patch {u v E : ℕ} {Q : WP σ s K}
    (A U : Fin u → WP σ s K) (B V : Fin v → WP σ s K)
    (hA : ∑ j, A j * U j = 1) (hB : ∑ k, B k * V k = 1)
    (hU : ∀ j, WBox p m (E:ℝ) (U j)) (hV : ∀ k, WBox p m (E:ℝ) (V k))
    (h : ∀ j k, JetFactor S m i b r d (A j * B k * Q)) :
    JetFactor S m i b r (2*E+d) Q := by
  have heq : Q = ∑ j, ∑ k, (U j * V k) * (A j * B k * Q) := by
    calc
      Q = (∑ j, A j*U j) * (∑ k, B k*V k) * Q := by rw [hA,hB,one_mul,one_mul]
      _ = _ := by
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
  rw [heq,two_mul]
  exact JetFactor.sum fun j _ => JetFactor.sum fun k _ =>
    (h j k).mul_left ((hU j).mul (hV k))

/-- Any polynomial with the differentiated common-factor condition
at the entire integer root rectangle admits a single simultaneous quotient. -/
theorem jetFactor_global {N H : ℕ}
    (hbH : b ≤ H) (hH : p^(s-1) ∣ H)
    (hr : b+s*((p:ℝ)^(s-1)/2) ≤ (H:ℝ))
    (hd : 0 ≤ d) (hN : d+2*H ≤ (N:ℝ)) (hi : 1 ≤ m i)
    (hx : Function.Injective x) (hn : ∀ j, 0 < n j) (hnp : ∀ j, n j ≤ p)
    (hm : ∀ j, n j ≤ m (x j)) (hy : ∀ j, 1 ≤ m (y j))
    (hf : WBox p n d f)
    (hlo : ∀ j : Fin 2 → ℕ, (∀ a, j a < n a) →
      WPairLow p (H:ℝ) (shift (fun a => (j a : W p s K)) f)) :
    JetFactor (wCenters p s K x i y n) m i b ((p:ℝ)^(s-1)/2)
      (2*↑(s*N)+(d+(4*s+3)*N)) (waeval (p := p) (fun j => wx (x j)) f) := by
  obtain ⟨U,hU,hU1⟩ := exists_wOmit_partition (K := K) (s := s)
    m (x 0) (n 0) (s*N) (hn 0) (hnp 0) (hm 0)
  obtain ⟨V,hV,hV1⟩ := exists_wOmit_partition (K := K) (s := s)
    m (x 1) (n 1) (s*N) (hn 1) (hnp 1) (hm 1)
  refine jetFactor_patch (fun j => (W.base (wOmit (K := K) (s := s) p (x 0) (n 0) j))^(s*N)) U
    (fun k => (W.base (wOmit (K := K) (s := s) p (x 1) (n 1) k))^(s*N)) V hU1 hV1 hU hV ?_
  intro j k
  let J : ∀ a : Fin 2, Fin (n a) := Fin.cases j (fun z => Fin.cases k (fun z => Fin.elim0 z) z)
  let A := fun a => wOmit (K := K) (s := s) p (x a) (n a) (J a)
  let u := fun a => ((J a).val:W p s K)
  let Z := fun a => wx (x a) - W.map (C (σ := σ × Fin s)) (u a)
  let Y := fun a => wx (p := p) (R := K) (s := s) (y a)
  have hA (a : Fin 2) : WBound m 1 (A a) := wOmit_bound m _ _ _ (hm a)
  have hZ (a : Fin 2) : WBound m 1 (Z a) :=
    (WBound.wx (x a) ((hn a).trans_le (hm a))).sub ((WBound.map_C _).mono zero_le_one)
  have hY (a : Fin 2) : WBound m 1 (Y a) := WBound.wx _ (hy a)
  have hres : ∀ z ∈ wCenters p s K x i y n, ∀ a,
      WLow (wt p) 1 (W.map (shift z) (A a * Z a - wx i * Y a)) := by
    intro z hz a
    dsimp only [A,Z,u]
    rw [wOmit_mul]
    exact wLow_wFalling_residual_shift _ _ _ _ _ (hz a)
  have h := jetFactor_windows hbH hH hr hd hN hi (hf.shift u)
    (hlo (fun a => (J a).val) (fun a => (J a).isLt)) A Z Y hA hZ hY
    (fun g hg => hg.embed hd hx hm u) hres
  dsimp only [Z] at h
  rw [waeval_shift_cancel] at h
  exact h

end Singmaster
