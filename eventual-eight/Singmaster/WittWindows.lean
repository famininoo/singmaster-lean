import Singmaster.WittLocalTaylor
import Singmaster.WittHighTerm
import Singmaster.WittWindowSplit
import Singmaster.WittEmbed

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

/-- Local factorization, simultaneously for both high-base pieces
and the bounded-weight remainder. -/
theorem jetFactor_windows {n : Fin 2 → ℕ} {N H : ℕ}
    (hbH : b ≤ H) (hH : p^(s-1) ∣ H)
    (hr : b+s*((p:ℝ)^(s-1)/2) ≤ (H:ℝ))
    (hd : 0 ≤ d) (hN : d+2*H ≤ (N:ℝ)) (hi : 1 ≤ m i)
    (hf : WBox p n d f) (hlo : WPairLow p (H:ℝ) f)
    (A Z Y : Fin 2 → W p s (WP σ s K))
    (hA : ∀ j, WBound m 1 (A j)) (hZ : ∀ j, WBound m 1 (Z j))
    (hY : ∀ j, WBound m 1 (Y j))
    (hemb : ∀ g : WP (Fin 2) s K, WBox p n d g → WBox p m d (waeval Z g))
    (hres : ∀ z ∈ S, ∀ j,
      WLow (wt p) 1 (W.map (shift z) (A j * Z j - wx i * Y j))) :
    JetFactor S m i b ((p:ℝ)^(s-1)/2) (d+(4*s+3)*N)
      ((W.base (A 0))^(s*N) * (W.base (A 1))^(s*N) * waeval Z f) := by
  let E := s*N
  let T := fun j => (W.base (A j))^E
  have hHE : H ≤ E := by
    have hHN : (H:ℝ) ≤ N := by linarith [Nat.cast_nonneg (α:=ℝ) H]
    exact (Nat.cast_le.mp hHN).trans (Nat.le_mul_of_pos_left _ (NeZero.pos s))
  have hT (j : Fin 2) : WBox p m (E:ℝ) (T j) := by
    simpa only [T, mul_one] using ((hA j).base (by norm_num)).pow E
  have hhigh (j : Fin 2) (g : WP (Fin 2) s K) (hg : WBox p n d g) :
      JetFactor S m i b ((p:ℝ)^(s-1)/2) (d+(4*s+3)*N)
        (T 0 * T 1 * waeval Z (X (j,0)^H * g)) := by
    have hh := jetFactor_high_term S m i hi (A j) (Z j) (Y j) (hA j) (hZ j) (hY j)
      (fun z hz => hres z hz j) b H E hbH hHE hH
    have ht : T 0*T 1 = T j*T (1-j) := by
      fin_cases j
      · rfl
      · exact mul_comm _ _
    rw [map_mul,map_pow,waeval_X,ht]
    change JetFactor S m i b _ _ (T j*T (1-j)*((W.base (Z j))^H * waeval Z g))
    rw [mul_mul_mul_comm]
    refine (hh.mul_right ((hT (1-j)).mul (hemb g hg))).mono ?_ le_rfl
    unfold E
    rw [Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N, mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg N)]
  obtain ⟨g,h,hg,hh,heq⟩ := hf.slotWindow_split H
  rw [heq,map_add,map_add,mul_add,mul_add]
  refine JetFactor.add (JetFactor.add ?_ (hhigh 0 g hg)) (hhigh 1 h hh)
  have hl : WPairLow p (H:ℝ) (keep (slotWindow s H) f) := (wPairLow_iff_window H f).mp hlo
  exact WPairLow.clear (WPairLow.mono hl hr) (hf.en.keep _)
    ((deg_wt_keep_slotWindow hf.en H).mono hN) hd hi A Z Y hA hZ hY hres

end Singmaster
