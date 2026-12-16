import Singmaster.WittPairDeriv
import Singmaster.WittTaylor
import Singmaster.WittJetFactor
import Singmaster.WittBound
import Singmaster.WittPieces

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

/-- A uniform Taylor expansion with a literal polynomial quotient on all specified jets. -/
theorem WPairLow.taylor {N : ℝ} (hf : WPairLow p (b + s*r) f)
    (hen : Deg (energy p) e f) (hdeg : Deg (wt p) N f)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hN : 0 ≤ N)
    (x Δ : Fin 2 → W p s (WP σ s K))
    (hx : ∀ j, WBound m d (x j)) (hΔ : ∀ j, WBound m d (Δ j))
    (hdiv : ∀ j, wx i ∣ x j)
    (hres : ∀ z ∈ S, ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j))) :
    JetFactor S m i b r (e+d*N) (waeval (x+Δ) f) := by
  classical
  refine JetFactor.congr (JetFactor.sum (u :=
    (invSupport p f).filter (fun a => Finsupp.weight (wt p) a ≤ r))
      (F := fun a => waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) ?_)
      (fun z hz => jet_waeval_add_truncate x Δ z r (hres z hz))
  intro a ha
  apply JetFactor.of_low
  · constructor
    · exact (energy_witt_taylor_term hen x Δ (fun j => (hx j).en) (fun j => (hΔ j).en) a).mono
        (le_add_of_nonneg_right (by positivity))
    · intro l
      refine (deg_witt_taylor_term (d := d*m l) (by positivity) hdeg x Δ
        (fun j => (hx j).axis l) (fun j => (hΔ j).axis l) a).mono ?_
      rw [add_mul, mul_right_comm d]
      exact le_add_of_nonneg_left (by positivity)
  · let w : σ × Fin s → ℝ := Pi.single (i,0) 1
    have hw (j : σ × Fin s) : 0 ≤ w j := by
      unfold w
      rw [Pi.single_apply]
      split <;> norm_num
    apply Low.mul_right _ hw
    obtain ⟨Y,hY⟩ := hdiv 0
    obtain ⟨Z,hZ⟩ := hdiv 1
    have hG : Low w 1 (W.base (wx (p := p) (s := s) (R := K) i)) := by
      rw [base_wx]; exact Low.X (by simp [w])
    have h0 : Low w (b + s*r - s*Finsupp.weight (wt p) a)
        (waeval ![wx (p := p) i*Y, wx i*Z] (invDeriv p a f)) :=
      hf.inv a w hw _ _ _ hG
    have heq : x = ![wx i*Y, wx i*Z] := funext (Fin.forall_fin_two.mpr ⟨hY,hZ⟩)
    rw [heq]
    refine h0.mono ?_
    rw [le_sub_iff_add_le]
    gcongr
    exact (Finset.mem_filter.mp ha).2


/-- Eliminate a *single shared Teichmüller denominator* by homogeneous pieces.
The extra degree is linear in N and independent of the side lengths. -/
theorem WPairLow.dilation {N : ℕ} {c : ℝ} (hf : WPairLow p (b + s*r) f)
    (hen : Deg (energy p) e f) (hdeg : Deg (wt p) (N:ℝ) f)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 ≤ c)
    (x Δ Z : Fin 2 → W p s (WP σ s K)) (T : WP σ s K) (hT : WBox p m c T)
    (hx : ∀ j, WBound m d (x j)) (hΔ : ∀ j, WBound m d (Δ j))
    (hdiv : ∀ j, wx i ∣ x j)
    (hres : ∀ z ∈ S, ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j)))
    (heq : ∀ j, x j + Δ j = W.teich T * Z j) :
    JetFactor S m i b r (N*c+(e+d*N)) (T^N * waeval Z f) := by
  have hsub : x + Δ = (fun j => W.teich T * Z j) := funext heq
  rw [sum_wPiece_of_deg p N f hdeg, map_sum, Finset.mul_sum]
  apply JetFactor.sum
  intro n hn
  have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hdeg' : Deg (wt p) (N:ℝ) (wPiece p n f) := hdeg.keep _
  have hen' : Deg (energy p) e (wPiece p n f) := hen.keep _
  have h := WPairLow.taylor (wPairLow_wPiece hf n) hen' hdeg' hd he (by positivity)
    x Δ hx hΔ hdiv hres
  rw [hsub, waeval_teich_mul_of_homog (homog_wPiece _ _ _)] at h
  have hh := h.mul_left ((hT.pow (N-n)).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N n)) hc))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hn'] at hh
  exact hh


/-- Polynomial clearing at one grid point. In particular no center is
required to avoid either of the omitted-root factors. -/
theorem WPairLow.clear {N : ℕ} (hf : WPairLow p (b + s*r) f)
    (hen : Deg (energy p) e f) (hdeg : Deg (wt p) (N:ℝ) f)
    (he : 0 ≤ e) (hi : 1 ≤ m i)
    (A Z Y : Fin 2 → W p s (WP σ s K))
    (hA : ∀ j, WBound m 1 (A j)) (hZ : ∀ j, WBound m 1 (Z j))
    (hY : ∀ j, WBound m 1 (Y j))
    (hres : ∀ z ∈ S, ∀ j,
      WLow (wt p) 1 (W.map (shift z) (A j * Z j - wx i * Y j))) :
    JetFactor S m i b r (e+(4*s+3)*N)
      ((W.base (A 0))^(s*N) * (W.base (A 1))^(s*N) * waeval Z f) := by
  let U := A 0 * A 1
  let B := fun j : Fin 2 => wAdj U * A (1-j)
  let x := fun j => wx i * (B j * Y j)
  let Δ := fun j => B j * (A j * Z j - wx i * Y j)
  have hG : WBound m 1 (wx (p := p) (s := s) (R := K) i) := WBound.wx _ hi
  have hU : WBound m 2 U := ((hA 0).mul (hA 1)).mono (by norm_num)
  have hB (j : Fin 2) : WBound m (s*2+1) (B j) :=
    (hU.adj (by norm_num)).mul (hA _)
  have hx (j : Fin 2) : WBound m (s*2+3) (x j) :=
    (hG.mul ((hB j).mul (hY j))).mono (by linarith)
  have hΔ (j : Fin 2) : WBound m (s*2+3) (Δ j) :=
    ((hB j).mul (((hA j).mul (hZ j)).sub (hG.mul (hY j)))).mono (by linarith)
  have heq (j : Fin 2) : x j + Δ j = W.teich ((W.base U)^s) * Z j := by
    have hmul : A j * A (1-j) = U := by
      fin_cases j
      · rfl
      · exact mul_comm _ _
    rw [← mul_wAdj]
    dsimp only [x,Δ,B]
    conv_rhs => lhs; lhs; rw [← hmul]
    ring
  have hres' : ∀ z ∈ S, ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j)) := by
    intro z hz j
    rw [show Δ j = _ from rfl, map_mul]
    exact ((WLow.any (wt_nonneg p)).mul (hres z hz j)).mono (by simp)
  have h := WPairLow.dilation hf hen hdeg (d := (s:ℝ)*2+3)
    (by positivity) he (by positivity : 0 ≤ (s:ℝ)*2)
    x Δ Z ((W.base U)^s) ((hU.base (by norm_num)).pow s) hx hΔ
    (fun j => dvd_mul_right _ _) hres' heq
  rw [← pow_mul, show W.base U = _ from map_mul W.base _ _, mul_pow] at h
  exact h.mono (by apply le_of_eq; ring) le_rfl

end Singmaster
