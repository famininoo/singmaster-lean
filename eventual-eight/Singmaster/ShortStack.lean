import Singmaster.ShortRaw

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

variable [Fact p.Prime] [NeZero s] [CharP K p]
variable {ζ : Vars k → W p s K} {S : Set (Vars k → W p s K)}
local notation "Q" => baseG K p s k ^ (p^(s-1))
local notation "Y" => digits K k ^ (j*(T-2*J))
local notation "wd" => budget j c * T * P₀
local notation "U" => src l η k
local notation "e" => narrow l k j c
local notation "d" => broad l k j c

theorem Raw.stack (r : Plan l η k j c T J) (h : Raw l η j c S ζ)
    (hz : ζ ∈ S) :
    WStack S ζ Y (J*P₀) wd J V (wFirst T J e d) (wSecond T J j sg U d) := by
  obtain ⟨F,L,hz',hF,hL,hcheap,hjet⟩ := h
  let H := Q^j * L
  have hp := P_nonneg (p:=p) (s:=s)
  have hp' : (0:ℝ) ≤ j+c := by positivity
  have hb : (j+c:ℝ)*P₀ ≤ budget j c * P₀ :=
    mul_le_mul_of_nonneg_right (by unfold budget; linarith) hp
  have hh : c*P₀ ≤ (j+c:ℝ)*P₀ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp
  have hH : RBox p l η ((j+c:ℝ)*P₀) H := by
    rw [add_mul]
    exact (boxQ r.hk j).mul hL
  have hr := substitute_wRoute K p s k j c l l η r.hk r.hj r.hl r.hη₀ r.hη₁
    (fun i => by
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg r.hη₀ (Nat.cast_nonneg _)))
  have h₁ : WEncoded p (J*P₀) J 1 wd V (wFirst T J e d) (C (wPhi₁ T J F H)) := by
    refine wEncoded_first ?_ (((hF.mono hh).phi hH r.order).en) r.nonneg ?_ r.cost
    · linarith [P_pos (p:=p) (s:=s)]
    intro i
    have he : Deg (scaledWt p (V i)) (e i*P₀) F := by
      by_cases hi : i=none
      · subst i
        simpa only [narrow,ite_true] using hcheap
      · rw [narrow,ite_eq_right hi]
        exact hF.broad_deg (hh.trans hb) i
    refine (deg_scaledWt_wPhi₁ (T:=T) (J:=J) (V i) (mul_nonneg (hr.hd i) hp)
      (mul_nonneg (hr.he i) hp) he (hF.broad_deg (hh.trans hb) i) (hH.broad_deg hb i)).mono ?_
    unfold wFirst
    exact le_of_eq (by ring)
  have h₂ : WEncoded p (J*P₀) J Y wd V (wSecond T J j sg U d) (C (H^T)) := by
    have he : H^T = aeval (basePow p s) (digits K k ^ (j*T)) * L^T := by
      unfold H
      rw [mul_pow, ← pow_mul (baseG K p s k) (p^(s-1)) j, pow_mul (digits K k), map_pow]
      have hbase := wDigits_base_pow (K:=K) (p:=p) (s:=s) (@theta k) (@prefixDigit k) j
      rw [mul_comm (p^(s-1)) j]
      exact congrArg (fun x => x^T * L^T) hbase
    rw [he]
    refine wEncoded_second (M:=fun i => T*d i) r.hj r.order ?_ ((hL.mono hh).en.pow T)
      r.nonneg ?_ ?_ r.cost
    · linarith [P_pos (p:=p) (s:=s)]
    · intro i
      rw [mul_assoc]
      exact (hL.broad_deg (hh.trans hb) i).pow T
    · intro i
      unfold wSecond
      rw [add_sub_cancel_left]
      exact (hr.raw i).pow _
  obtain ⟨A,ha,ha',ha₀⟩ := h₁
  obtain ⟨B,hb',hb'',hb₀⟩ := h₂
  refine ⟨A,B,H^T,ha,hb',ha',hb'',?_,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ ((hjet ζ hz).waeval (by positivity) ▸ hz')
  · intro z hZ
    have ha₁ := ha₀ z
    have hb₁ := hb₀ z
    rw [map_one,one_mul,ordShift_C] at ha₁
    rw [ordShift_C] at hb₁
    exact ⟨ha₁.trans (Rect.C (jet_wPhi₁ hp r.order (hjet z hZ))),hb₁⟩

end Singmaster.Probes
