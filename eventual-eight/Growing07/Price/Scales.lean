import Growing07.Price.Caps
import Growing07.Price.ErrorPrice

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat

variable {l G t n X e Lc logC x y D d b v : ℝ}

lemma Scales.room (s : Scales l G t n X e Lc logC) :
    3*(l+G+t)*n + 3*(1+l+G)*logC*n + Lc + 3*width (sites l G t)*log 2 < t^2*X := by
  have hw := width_sites_pos s.hl s.hG s.ht
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hg : 0 ≤ Lc + (3*width (sites l G t)+3)*log 2 :=
    add_nonneg (zero_le_one.trans s.hc) (by positivity)
  have hb := le_mul_of_one_le_right hg s.hn
  linarith only [hb,s.hB,hl]

lemma Scales.parts (s : Scales l G t n X e Lc logC) :
    (l+G+t)*n + (1+l+G)*logC*n + Lc + width (sites l G t)*log 2 < t^2*X ∧
    1 < t^2*X ∧ (l+G+t)*n < t^2*X ∧ Lc < t^2*X ∧
      width (sites l G t)*log 2 < t^2*X := by
  have hw := width_sites_pos s.hl s.hG s.ht
  have hl := s.hl
  have hG := s.hG
  have ht := s.ht
  have hn := zero_le_one.trans s.hn
  have hd := s.hd
  have h₁ := mul_nonneg (add_nonneg (add_nonneg hl hG) ht) hn
  have h₂ := mul_nonneg (mul_nonneg (add_nonneg (add_nonneg zero_le_one hl) hG) hd) hn
  have h₃ : 0 ≤ width (sites l G t)*log 2 := mul_nonneg hw.le (log_nonneg (by norm_num))
  constructor
  · linarith only [s.room,h₁,h₂,h₃]
  refine ⟨?_,?_,?_,?_⟩
  all_goals linarith only [s.room,h₁,h₂,h₃,s.hc]

lemma Scales.error (s : Scales l G t n X e Lc logC) (D d : ℝ)
    (hx : x ≤ X) (hy : y ≤ G/2*X) (hy₀ : 0 ≤ y) (hv : v ≤ b + n*logC) :
    let r := cutCaps x y D d b v n X e
    r 0 + l*r 1 + G*r 2 + t*r 3 + 1 + sqrt (1+t^2)*x ≤
      errCost l G t X b (refCost l G t x y D d) := by
  change b + l*(D+b+d-e*X) + G*(y+v+n+d) + t*(x+y+n+d) + 1 + sqrt (1+t^2)*x ≤ _
  have hG := s.hG
  have ht := s.ht
  have hl := s.hl
  have hX := s.hX
  have hn := zero_le_one.trans s.hn
  have hd := s.hd
  have hc := s.hc
  have hw := width_sites_pos s.hl s.hG s.ht
  have hw' : 0 ≤ width (sites l G t)*log 2 := mul_nonneg hw.le (log_nonneg (by norm_num))
  have h₁ : (t+G+G*logC)*n ≤ t^2*X := by
    linarith only [s.parts.1, hw', hc, mul_nonneg hl hn,
      mul_nonneg hd hn, mul_nonneg (mul_nonneg hl hd) hn]
  have h₂ : t^2*X ≤ t*X := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht s.ht') hX
  have h₃ : G ≤ sqrt (G^2+t^2) :=
    (le_sqrt hG (add_nonneg (sq_nonneg G) (sq_nonneg t))).mpr (le_add_of_nonneg_right (sq_nonneg t))
  unfold errCost refCost costAt
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ hy₀,
    mul_le_mul_of_nonneg_left hv hG,mul_le_mul_of_nonneg_left (add_le_add hx hy) ht,
    mul_le_mul_of_nonneg_right s.he hX,mul_nonneg ht hX,
    mul_nonneg (mul_nonneg ht hG) hX]

theorem Scales.separation (s : Scales l G t n X e Lc logC) (m : ℕ)
    {ref H₀ : ℝ} (h : H₀ ≤ ref + (l+G+t)*n) (hv : v ≤ b + n*logC)
    (hm : 100*X ≤ log (m+1)) (hm' : log (m+1) ≤ 100*X+1) :
    upperTotal m l G t H₀ Lc v (errCost l G t X b ref) + 1 <
      ref - t^2*X - (l+G+t)*n + m*H₀ +
        width (tri l G t)*log (m+1) + (1+l+G)*b := by
  obtain ⟨hcost,h₁,h₂,h₃,h₄⟩ := s.parts
  have ht := s.ht
  have hX := s.hX
  have hlog : 0 ≤ log ((m:ℝ)+1) := by linarith only [hm,hX]
  have ht2 : t^2 ≤ 1 := by nlinarith only [ht,s.ht']
  have hgain := mul_le_mul_of_nonneg_right (detour s.hl s.hl' s.hG ht2) hlog
  have hdet := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
  have hl := s.hl
  have hG := s.hG
  have hpacket := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+l+G by positivity)
  dsimp only [upperTotal]
  rw [← lt_sub_iff_add_lt,← lt_sub_iff_add_lt,max_lt_iff]
  constructor
  · linarith only [hcost,h₁,h₂,hgain,hdet,hpacket,h]
  · have hw := mul_le_mul_of_nonneg_right (width_sites_le hl hG ht) hlog
    unfold common at hw
    unfold errCost
    linarith only [h₁,h₂,h₃,h₄,hgain,hdet,hw,s.ht',
      mul_le_mul_of_nonneg_left hm' ht,mul_nonneg ht hX]

lemma word_log {m : ℕ} (hm : exp (100*X) ≤ (m:ℝ)+1)
    (hm' : (m:ℝ)+1 ≤ 2*exp (100*X)) :
    100*X ≤ log (m+1) ∧ log (m+1) ≤ 100*X+1 := by
  have hm₁ : 0 < (m:ℝ)+1 := by positivity
  have h := log_le_log hm₁ hm'
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
  have hp := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  exact ⟨(le_log_iff_exp_le hm₁).mpr hm,by linarith only [h,hp]⟩

end Singmaster.Growing.Price
