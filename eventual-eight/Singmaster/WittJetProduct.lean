import Singmaster.WittJetFactor
import Singmaster.WittBound
import OAI.NumberTheory.ABC.Witt.Eval

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [DecidableEq σ] [CommRing K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {S : Set (σ → W p s K)} {m : σ → ℕ} {i : σ}
variable {a b t : ℕ} {r d e : ℝ} {f g : WP σ s K}

namespace JetFactor

theorem mul (hf : JetFactor S m i a r d f) (hg : JetFactor S m i b r e g) :
    JetFactor S m i (a+b) r (d+e) (f*g) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨F*G,hF.mul hG,?_⟩
  intro z hz
  have h := (hf z hz).mul (hg z hz)
  rw [mul_mul_mul_comm, ← pow_add] at h
  exact h

theorem pow (hf : JetFactor S m i b r d f) (n : ℕ) :
    JetFactor S m i (b*n) r (n*d) (f^n) := by
  obtain ⟨F,hF,hf⟩ := hf
  refine ⟨F^n,hF.pow n,?_⟩
  intro z hz
  have h := (hf z hz).pow n
  rwa [mul_pow, ← pow_mul] at h

/-- Lowering the requested factor degree only requires multiplying the
witness by the missing base power. -/
theorem weaken (hf : JetFactor S m i b r d f) (hab : a ≤ b) (hi : 1 ≤ m i) :
    JetFactor S m i a r (d+b) f := by
  obtain ⟨F,hF,hf⟩ := hf
  let X₀ : WP σ s K := X (i,(0:Fin s))
  have hX : WBox p m 1 X₀ := by
    simpa [X₀, base_wx] using (WBound.wx (p := p) (s := s) (K := K) i hi).base (show (0:ℝ) ≤ 1 by norm_num)
  have hde : ((b-a : ℕ):ℝ)*1+d ≤ d+(b:ℝ) := by
    have hh : ((b-a : ℕ):ℝ) ≤ (b:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith
  refine ⟨X₀^(b-a)*F, ((hX.pow (b-a)).mul hF).mono hde, ?_⟩
  intro z hz
  change Jet z r f (X₀^a * (X₀^(b-a)*F))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
  exact hf z hz

theorem of_box (hf : WBox p m d f) : JetFactor S m i 0 r d f := by
  refine ⟨f,hf,fun z _ => Jet.of_eq ?_⟩
  simp

theorem base_pow (S : Set (σ → W p s K)) (m : σ → ℕ) (i : σ) (b : ℕ) (r : ℝ) :
    JetFactor S m i b r 0 ((X (i,(0:Fin s)) : WP σ s K)^b) :=
  ⟨1,WBox.one le_rfl,fun _ _ => Jet.of_eq (mul_one _).symm⟩

theorem sub (hf : JetFactor S m i b r d f) (hg : JetFactor S m i b r d g) :
    JetFactor S m i b r d (f-g) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨F-G,by simpa only [sub_eq_add_neg] using hF.add hG.neg,?_⟩
  intro z hz
  rw [mul_sub]
  exact (hf z hz).sub (hg z hz)

theorem mul_weaken (hf : JetFactor S m i a r d f) (hg : JetFactor S m i b r e g)
    (hi : 1 ≤ m i) (ht : t ≤ a+b) :
    JetFactor S m i t r ((d+e)+(a+b:ℕ)) (f*g) :=
  (hf.mul hg).weaken ht hi

end JetFactor
end Singmaster
