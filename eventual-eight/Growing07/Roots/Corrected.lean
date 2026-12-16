import Growing07.Roots.Channel

/-! A *single* list of simultaneous correction coefficients per auxiliary
label, valid for all matching places and all true labels.  No coefficient
is chosen by reference to a matching place or a true label.  The exponent
in the residue-ideal hypothesis incorporates ramification. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

open NumberField OAI.NumberTheory.Transcendence.Arith
open Probes (Labels)

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)
variable {K : Type*} [Field K] [NumberField K]
variable {W : Type*} [CommRing W]
local notation "φ" => Int.castRingHom (𝓞 K)

def branch (j : ι) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) :
    ℕ → (ZMod (D.ℓ j ^ b))[X] :=
  if inv then onW (D.a i) (D.ℓ j ^ b) b e l ((D.S i).base 0).D₁
    ((D.S i).aux (D.coprime j) 0 0).D₁
  else onX (D.a i) (D.ℓ j ^ b) e l

def poly (j : ι) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) : ℤ[X] :=
  if l = 0 then 1
  else correct (D.a i) (D.U i) b ((D.S i).sim (D.coprime j)) (D.branch j i b e inv l)

def weight (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) : 𝓞 K :=
  ((D.poly w.1 i b e inv l).map φ).eval (D.xi w i)

abbrev coeffX (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) : ℕ → 𝓞 K :=
  D.weight w i b e false
abbrev coeffW (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) : ℕ → 𝓞 K :=
  D.weight w i b e true

@[simp] theorem weight_zero (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) :
    D.weight w i b e inv 0 = 1 := by simp [weight,poly]

variable (j : ι) (i : Fin 2) (hs : D.Splits K) (v : FinPlace K)
variable (hv : v.resPrime.val = D.ℓ j) (u : Labels D.U)
variable (b : ℕ) (f : 𝓞 K →+* W) (hf : (v.asIdeal ^ v.e)^b ≤ RingHom.ker f)
variable (e : ℤ)
local notation "w₀" => D.matchAt j hs v hv u

include hf in
theorem units_at (x : 𝓞 K) (hx : x ∉ v.asIdeal) : IsUnit (f x) := by
  obtain ⟨y,z,hz,he⟩ := Ideal.IsMaximal.exists_inv_pow v.asIdeal hx (v.e*b)
  rw [pow_mul] at hz
  apply IsUnit.of_mul_eq_one_right (f y)
  have h := congrArg f he
  rw [map_add,map_mul,RingHom.mem_ker.mp (hf hz),add_zero,map_one] at h
  exact h

include hf hs hv in
theorem units_true :
    IsUnit (f (D.trueDen u i)) := by
  apply units_at v b f hf
  have h := D.match_unit j i hs v hv u 0 0
  apply residue_nonmem v.asIdeal _ h
  have hle : (v.asIdeal^v.e)^D.r ≤ v.asIdeal :=
    (Ideal.pow_le_self D.hr.ne').trans (Ideal.pow_le_self v.e_pos.ne')
  exact hle (D.match_D j i hs v hv u 0 0)

include hf in
theorem units_aux : IsUnit (f (D.den w₀ i)) :=
  units_at v b f hf _ (D.match_unit j i hs v hv u 0 0)

include hv hf in
theorem lift_ring :
    ∃ ψ : ZMod (D.ℓ j ^ b) →+* W, ψ.comp (red (D.ℓ j ^ b)) = f.comp φ := by
  have hm := prime_power_mem v hv b
  rw [pow_mul] at hm
  have hz := RingHom.mem_ker.mp (hf hm)
  rw [map_natCast] at hz
  exact ⟨ZMod.castHom (ringChar.dvd hz) W,RingHom.ext_int _ _⟩

include hf in
theorem nil_X :
    (f (D.xi w₀ i) - f (node (D.a i) (u i).val))^b = 0 := by
  rw [← _root_.map_sub,←map_pow]
  exact RingHom.mem_ker.mp (hf (Ideal.pow_mem_pow
    (Ideal.pow_le_self D.hr.ne' (D.match_x j i hs v hv u)) b))

include hf in
theorem nil_D :
    (f (D.den w₀ i) - f (D.trueDen u i))^b = 0 := by
  rw [← _root_.map_sub,←map_pow]
  exact RingHom.mem_ker.mp (hf (Ideal.pow_mem_pow
    (Ideal.pow_le_self D.hr.ne' (D.match_D j i hs v hv u 0 0)) b))

include hf in
theorem nil_shift_X :
    ((e:W) * f (node (D.a i) (u i).val) - e * f (D.xi w₀ i)) ^ b = 0 := by
  rw [←mul_sub,mul_pow,←neg_sub,neg_pow,D.nil_X j i hs v hv u b f hf,mul_zero,mul_zero]

include hf in
theorem nil_shift_W :
    ((e:W) * Ring.inverse (f (D.trueDen u i)) - e * Ring.inverse (f (D.den w₀ i)))^b = 0 := by
  have hu := D.units_true j i hs v hv u b f hf
  have hv' := D.units_aux j i hs v hv u b f hf
  rw [←mul_sub,Ring.inverse_sub_inverse (iff_of_true hu hv'),mul_pow,mul_pow,mul_pow,
    D.nil_D j i hs v hv u b f hf,mul_zero,zero_mul,mul_zero]

private theorem reduce_root (w : D.Label K) :
    (((D.S i).sim (D.coprime w.1)).map (f.comp φ)).eval (f (D.xi w i)) = 0 := by
  rw [← Polynomial.map_map,eval_map_apply,D.eval_zero,map_zero]

include hf in
theorem weight_X (l : ℕ) :
    f (D.coeffX w₀ i b e l) =
      ((e:W) * f (node (D.a i) (u i).val) - e * f (D.xi w₀ i)) ^ l := by
  by_cases hl : l = 0
  · simp only [hl,coeffX,weight_zero,map_one,pow_zero]
  obtain ⟨ψ,hψ⟩ := D.lift_ring j v hv b f hf
  let : Fact (D.ℓ j).Prime := ⟨D.hp j⟩
  have hcast (z : ℤ) : ψ (red (D.ℓ j ^ b) z) = f z := DFunLike.congr_fun hψ z
  have hroot := D.reduce_root i f w₀
  rw [← hψ] at hroot
  have hnil := D.nil_X j i hs v hv u b f hf
  rw [← hcast] at hnil
  have he := correct_X ψ ((D.S i).good_power (D.hp j) (D.hbad j i) b) (u i).isLt hroot hnil e l
  rw [hψ,←Polynomial.map_map,eval_map_apply,hcast,hcast,map_intCast f e,mul_sub] at he
  rw [coeffX,weight,poly,ite_eq_right hl,branch]
  exact he

include hf in
theorem weight_W (l : ℕ) :
    f (D.coeffW w₀ i b e l) =
      ((e:W) * Ring.inverse (f (D.trueDen u i)) - e * Ring.inverse (f (D.den w₀ i)))^l := by
  by_cases hl : l = 0
  · simp only [hl,coeffW,weight_zero,map_one,pow_zero]
  obtain ⟨ψ,hψ⟩ := D.lift_ring j v hv b f hf
  let : Fact (D.ℓ j).Prime := ⟨D.hp j⟩
  have hcast (z : ℤ) : ψ (red (D.ℓ j ^ b) z) = f z := DFunLike.congr_fun hψ z
  have hroot := D.reduce_root i f w₀
  rw [← hψ] at hroot
  have hnil := D.nil_X j i hs v hv u b f hf
  rw [← hcast] at hnil
  have he := (D.S i).all_matches_W (D.coprime j) D.hr (D.hbad j i) (u i).isLt
    ψ hroot hnil e l 0 0
  rw [hψ,←Polynomial.map_map,eval_map_apply,hcast,hcast,map_intCast f e,
    ←Polynomial.map_map,eval_map_apply,mul_sub] at he
  rw [coeffW,weight,poly,ite_eq_right hl,branch]
  exact he

theorem degree_poly (inv : Bool) (l : ℕ) :
    (D.poly j i b e inv l).natDegree < 3*D.U i := by
  unfold poly
  split
  · rw [natDegree_one]; exact Nat.mul_pos (by decide) (D.hU i)
  by_cases hb : b = 0
  · subst b
    have h : Subsingleton (ZMod (D.ℓ j ^ 0)) := by rw [pow_zero]; infer_instance
    have h₀ (P : (ZMod (D.ℓ j ^ 0))[X]) : P = 0 := Subsingleton.elim _ _
    rw [correct]
    apply (degree_smallLift _).trans_lt
    rw [h₀ (_ %ₘ _),natDegree_zero]
    exact Nat.mul_pos (by decide) (D.hU i)
  have h : 1 < D.ℓ j ^ b := one_lt_pow₀ (D.hp j).one_lt hb
  let : Fact (1 < D.ℓ j ^ b) := ⟨h⟩
  have hd := (D.S i).degree_sim (D.coprime j) (D.hU i)
  exact (correct_degree _ _ _ ((D.S i).monic_sim (D.coprime j) (D.hU i))
    (by rw [hd]; exact Nat.mul_pos (by decide) (D.hU i)) _).trans_eq hd

theorem ul1_poly (inv : Bool) (l : ℕ) :
    ul1 (D.poly j i b e inv l) ≤ (3:ℝ) * D.U i * (D.ℓ j:ℝ)^b := by
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=3),← Nat.cast_mul]
  apply ul1_le_of_coeff (D.degree_poly j i b e inv l)
  intro q _
  unfold poly
  split
  · apply (coeff_le_ul1 _ _).trans
    rw [ul1_one]
    exact one_le_pow₀ (by exact_mod_cast (D.hp j).one_lt.le)
  let : NeZero (D.ℓ j ^ b) := ⟨pow_ne_zero _ (D.hp j).ne_zero⟩
  have h := correct_bounds (D.a i) (D.U i) b ((D.S i).sim (D.coprime j))
    (D.branch j i b e inv l) q
  rw [abs_of_nonneg (by exact_mod_cast h.1)]
  exact_mod_cast h.2.le

theorem weight_bound (w : D.Label K) (inv : Bool) (l : ℕ) (σ : 𝓞 K →+* ℂ) :
    ‖σ (D.weight w i b e inv l)‖ ≤
      3 * (D.U i:ℝ) * (D.ℓ w.1:ℝ)^b * (1 + ‖σ (D.xi w i)‖) ^ (3*D.U i) := by
  rw [weight,←eval_map_apply,Polynomial.map_map,
    RingHom.ext_int (σ.comp φ) (Int.castRingHom ℂ)]
  apply (norm_eval_le _ (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left zero_le_one) (D.degree_poly _ _ _ _ _ _).le).trans
  exact mul_le_mul_of_nonneg_right (D.ul1_poly _ _ _ _ _ _) (by positivity)

end Plan

end Singmaster.Growing.Roots
