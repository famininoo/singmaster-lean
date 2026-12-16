import Growing07.Roots.Precision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Local matching for every maximal ideal, without passing to a completion.
For a split table the unique root on a neighbourhood of a simple node
inherits the full precision of the node by unit cancellation. -/

set_option autoImplicit false

noncomputable section
namespace Singmaster.Growing.Roots
open Polynomial Finset

section Local
variable {R : Type*} [CommRing R] {x y : R} (I : Ideal R)

theorem residue_unit [I.IsMaximal] (hx : x ∉ I) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (I^n) x) := by
  obtain ⟨z,i,hi,he⟩ := Ideal.IsMaximal.exists_inv_pow I hx n
  apply IsUnit.of_mul_eq_one_right (Ideal.Quotient.mk (I^n) z)
  have hh := congrArg (Ideal.Quotient.mk (I^n)) he
  rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hi,add_zero,map_one] at hh
  exact hh

theorem cancel_pow [I.IsMaximal] {n : ℕ} (hy : y ∉ I) (h : x*y ∈ I^n) : x ∈ I^n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul] at h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (residue_unit I hy n).mul_right_cancel (h.trans (zero_mul _).symm)

theorem residue_nonmem (hxy : x-y ∈ I) (hx : x ∉ I) : y ∉ I := by
  intro hy
  exact hx (by simpa only [sub_add_cancel] using I.add_mem hxy hy)

theorem int_to_residue {M : ℕ} (hm : (M:R) ∈ I) :
    ∃ ψ : ZMod M →+* R ⧸ I, ψ.comp (red M) = (Ideal.Quotient.mk I).comp (Int.castRingHom R) := by
  have h : (M:R ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  exact ⟨ZMod.castHom (ringChar.dvd h) _, RingHom.ext_int _ _⟩

theorem unit_avoids [I.IsMaximal] {M : ℕ} (hm : (M:R) ∈ I) {z : ℤ}
    (hz : IsUnit (red M z)) : (z:R) ∉ I := by
  obtain ⟨ψ,hψ⟩ := int_to_residue I hm
  have hu := (hz.map ψ).ne_zero
  change (ψ.comp (red M)) z ≠ 0 at hu
  rw [hψ,RingHom.comp_apply,Ne,Ideal.Quotient.eq_zero_iff_mem] at hu
  exact hu

theorem eval_residue {M : ℕ} (hm : (M:R) ∈ I) {P Q : ℤ[X]}
    (h : P.map (red M) = Q.map (red M)) {t : R} {z : ℤ} (ht : t - z ∈ I) :
    (P.map (Int.castRingHom R)).eval t - ((Q.eval z : ℤ) : R) ∈ I := by
  obtain ⟨ψ,hψ⟩ := int_to_residue I hm
  have hp : P.map ((Ideal.Quotient.mk I).comp (Int.castRingHom R)) =
      Q.map ((Ideal.Quotient.mk I).comp (Int.castRingHom R)) := by
    rw [← hψ,← Polynomial.map_map,← Polynomial.map_map,h]
  rw [← Ideal.Quotient.eq, ← eval_map_apply,Polynomial.map_map,hp,
    Ideal.Quotient.eq.mpr ht]
  exact eval_map_apply ((Ideal.Quotient.mk I).comp (Int.castRingHom R)) z

theorem split_root_mod [IsDomain R] [I.IsMaximal] {F : R[X]}
    (hf : F.Monic) (hs : F.Splits) (hx : F.eval x ∈ I) :
    ∃ t ∈ F.roots, t - x ∈ I := by
  rw [hs.eval_eq_prod_roots_of_monic hf, ← Ideal.Quotient.eq_zero_iff_mem,
    _root_.map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hx
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hz
  refine ⟨t,ht,?_⟩
  rw [← neg_sub]
  exact I.neg_mem (Ideal.Quotient.eq_zero_iff_mem.mp he)

theorem simple_factor {F : R[X]} {t : R} (ht : F.eval t = 0) (hne : (derivative F).eval x ∉ I)
    (htx : t-x ∈ I) :
    ∃ Q : R[X], F = (X-C t)*Q ∧ Q.eval x ∉ I := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show F.IsRoot t from ht)
  refine ⟨Q,hQ,?_⟩
  intro hmem
  apply hne
  rw [hQ,derivative_mul,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C]
  exact I.add_mem (I.mul_mem_left _ hmem)
    (I.mul_mem_right _ (by rw [← neg_sub]; exact I.neg_mem htx))

theorem simple_lift [IsDomain R] [I.IsMaximal] {n : ℕ} (hn : 0 < n) {F : R[X]}
    (hf : F.Monic) (hs : F.Splits) (hx : F.eval x ∈ I^n) (hd : (derivative F).eval x ∉ I) :
    ∃ t ∈ F.roots, t-x ∈ I^n ∧
      ∀ t' : R, F.eval t' = 0 → t'-x ∈ I → t' = t := by
  obtain ⟨t,ht,htx⟩ := split_root_mod I hf hs (Ideal.pow_le_self hn.ne' hx)
  obtain ⟨Q,hQ,hq⟩ := simple_factor I (isRoot_of_mem_roots ht) hd htx
  refine ⟨t,ht,?_,?_⟩
  · rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hx
    rw [← neg_sub]
    exact (I^n).neg_mem (cancel_pow I hq hx)
  · intro t' he ht'
    have he' : Q.eval t' ∉ I := by
      apply residue_nonmem I _ hq
      apply I.mem_of_dvd (sub_dvd_eval_sub _ _ _)
      rw [← neg_sub]
      exact I.neg_mem ht'
    rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right fun hzero =>
      he' (hzero ▸ I.zero_mem))

end Local


namespace Star
variable {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) [I.IsMaximal]
variable {G M a U m u n : ℕ} (S : Star a U) (h : G.Coprime M)
local notation "ι" => Int.castRingHom R

/-- Every translate matches a root, with full ramified precision. -/
theorem atIdeal [NeZero M] (hS : S.Good M) (hu : u < U) (hn : 0 < n)
    (hM : (M:R) ∈ I^n) (hs : ((S.sim h).map ι).Splits) :
    ∃ t ∈ ((S.sim h).map ι).roots, t - (node a u : R) ∈ I^n ∧
      ∀ t' : R, ((S.sim h).map ι).eval t' = 0 → t' - (node a u : R) ∈ I → t' = t := by
  have hU : 0 < U := Nat.zero_lt_of_lt hu
  have hzero : (node a u:R) - (node a u:R) ∈ I^n := by rw [sub_self]; exact (I^n).zero_mem
  have hl := eval_residue (I^n) hM (S.map_sim h) hzero
  rw [S.eval_F hu,Int.cast_zero,sub_zero] at hl
  refine simple_lift I hn ((S.monic_sim h hU).map ι) hs hl ?_
  have hd := congrArg derivative (S.map_sim h)
  rw [derivative_map,derivative_map] at hd
  rw [derivative_map]
  have hm : (M:R) ∈ I := Ideal.pow_le_self hn.ne' hM
  have hne := unit_avoids I hm (hS u hu)
  exact residue_nonmem I (by
    rw [← neg_sub]
    exact I.neg_mem (eval_residue I hm hd (Ideal.pow_le_self hn.ne' hzero))) hne

omit [IsDomain R] [I.IsMaximal] in
/-- Matching y-coordinate, in the same quotient as the root match. -/
theorem match_P [NeZero M] (hu : u < U) (hU : 0 < U) (hm : 3*U ≤ m)
    {N y : ℤ} (hN : red M N = (G:ZMod M)) (hy : (grid 0 m).eval (node a u) = N*y)
    {t : R} (hM : (M:R) ∈ I) (ht : t - (node a u : R) ∈ I) :
    ((S.P h hU hm).map ι).eval t - (y:R) ∈ I := by
  obtain ⟨ψ,hψ⟩ := int_to_residue I hM
  rw [← Ideal.Quotient.eq, ← eval_map_apply,Polynomial.map_map,← hψ,
    ← Polynomial.map_map,Ideal.Quotient.eq.mpr ht]
  have hcast (z : ℤ) : Ideal.Quotient.mk I (z:R) = ψ (red M z) :=
    (DFunLike.congr_fun hψ z).symm
  rw [hcast,hcast,eval_map_apply,S.eval_P_red h hU hm hu hN hy]

omit [IsDomain R] [I.IsMaximal] in
theorem match_D [NeZero M] (H H' : ℤ[X]) {t : R}
    (hM : (M:R) ∈ I) (ht : t - (node a u : R) ∈ I) :
    ((S.aux h H H').D₁.map ι).eval t -
      (((S.base H).D₁.eval (node a u) : ℤ) : R) ∈ I :=
  eval_residue I hM (S.aux_D₁ h H H') ht

omit [IsDomain R] in
theorem match_unit [NeZero M] (H H' : ℤ[X]) (hS : S.Good M) (hu : u < U)
    {t : R} (hM : (M:R) ∈ I) (ht : t - (node a u : R) ∈ I) :
    ((S.aux h H H').D₁.map ι).eval t ∉ I :=
  residue_nonmem I (by
    rw [← neg_sub]
    exact I.neg_mem (S.match_D I h H H' hM ht)) (unit_avoids I hM (S.base_unit hS hu H))

open scoped Classical in
/-- Keep all simple roots with nonzero denominator, not just a separate root
for each translate.  This set does not depend on a place or on chart signs. -/
def active (R : Type*) [CommRing R] [IsDomain R] : Finset R :=
  (((S.sim h).map (Int.castRingHom R)).roots.toFinset).filter fun t =>
    ((S.aux h 0 0).D₁.map (Int.castRingHom R)).eval t ≠ 0

theorem active_card (hU : 0 < U) : (S.active h R).card ≤ 3*U := by
  classical
  apply (card_filter_le _ _).trans
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map_le.trans (S.degree_sim h hU).le))

theorem aux_d_independent (H H' : ℤ[X]) :
    (S.aux h H H').D₁ = (S.aux h 0 0).D₁ := by
  simp only [aux, Chart.D₁, Chart.A]

theorem active_mem {t : R} (ht : t ∈ S.active h R) :
    ((S.sim h).map ι).eval t = 0 ∧
      ∀ H H', ((S.aux h H H').D₁.map ι).eval t ≠ 0 := by
  classical
  rw [active, mem_filter,Multiset.mem_toFinset] at ht
  refine ⟨isRoot_of_mem_roots ht.1,?_⟩
  intro H H'
  rw [S.aux_d_independent h H H']
  exact ht.2

theorem match_active [NeZero M] (hS : S.Good M) (hu : u < U) (hn : 0 < n)
    (hM : (M:R) ∈ I^n) (hs : ((S.sim h).map ι).Splits) :
    ∃ t ∈ S.active h R, t - (node a u : R) ∈ I^n ∧
      ∀ t' : R, ((S.sim h).map ι).eval t' = 0 → t' - (node a u : R) ∈ I → t' = t := by
  classical
  obtain ⟨t,ht,hx,he⟩ := S.atIdeal I h hS hu hn hM hs
  refine ⟨t,?_,hx,he⟩
  rw [active,mem_filter,Multiset.mem_toFinset]
  refine ⟨ht,?_⟩
  intro hz
  exact S.match_unit I h 0 0 hS hu (Ideal.pow_le_self hn.ne' hM)
    (Ideal.pow_le_self hn.ne' hx) (hz ▸ I.zero_mem)

end Star

end Singmaster.Growing.Roots
