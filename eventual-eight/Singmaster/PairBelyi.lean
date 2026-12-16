module
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial

/-! Two polynomial maps with a separated critical value: rational
Belyi reduction and the exact strict degree saving. -/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Pair
open Polynomial OAI.NumberTheory.Vojta.Unbounded

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosure ℚ K]

private theorem strict_bound {d e r u v h j m : ℕ}
    (hde : d < e) (hm : 0 < m) (hr : u+v=r+1)
    (hh : h+(e-1)=u*e) (hj : j+m=v*d) :
    h*d+j*e < r*d*e := by
  have hh' : h+e=u*e+1 := by omega
  have he : d < m*e := hde.trans_le (Nat.le_mul_of_pos_left e hm)
  have eq : h*d+j*e+m*e = r*d*e+d := by
    have ha := congrArg (fun z => z*d) hh'
    have hb := congrArg (fun z => z*e) hj
    have hc := congrArg (fun z => z*d*e) hr
    nlinarith only [ha,hb,hc]
  omega

private theorem assemble {f g R S T H J : ℚ[X]} {r s t : ℕ}
    (hr : R*(R-1) ∣ (S*T)^r) (hh : S.comp g ∣ H^s) (hj : T.comp f ∣ J^t) :
    ∃ m : ℕ, ∃ U V W : ℚ[X], ∀ x y z : ℚ, f.eval x=z → g.eval y=z →
      (H.eval y * J.eval x)^m = R.eval z*(R.eval z-1)*(U.eval x*V.eval y*W.eval z) := by
  obtain ⟨U,hU⟩ := hj.trans (pow_dvd_pow J (le_max_right s t))
  obtain ⟨V,hV⟩ := hh.trans (pow_dvd_pow H (le_max_left s t))
  obtain ⟨W,hW⟩ := hr
  refine ⟨max s t * r, U^r,V^r,W,?_⟩
  intro x y z hx hy
  have hv : H.eval y^(max s t) = S.eval z * V.eval y := by
    rw [← eval_pow,hV,eval_mul,eval_comp,hy]
  have hu : J.eval x^(max s t) = T.eval z * U.eval x := by
    rw [← eval_pow,hU,eval_mul,eval_comp,hx]
  have hw : (S.eval z*T.eval z)^r = R.eval z*(R.eval z-1)*W.eval z := by
    rw [← eval_mul,← eval_pow,hW,eval_mul,eval_mul,eval_sub,eval_one]
  rw [pow_mul,mul_pow,hv,hu,eval_pow,eval_pow,
    show S.eval z*V.eval y*(T.eval z*U.eval x) = S.eval z*T.eval z*(U.eval x*V.eval y) by ring,
    mul_pow,hw,mul_pow]
  ring

private theorem right_factor {S g : ℚ[X]} (hs : S ≠ 0)
    (hg : 2 ≤ g.natDegree)
    (hcrit : ∀ v : K, aeval v (derivative g)=0 → aeval (aeval v g) S=0) :
    0 < (S.comp g).natDegree := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have hder : 0 < (derivative g).natDegree := by rw [natDegree_derivative]; omega
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_aeval_eq_zero K (derivative g)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hder))
  have hz := hcrit v hv
  rw [natDegree_comp]
  apply Nat.mul_pos _ (by omega)
  by_contra! h
  have hc := degree_le_zero_iff.mp (natDegree_eq_zero_iff_degree_le_zero.mp (Nat.eq_zero_of_le_zero h))
  rw [hc,aeval_C] at hz
  have := (algebraMap ℚ K).injective (hz.trans (map_zero _).symm)
  exact hs (hc.trans (by rw [this,map_zero]))

/-- Separation of one finite critical value suffices. No disjointness
of all finite critical values is needed. -/
public theorem marked {f g : ℚ[X]} (hf : 2 ≤ f.natDegree) (he : f.natDegree < g.natDegree)
    (sep : ∃ u : K, aeval u (derivative f)=0 ∧
      ∀ v : K, aeval v (derivative g)=0 → aeval v g ≠ aeval u f) :
    ∃ R H J : ℚ[X], 0 < R.natDegree ∧ H ≠ 0 ∧ J ≠ 0 ∧
      (∃ m : ℕ, ∃ U V W : ℚ[X], ∀ x y z : ℚ, f.eval x=z → g.eval y=z →
        (H.eval y * J.eval x)^m = R.eval z*(R.eval z-1)*(U.eval x*V.eval y*W.eval z)) ∧
      H.natDegree*f.natDegree+J.natDegree*g.natDegree < R.natDegree*f.natDegree*g.natDegree := by
  classical
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨u,hu,hsep⟩ := sep
  let c := aeval u f
  let T := minpoly ℚ c
  let M := minpoly ℚ u
  have hc := Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) c
  have hT : 0 < T.natDegree := minpoly.natDegree_pos hc.isIntegral
  have hM : 0 < M.natDegree := minpoly.natDegree_pos
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) u).isIntegral
  let Z := (derivative g).aroots K
  obtain ⟨R,E,hR,hE,_,hpow,hmarks⟩ :=
    exists_belyi (insert c (Z.toFinset.image (fun v => aeval v g)))
  have hcE : aeval c E = 0 := hmarks c (Finset.mem_insert_self ..)
  obtain ⟨S,hST⟩ : T ∣ E := minpoly.dvd ℚ c hcE
  rw [mul_comm] at hST
  have hS : S ≠ 0 := left_ne_zero_of_mul (hST ▸ ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega))
  have hg : 2 ≤ g.natDegree := by omega
  have hcrit (v : K) (hv : aeval v (derivative g)=0) : aeval (aeval v g) S = 0 := by
    have hT' : aeval (aeval v g) T ≠ 0 := by
      intro hz
      obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root hc hz
      exact hsep (σ v) (by rw [aeval_algHom_apply,hv,map_zero]) (by rw [aeval_algHom_apply];exact hσ)
    have hvZ : v ∈ Z.toFinset := by
      rw [Multiset.mem_toFinset]
      exact mem_aroots.mpr ⟨derivative_ne_zero.mpr (by omega),hv⟩
    have hE' := hmarks (aeval v g) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun v => aeval v g) hvZ))
    rw [hST,map_mul] at hE'
    exact (mul_eq_zero.mp hE').resolve_right hT'
  have ha := right_factor hS hg hcrit
  have hb : 0 < (T.comp f).natDegree := by
    rw [natDegree_comp]; exact Nat.mul_pos hT (by omega)
  have hdf : M ∣ derivative f := minpoly.dvd ℚ u hu
  have hMf : M ∣ T.comp f := minpoly.dvd ℚ u (by rw [aeval_comp]; exact minpoly.aeval ℚ c)
  obtain ⟨H,hH,hHp⟩ := Belyi.quotient (K:=K) ha
    (show derivative g ∣ derivative (S.comp g) by rw [derivative_comp]; exact dvd_mul_right ..)
    (fun v hv => by rw [aeval_comp]; exact hcrit v hv)
  obtain ⟨J,hJ,hJp⟩ := Belyi.quotient (K:=K) hb
    (show M ∣ derivative (T.comp f) by rw [derivative_comp]; exact hdf.trans (dvd_mul_right ..))
    (fun v hv => zero_dvd_iff.mp (hv ▸ map_dvd (aeval v) hMf))
  rw [mul_comm] at hH hJ
  have hH' : H ≠ 0 := left_ne_zero_of_mul (hH ▸ ne_zero_of_natDegree_gt ha)
  have hJ' : J ≠ 0 := left_ne_zero_of_mul (hJ ▸ ne_zero_of_natDegree_gt hb)
  rw [hST] at hpow
  refine ⟨R,H,J,hR,hH',hJ',assemble hpow hHp hJp,?_⟩
  have hi := congrArg natDegree hH
  have hj := congrArg natDegree hJ
  rw [hST,natDegree_mul hS (ne_zero_of_natDegree_gt hT)] at hE
  rw [natDegree_comp,natDegree_mul hH' (derivative_ne_zero.mpr (by omega)),natDegree_derivative] at hi
  rw [natDegree_comp,natDegree_mul hJ' (ne_zero_of_natDegree_gt hM)] at hj
  exact strict_bound he hM hE hi.symm hj.symm

end Singmaster.Pair
