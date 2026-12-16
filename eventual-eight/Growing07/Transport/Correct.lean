import OAI.NumberTheory.ABC.Transport.HermiteMatrix
import Growing07.Transport.Leak

/-!
# Finite Hasse correction of the Hermite transport

This uses OpenAI's integral Hermite input basis (ABC.Transport.HermiteMatrix,
OAI math revision d8a83e95). Input mixing is at each node separately.
All corrections are Hasse derivatives, with no factorial denominators, so
the unit upper-triangular argument applies over fields of all characteristics.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport.Axis

open Polynomial Finset
open OAI.NumberTheory.ABC.Transport.Hermite

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m ν b : ℕ}

def corrector (b : ℕ) (w : ℕ → R) : R[X] →ₗ[R] R[X] :=
  ∑ l ∈ range b, w l • hasseDeriv l

def corrected (b : ℕ) (w : ℕ → R) (z : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample z (corrector b w (fundamental R j)) i

lemma corrector_apply (b : ℕ) (w : ℕ → R) (p : R[X]) :
    corrector b w p = ∑ l ∈ range b, w l • hasseDeriv l p := by
  simp only [corrector,LinearMap.sum_apply,LinearMap.smul_apply]

lemma corrector_coeff (b : ℕ) (w : ℕ → R) (p : R[X]) (k : ℕ) :
    (corrector b w p).coeff k = ∑ l ∈ range b, w l * ((k+l).choose l * p.coeff (k+l)) := by
  simp only [corrector_apply, finsetSum_coeff, coeff_smul, hasseDeriv_coeff,smul_eq_mul]

lemma corrector_ker {w : ℕ → R} (hb : 0 < b) (hw : w 0 = 1) :
    LinearMap.ker (corrector b w) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have hz := corrector_coeff b w p p.natDegree
  rw [hp,coeff_zero,Finset.sum_eq_single_of_mem 0 (mem_range.mpr hb)] at hz
  · apply leadingCoeff_eq_zero.mp
    simpa [hw] using hz.symm
  · intro l _ hl
    simp [coeff_eq_zero_of_natDegree_lt (n:=p.natDegree+l) (p:=p) (by omega)]

lemma corrector_degree (b : ℕ) (w : ℕ → R) {p : R[X]} {d : ℕ} (h : p.degree < d) :
    (corrector b w p).degree < d := by
  rw [degree_lt_iff_coeff_zero] at h ⊢
  intro k hk
  rw [corrector_coeff]
  exact Finset.sum_eq_zero fun l _ => by simp [h (k+l) (by omega)]

lemma corrected_det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (z : K) {w : ℕ → K} (hb : 0 < b) (hw : w 0 = 1) :
    (corrected (m:=m) (ν:=ν) b w z).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  have hv := det_ne_zero (ν:=ν) hinj (0:K)
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff] at hv ⊢
  change LinearIndependent K (sampleLT 0 ∘ v) at hv
  have hv' : LinearIndependent K v := LinearIndependent.of_comp _ hv
  let T : degreeLT K (m*ν) →ₗ[K] degreeLT K (m*ν) := (corrector b w).restrict
    (fun _ hp => mem_degreeLT.mpr (corrector_degree b w (mem_degreeLT.mp hp)))
  have hk : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    have a := congrArg (fun x : degreeLT K (m*ν) => x.val) hp
    change corrector b w p.val = 0 at a
    exact LinearMap.ker_eq_bot'.mp (corrector_ker hb hw) p.val a
  change LinearIndependent K (sampleLT z ∘ T ∘ v)
  exact (hv'.map' T hk).map' (sampleLT z) (ker_sampleLT hinj z)

lemma corrected_map (f : R →+* S) (b : ℕ) (w : ℕ → R) (z : R) :
    (corrected (m:=m) (ν:=ν) b w z).map f = corrected b (f ∘ w) (f z) := by
  ext i j
  simp only [corrected,Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor,corrector_apply,Polynomial.map_sum,Polynomial.map_smul, ← hasseDeriv_map,
    fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast f, map_C,Function.comp_apply]

lemma corrected_det_of_map (f : R →+* K)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (z : R) {w : ℕ → R} (hb : 0 < b) (hw : w 0 = 1) :
    (corrected (m:=m) (ν:=ν) b w z).det ≠ 0 := by
  intro hz
  apply corrected_det_ne_zero (ν:=ν) hinj (f z) (w:=f ∘ w) hb (by simp [hw])
  rw [← corrected_map]
  change (f.mapMatrix _).det = 0
  rw [← f.map_det,hz,map_zero]

lemma eval_trunc {δ : R} (hδ : δ ^ b = 0) (p : R[X]) :
    eval δ p = ∑ l ∈ range b, p.coeff l * δ^l := by
  rw [eval_eq_sum_range]
  rcases le_total (p.natDegree+1) b with h|h
  · refine Finset.sum_subset (range_mono h) fun l _ hl => ?_
    rw [mem_range] at hl
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  · symm
    refine Finset.sum_subset (range_mono h) fun l _ hl => ?_
    rw [mem_range] at hl
    rw [pow_eq_zero_of_le (le_of_not_gt hl) hδ, mul_zero]

lemma corrector_eq_taylor {δ : R} (hδ : δ^b = 0) {w : ℕ → R}
    (hw : ∀ l < b, w l = δ^l) (p : R[X]) :
    corrector b w p = taylor δ p := by
  ext k
  rw [corrector_coeff,taylor_coeff,eval_trunc hδ]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hw l (mem_range.mp hl),hasseDeriv_coeff,Nat.add_comm l k,
    Nat.choose_symm_add,mul_comm]

lemma corrected_eq_matrix {z z' : R} (h : (z'-z)^b = 0) {w : ℕ → R}
    (hw : ∀ l < b, w l = (z'-z)^l) :
    corrected (m:=m) (ν:=ν) b w z = matrix z' := by
  ext i j
  simp only [corrected,Matrix.of_apply,matrix,sample_apply,
    corrector_eq_taylor h hw,taylor_taylor]
  rw [show z + i.1.val + (z'-z) = z' + i.1.val by ring]

lemma corrected_simulate (f : R →+* S) {z z' : R} (h : (f (z'-z))^b = 0)
    {w : ℕ → R} (hw : ∀ l < b, f (w l) = f (z'-z)^l) :
    (corrected (m:=m) (ν:=ν) b w z).map f = (matrix z').map f := by
  rw [corrected_map,matrix_map]
  apply corrected_eq_matrix
  · rwa [← _root_.map_sub]
  · simpa [Function.comp_def, _root_.map_sub] using hw

lemma taylor_hasse_coeff (p : R[X]) (z : R) (r l : ℕ) :
    (taylor z (hasseDeriv l p)).coeff r =
      ((r+l).choose l : R) * (taylor z p).coeff (r+l) := by
  rw [taylor_coeff,taylor_coeff]
  have h := LinearMap.congr_fun (hasseDeriv_comp (R:=R) r l) p
  rw [LinearMap.comp_apply,LinearMap.smul_apply] at h
  rw [h,eval_smul,nsmul_eq_mul,Nat.choose_symm_add]

lemma corrected_apply (b : ℕ) (w : ℕ → R) (z : R) (i j : Slot m ν) :
    corrected b w z i j =
      ∑ l ∈ range b, (w l * ((i.2.val+l).choose l:R)) *
        (taylor (z+i.1.val) (fundamental R j)).coeff (i.2.val+l) := by
  simp only [corrected, Matrix.of_apply, sample_apply, corrector_apply, _root_.map_sum,
    _root_.map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul,
    taylor_hasse_coeff, mul_assoc]

end Singmaster.Growing.Transport.Axis
