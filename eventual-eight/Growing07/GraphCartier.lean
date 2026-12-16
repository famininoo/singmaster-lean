import Growing07.GraphPath
import OAI.NumberTheory.ABC.Decoder.PacketCartier

/-!
The use of Cartier.lower is adapted from OpenAI/math ABC/Decoder/PacketLine
(Apache-2.0; see OAI-LICENSE.txt). We use arbitrary polynomial graph paths,
a weighted one-axis parameter, and the full-increment lemma.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open scoped Classical
variable {σ K : Type*} [CommRing K] {p s E D : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]

omit [NeZero s] [Fintype σ] in
theorem axis_degree (hE : 0 < E) {f : Axis σ s K}
    (hf : Deg (axisWt E) (D:ℝ) f) (m : Slot σ s →₀ ℕ) :
    ((optionEquivRight K (Slot σ s) f).coeff m).natDegree ≤ E * D := by
  have h : (E:ℝ) • axisWt (σ:=σ) (s:=s) E =
      fun j => Option.elim j 1 (fun _ => (0:ℝ)) := by
    funext i
    cases i <;> simp [axisWt,hE.ne']
  have hs := hf.scaled (Nat.cast_nonneg E)
  rw [h,←Nat.cast_mul] at hs
  exact option_degree_coarse (fun _ => le_rfl) hs m

variable {u : ZMod p → G σ s (W p s (ZMod p))} {d : ℝ}
local notation "P₀" => (p:ℝ)^(s-1)
local notation "V" => largeMonomials σ s p ((D:ℝ)*P₀)
local notation "B" => smallMonomials σ s p (d*P₀)

def Extends (E : ℕ) (d : ℝ) (u : ZMod p → G σ s (W p s (ZMod p)))
    (t : ℤ) (z : ↥V → ZMod p) : Prop :=
  ∃ f : ↥V → Polynomial (ZMod p),
    (∀ v, (f v).natDegree ≤ E * D) ∧
    (∀ v, (f v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (j : ℕ), (fun v => (Polynomial.taylor (x : ZMod p) (f v)).coeff j)
      ∈ packetSpan V (smallMonomials σ s p ((d+(j:ℝ)+1)*P₀)) (u x)

theorem Path.generator (H : Path E u) (hE : 0 < E) (t : ℤ) (m : ↥B) :
    Extends (D:=D) E d u t ((actionMat V B (u t)).col m) := by
  let M (v : ↥V) := monomial v.val (1 : ZMod p)
  let f (v : ↥V) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval H.axes (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v),?_,?_,?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    rw [mul_assoc]
    have hMv : Deg (largeWt p) ((D*p^(s-1) : ℕ):ℝ) (M v) := by
      push_cast
      exact Deg.monomial (mem_largeMonomials.mp v.property)
    exact axis_degree hE (hMv.aeval H.degree) _
  · intro v
    have he : (fun i => aeval (fun j => Option.elim j (C (t:ZMod p)) X) (H.axes i)) =
        point (u t) := H.specialize _
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff,←AlgHom.comp_apply,comp_aeval,he]
    rfl
  · intro x j
    apply Cartier.taylor_coeff_lower_mem
    intro r hr
    obtain ⟨y,hy,hx⟩ := H.change (x:ZMod p)
    have he : (fun i => aeval (fun j => Option.elim j
        (C (x:ZMod p)+X none) (fun v => X (some v))) (H.axes i)) =
        get (normal (map (W.map C) (u x) * y)) := hx
    simp only [f,optionEquivRight_taylor_coeff,optionEquivRight_coeff_coeff,
      ←AlgHom.comp_apply,comp_aeval,he]
    refine jet_mem V (u x) jetWt_nonneg hy _ ?_
    unfold jetWt
    rw [weight_option]
    have hm := mem_smallMonomials.mp m.property
    have hb : (r:ℝ) ≤ (j+1:ℝ)*P₀ := by exact_mod_cast hr.le
    linarith only [hm,hb]

theorem Path.interpolate (H : Path E u) (hE : 0 < E) (t : ℤ) {z : ↥V → ZMod p}
    (hz : z ∈ packetSpan V B (u t)) : Extends E d u t z := by
  rw [packetSpan,Matrix.range_mulVecLin] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m,rfl⟩ := hy
    exact H.generator hE t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x j => ?_⟩
    simp only [map_zero,Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w,hd,he,hw⟩ := ih
    obtain ⟨w',hd',he',hw'⟩ := ih'
    refine ⟨fun v => w v + w' v,fun v => ?_,by simp [he,he'],fun x j => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add,Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x j) (hw' x j)
  | smul r y _ ih =>
    obtain ⟨w,hd,he,hw⟩ := ih
    refine ⟨fun v => r • w v,fun v => ?_,by simp [Polynomial.eval_smul,he],fun x j => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul,Polynomial.coeff_smul]
      exact Submodule.smul_mem _ _ (hw x j)

theorem Path.interpolate_field (H : Path E u) (hE : 0 < E) (t : ZMod p)
    {z : ↥V → ZMod p} (hz : z ∈ packetSpan V B (u t)) :
    ∃ f : ↥V → Polynomial (ZMod p),
      (∀ v, (f v).natDegree ≤ E * D) ∧
      (∀ v, (f v).eval t = z v) ∧
      ∀ (x : ZMod p) (j : ℕ), (fun v => (Polynomial.taylor x (f v)).coeff j)
        ∈ packetSpan V (smallMonomials σ s p ((d+(j:ℝ)+1)*P₀)) (u x) := by
  have ht : ((t.val:ℤ):ZMod p) = t := by simp
  obtain ⟨f,hf,hv,hj⟩ := H.interpolate (d:=d) hE (t.val:ℤ) (z:=z) (by rwa [ht])
  rw [ht] at hv
  exact ⟨f,hf,hv,fun x j => by simpa using hj (x.val:ℤ) j⟩

end Singmaster.Growing.Graph
