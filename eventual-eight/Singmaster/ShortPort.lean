import Singmaster.ShortClose
import Singmaster.ShortCert
import Singmaster.ShortPoints
import Singmaster.CutOffer

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open Filter
open scoped Classical

/-- Interface of the sharpened slot lemma: a single choice s,q works for
all fixed short columns and all valid widths. -/
def NarrowScale (s q : ℕ) : Prop :=
  ∀ d k E n l η p t, ∀ [NeZero s] [Fact p.Prime], Site d k E n l η p s q t →
    ∃ F : WP (Fin 2) s (ZMod p), Narrow p q d n k l F

variable {ι : Type*} {d E k s q t p T : ℕ} {η ρ : ℝ} [NeZero s]
  (D : Roots.Plan ι k) (code : Extra d k E (t-200*q))
local notation "n₁" => D.l 1 + D.U 1
local notation "B" => t+200*q
local notation "C₀" => wProbeCost s q t
local notation "row" => (∑ i, D.θ^(Fin.val i)*D.d (code.a i))
local notation "Z" => truePoint (W p s (ZMod p)) D.a D.l D.U D.θ D.d
local notation "H" => code.reg (ZMod p) p s

set_option maxHeartbeats 900000 in
theorem certify_at [Fact p.Prime] (h : NarrowScale s q)
    (hs : Shape s q t D.N D.a D.l D.U η)
    (u : Site d k E n₁ D.l η p s q t)
    (hc : code.Ready D.θ D.N D.d)
    (hp : D.N < p) (hx : row < p) (hy : D.a 1+D.U 1 < p)
    (v : Labels D.U) :
    Raw D.l η B C₀ (code.Domain n₁) (Z v) := by
  obtain ⟨F,hF⟩ := h _ _ _ _ _ _ _ _ u
  refine u.of_narrow hF ?_ ?_
  · rw [truePoint,code.point_regG D.θ D.d D.N D.hd,map_natCast]
    intro h₀
    have hdiv := (CharP.cast_eq_zero_iff (ZMod p) p D.N).mp h₀
    exact (not_le_of_gt hp) (Nat.le_of_dvd hs.value_pos hdiv)
  · have he : (fun i => W.base ((wThrough H (Z v) ∘ sx) i)) =
        ![((row:ℕ) : ZMod p),((D.a 1+(v 1).val:ℕ):ZMod p)] := by
      apply _root_.funext
      rw [Fin.forall_fin_two]
      constructor
      · rw [Function.comp_apply,truePoint,code.point_regX,map_natCast]
        rfl
      · simp [Function.comp_apply,wThrough,truePoint,sx,Extra.reg,map_waeval_wx]
    rw [he]
    exact short_eval_multiplier (K:=ZMod p) (m:=d) (n:=D.l 1+D.U 1) (a:=row) (b:=D.a 1+(v 1).val)
      (A:=wElimCost s q) (p:=p) u.scale.elim_pos (show 0 < d by have := u.hd; omega) u.many u.prime hc.1
      ((D.ha 1).trans (Nat.le_add_right _ _)) hx (by have := (v 1).isLt; omega)

theorem certify (K : Type) [Field K] [NumberField K] (h : NarrowScale s q)
    (hs : Shape s q t D.N D.a D.l D.U η)
    (u : ∀ᶠ p : ℕ in atTop, Site d k E n₁ D.l η p s q t)
    (hw : Window B C₀ k T ρ)
    (hc : code.Ready D.θ D.N D.d)
    (ha : ∀ j, code.Ready (D.radix j) (D.G j) (D.digit j)) :
    Cert s q t k T ρ η D.a D.l D.U D.θ D.d
      (fun p [Fact p.Prime] => Cuts.domain D K s p) := by
  filter_upwards [u,eventually_gt_atTop row,eventually_gt_atTop (D.a 1 + D.U 1),
    eventually_largePrime (s:=s) (q:=q) (N:=D.N) (a:=D.a) (l:=D.l) (U:=D.U)]
    with p hu hx hy hp
  intro hprime
  apply hs.raw_certificate hp hw
  intro v
  obtain ⟨F,L,h₀,h₁,h₂,h₃,h₄⟩ := certify_at D code h hs hu hc hp.1 hx hy v
  refine ⟨F,L,h₀,h₁,h₂,h₃,fun z hz => h₄ z ?_⟩
  rcases hz with ⟨f,i,rfl⟩ | ⟨i,rfl⟩
  · exact D.domain_aux code ha f i
  · exact D.domain_true code hc i

end Singmaster.Probes
