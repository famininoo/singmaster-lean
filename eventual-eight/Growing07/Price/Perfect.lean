import Growing07.Price.SheetData

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K
variable {s q t k c₀ n W₀ T r h c J R : ℕ} {η ρ γ a₀ B w Aq l G τ X : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
  {D : Roots.Plan (Fin R) k}

lemma one_probe (hpos : 0 < h) : (0 : Vars k →₀ ℕ) ∈ support₁ D.l η k h c T := by
  rw [mem_support₁]
  intro i
  rw [map_zero,allow₁]
  split
  · have hp : (1:ℝ) ≤ h := by exact_mod_cast hpos
    exact mul_nonneg (by linarith only [hp]) (Nat.cast_nonneg _)
  · rcases i with _|((i|i)|(_|_)) <;> simp only [broad,budget,unitCost] <;> positivity

lemma one_rect (D : Roots.Plan (Fin R) k) : (0 : Vars k →₀ ℕ) ∈ Roots.rect D.U k r := by
  rw [mem_rect]
  simp [D.hU]

lemma rectAdmits_true (D : Roots.Plan (Fin R) k) (r : ℕ) :
    RectAdmits D.U k r (Roots.rect D.U k r) :=
  fun _ hx hy hθ hd => mem_rect.mpr ⟨hx,hy,hθ,hd⟩

lemma zero_multi : multi (0 : Idx k r) = 0 := by ext; simp

variable [Fintype E] [Nonempty E] (f : E → α) (g : E → δ)
  (W : Labels D.U → Matrix E E (𝓞 K))
  (hinv : ∀ a, HasLeftInv ((W a).map (ιₐ K)))

include hinv in
omit [NumberField K] in
lemma true_ne (hpos : 0 < h) :
    maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) (@multi k r) f g W
      (corners (rectPoly (U:=D.U) (k:=k) (r:=r))
        (rectPoly (U:=D.U) (k:=k) (r:=r)) (rectPoly (U:=D.U) (k:=k) (r:=r))
        ((probe₁ : Probe D.l η k h c T → MvPolynomial (Vars k) (𝓞 K)) - probe₂ J)) ≠ 0 := by
  let a : Labels D.U := fun i => ⟨0,D.hU i⟩
  have hp : ∃ y x, W a y x ≠ 0 := by
    by_contra! hr
    obtain ⟨Q,hQ⟩ := hinv a
    have he : (W a).map (ιₐ K) = 0 := by ext; simp [hr]
    rw [he,mul_zero] at hQ
    exact zero_ne_one hQ
  obtain ⟨y,x,hxy⟩ := hp
  let u : Roots.Rect D.U k r := ⟨0,one_rect D⟩
  let v : Probe D.l η k h c T := .inl ⟨0,one_probe hpos⟩
  intro h0
  have eq := congrFun (congrFun h0 (a,0)) ((f x,x,y,g y),u,u,u,v)
  simp [maskJet,jet,maskCarrier,corners,v,u,rectPoly,probe₁,probe₂,zero_multi] at eq
  exact hxy eq

variable [Finite α] [Finite δ] [Nonempty α] [Nonempty δ]

include hinv in
theorem perfect_bound (P : ColdPrice K) (J : ℕ)
    (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ τ)
    (hf : Balanced f) (hg : Balanced g)
    (hn : ((k:ℝ)+5)*log 4 ≤ n)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2*X) :
    ↑(refCost l G τ (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card E))
      (log (Fintype.card (Dir D.U k r))) - τ^2*X - (l+G+τ)*n) ≤
    P.val (landed l G τ _ _ _ _ _ _ _) (ιₐ K ∘ perfectSheet r J D f g W) := by
  rw [perfectSheet_map,landed_zero]
  refine idealZero_dir P.toPrice hl hG ht _ _ _ ?_ hf hg rfl hinv D.hU hn hx hy
  refine col_linearIndependent_of_rect _ (rectAdmits_true D r)
    (truePoint K D.a D.l D.U D.θ D.d) (fun i j => (D.a i : K) + j.val) ?_
    (fun _ _ => rfl)
  intro i x y hxy
  exact Fin.ext (Nat.cast_injective (R:=K) (add_left_cancel hxy))

end Singmaster.Growing.Price
