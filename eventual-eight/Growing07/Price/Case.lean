import Growing07.Price.Perfect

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
variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq l G τ logC e : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
local notation "B₀" => D₀ q t
local notation "C₀" => wProbeCost s q t
local notation "x₀" => volume n B
variable {D : Roots.Plan (Fin (count (volume n B))) k}
local notation "T₀" => top D.L
local notation "J₀" => order ρ T₀
local notation "r₀" => sideOrder k J₀
local notation "d₀" => Fintype.card (Dir D.U k r₀)
local notation "w₀" => width (sites l G τ)
local notation "lc₀" => (1+300*(w₀+1)/(zeta q t/2))
local notation "z₀" => truePoint (𝓞 K) D.a D.l D.U D.θ D.d
local notation "u₀" => auxSheet η r₀ B₀ C₀ T₀ J₀ D
local notation "c₁" => trueSheet η r₀ B₀ C₀ T₀ J₀ D
local notation "c₂" => perfectSheet r₀ J₀ D
local notation "F₀" => Fmt η r₀ B₀ C₀ T₀ J₀ D K α E δ

variable [Fintype E] [Nonempty E] [Finite α] [Finite δ] [Nonempty α] [Nonempty δ]
  (f : E → α) (g : E → δ) (M : D.Label K → Matrix E E (𝓞 K))
  (W : Labels D.U → Matrix E E (𝓞 K))

def Matches (hs : D.Splits K) (b : ℕ)
    (M : D.Label K → Matrix E E (𝓞 K)) (W : Labels D.U → Matrix E E (𝓞 K)) : Prop :=
  ∀ (j : Fin (count x₀)) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
    (a : Labels D.U), ∃ μ : 𝓞 K, ∀ y x, W a y x - M (D.matchAt j hs v hv a) y x * μ ∈
      (v.asIdeal ^ v.e)^b

def testPrimes (D : Roots.Plan (Fin (count (volume n B))) k) : Finset Nat.Primes :=
  Finset.univ.image fun j => (⟨D.ℓ j,D.hp j⟩ : Nat.Primes)

variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B (width (sites l G τ)) Aq D)
  (h : Scales l G τ n (volume n B) e (1+300*(width (sites l G τ)+1)/(zeta q t/2)) logC)
  (P : ColdPrice K)

include u in
omit [Finite α] [Finite δ] [Fintype E] [Nonempty E] [Nonempty α] [Nonempty δ] in
lemma prime_count : (testPrimes D).card = count x₀ := by
  have hi : Function.Injective (fun j => (⟨D.ℓ j,D.hp j⟩ : Nat.Primes)) :=
    fun _ _ he => u.window.injective (congrArg Subtype.val he)
  exact (Finset.card_image_of_injective Finset.univ hi).trans (by simp)

include u h in
theorem aux_bound :
    P.val (landed l G τ _ _ _ _ _ _ _) (ιₐ K ∘ u₀ f g M) ≤
      ↑(refCost l G τ (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card E)) (log d₀) +
        (l+G+τ)*n) := by
  rw [landed_eq,auxSheet]
  exact cheapU_jet P.toPrice (ιₐ K) h.hl h.hG h.ht (cornerL_supp _ _ _ _ _ _ _) f g _ _ _ _ _
    (fun y => corners_pure _ _ _ _ _ y _ _ _ _) _ u.support u.log_dim

include u h in
omit [Nonempty α] [Nonempty δ] in
theorem run_words {C' : ℝ} (hP : Coherent P)
    (hs : D.Splits K)
    (hinv : ∀ a, HasLeftInv ((W a).map (ιₐ K)))
    (hM : ∀ (v : InfinitePlace K) a i j,
      v ((M a i j : 𝓞 K):K) ≤ exp (exp (-180*x₀)*(T₀*D.L)))
    (hW : ∀ (v : InfinitePlace K) a i j, v ((W a i j : 𝓞 K):K) ≤ exp (T₀*D.L/100))
    (hm : Matches hs (bits x₀ T₀) M W)
    (hfmt : log (Nat.card F₀) ≤ C'*D.L)
    (hT : 1600*words x₀*(1+C') ≤ T₀) :
    Words P (coords l G τ .M) (landed l G τ _ _ _ _ _ _ _) (words x₀) lc₀
      (ιₐ K ∘ u₀ f g M) (ιₐ K ∘ c₁ f g W) := by
  let Y := Roots.Corner D.U D.l η k r₀ B₀ C₀ T₀
  let Z := (α × E × E × δ) × Y
  let F : Z → MvPolynomial (Vars k) (𝓞 K) :=
    fun x => corners rectPoly rectPoly rectPoly probe₁ x.2
  let F' : Z → MvPolynomial (Vars k) (𝓞 K) :=
    fun x => corners rectPoly rectPoly rectPoly (probe₂ J₀) x.2
  have hF : F-F' = fun x => corners rectPoly rectPoly rectPoly (probe₁-probe₂ J₀) x.2 := by
    funext x
    exact congrFun (corners_sub ..) x.2
  let MM : D.Label K → Z → 𝓞 K := fun a x => maskCarrier f g (M a) x.1
  let WW : Labels D.U → Z → 𝓞 K := fun a x => maskCarrier f g (W a) x.1
  have hb := u.price (width_sites_pos h.hl h.hG h.ht) hfmt hT
  have hcount := prime_count u
  conv at hb => arg 12; rw [←hcount]
  have hne : D.N ≠ 0 := by
    intro he
    have hL := u.Hpos
    rw [Roots.Plan.L,he,Nat.cast_zero,log_zero] at hL
    exact lt_irrefl _ hL
  have haux := hP.taylor_words (P:=testPrimes D) (Cuts.orders k J₀)
    (fun i hi => Cuts.mem_orders.mpr hi) (@multi k r₀) u.precision
    D.point z₀ MM WW F F' (fieldL_supp l G τ α E δ _ _) (mem_sites _ _ _ .M) hb
    (by rw [hF]; exact true_ne f g W hinv u.plan.hj)
    (by rw [hF]; exact u.aux_mask f g _ M hM le_rfl)
    (by rw [hF]; exact u.true_diff_mask f g W hW le_rfl)
    (u.true_mask f g W hW le_rfl)
    (pow_ne_zero _ hne) (Run.second_mask f g W)
    (by
      intro v hv
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
      have hj' : v.resPrime.val = D.ℓ j := congrArg Subtype.val hj.symm
      refine ⟨by rw [hj']; exact u.precision_cost j,?_⟩
      intro a
      obtain ⟨μ,hμ⟩ := hm j v hj' a
      refine ⟨D.matchAt j hs v hj' a,μ,?_,?_⟩
      · intro z
        rw [← neg_sub]
        exact ((v.asIdeal ^ v.e)^D.r).neg_mem (D.match_point j hs v hj' a z)
      · intro x
        unfold MM WW maskCarrier
        split
        · exact hμ _ _
        · simp)
  rw [hF] at haux
  rw [landed_eq]
  exact haux


include u h in
/-- One realized schedule with two masked transport families and a
cofinal collection of residue tests is impossible. All four height
comparisons are discharged within this theorem. -/
theorem exclude_run [NeZero s] {C' : ℝ} {N : ℕ}
    (hG : 0 < G)
    (hn : ((k:ℝ)+5)*log 4 ≤ n)
    (hx : log (Nat.card α) ≤ x₀) (hy : log (Nat.card δ) ≤ G/2*x₀)
    (hf : Balanced f) (hg : Balanced g)
    (hs : D.Splits K)
    (hinv : ∀ a, HasLeftInv ((W a).map (ιₐ K)))
    (hM : ∀ (v : InfinitePlace K) a i j,
      v ((M a i j : 𝓞 K):K) ≤ exp (exp (-180*x₀)*(T₀*D.L)))
    (hW : ∀ (v : InfinitePlace K) a i j, v ((W a i j : 𝓞 K):K) ≤ exp (T₀*D.L/100))
    (hm : Matches hs (bits x₀ T₀) M W)
    (hfmt : log (Nat.card F₀) ≤ C'*D.L)
    (hT : 1600*words x₀*(1+C') ≤ T₀)
    (hoff : Offers s N n x₀ e (log d₀) logC (u₀ f g M) (c₁ f g W) (c₂ f g W)) :
    False := by
  obtain ⟨P₀,hP⟩ := exists_coherent K
  have hw := run_words f g M W u h P₀ hP hs hinv hM hW hm hfmt hT
  exact hP.no_offer h hw (aux_bound f g M u h P₀)
    (perfect_bound f g W hinv P₀ J₀ h.hl hG h.ht hf hg hn hx hy)
    (le_words x₀) (words_le h.hX) hx hy hoff

end Singmaster.Growing.Price
