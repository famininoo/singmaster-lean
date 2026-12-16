module

public import Growing07.Price.Width
public import OAI.NumberTheory.ABC.Cost.StackBoundSpec
import all OAI.NumberTheory.ABC.Cost.StackBoundProof

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open StackBound Real
open scoped Classical

/-!
The protected masked carrier W_a. For its flat lower bound we use the
actual carrier theorem in openai/math (d8a83e95f2784780115951f4e26343f0de305676),
ABC/Cost/StackBoundProof.lean. The reflected configuration below instead
uses an arbitrarily *small* negative height, removing the factor-of-two
loss in the midpoint-only estimate.
-/
variable {K α D E δ : Type} [Field K]

@[expose] public def maskL {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))

@[expose] public def maskCarrier {R : Type} [Zero R] (f : D → α) (g : E → δ) (B : Matrix E D R)
    (x : α × D × E × δ) : R :=
  if x.1 = f x.2.1 ∧ x.2.2.2 = g x.2.2.1 then B x.2.2.1 x.2.1 else 0

@[expose] public def carry (l G t : ℝ) (α D E δ : Type) :=
  maskL (coords l G t .A) (coords l G t .L) (coords l G t .M) (coords l G t .T) α D E δ

/-- Unlogged parameters are lengths l,G,t; x,d,y denote *logarithms* of
the two mask sizes and of the transport size (x=input,d=transport,y=output). -/
@[expose] public def costAt (l G t x d y : ℝ) : ℝ :=
  sqrt (1+t^2)*x + l*d + sqrt (G^2+t^2)*y

variable {l G t x d y : ℝ}

public lemma costAt_zero (hG : 0 ≤ G) : costAt l G 0 x d y = x + l*d + G*y := by
  simp [costAt,sqrt_sq hG]

public lemma costAt_eq (hl : 0 ≤ l) (G t : ℝ) (α D δ : Type) :
    fee (coords l G t .A) (coords l G t .L) (coords l G t .M) (coords l G t .T) α D δ =
      costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) := by
  rw [fee,dist_AL,dist_MT,dist_LM hl]
  rfl

lemma small_shift {b : ℝ} (hb : 0 < b) (t : ℝ) :
    sqrt (b^2 + t^2) ≤ b + t^2 / (2*b) := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h : 2 * b * (t^2 / (2*b)) = t^2 := mul_div_cancel₀ _ (by positivity)
  nlinarith only [h,sq_nonneg (t^2/(2*b))]

public theorem costAt_loss (hG : 0 < G) (hx : 0 ≤ x) (hy : 0 ≤ y) (l t d : ℝ) :
    costAt l G t x d y - costAt l G 0 x d y ≤ t^2 * (x/2 + y/(2*G)) := by
  rw [costAt_zero hG.le]
  have h1 : sqrt (1 + t^2) ≤ 1 + t^2 / 2 := by simpa using small_shift zero_lt_one t
  unfold costAt
  have h2 := mul_le_mul_of_nonneg_right (small_shift hG t) hy
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [mul_le_mul_of_nonneg_right h1 hx,h2]

/-- Width loss for the two masks. y ≤ Cmask X with G=2 Cmask. -/
public theorem mask_loss {X : ℝ} (hG : 0 < G) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ X) (hy' : y ≤ G/2 * X) (l t d : ℝ) :
    costAt l G t x d y - costAt l G 0 x d y ≤ t^2 * X := by
  refine (costAt_loss hG hx hy l t d).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hy'' : y / (2 * G) ≤ X / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hy'])
  linarith only [hy'',hx',hx]

variable (P : PlanePrice (trivAV K)) [Finite α] [Finite D] [Fintype E] [Finite δ]
  {f : D → α} {g : E → δ} {B : Matrix E D K}

/-- The exact three-wire upper bound. -/
public lemma mask_upper [Nonempty α] [Nonempty D] [Nonempty δ]
    (A L M T : Plane) (f : D → α) (g : E → δ) (B : Matrix E D K) :
    P.val (maskL A L M T α D E δ) (maskCarrier f g B) ≤ ↑(fee A L M T α D δ) := by
  unfold fee
  rw [WithBot.coe_add, WithBot.coe_add, ← val_wire_dist P,
    ← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  let := Fintype.ofFinite D
  refine P.val_le_of_pull_contract (.atom M D)
    (fun ((a, x, y, b), z) => (((a,f x),(x,z)),(g y,b)))
    (fun ((_,_,y,_),z) => B y z)
    ?_ (Layout.At.pure (s := M) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s p q ⟨⟨ha,hx,hy,hb⟩,hz⟩
    exact ⟨⟨⟨ha,fun h => congrArg f (hx h)⟩,hx,hz⟩,fun h => congrArg g (hy h),hb⟩
  · rintro ⟨⟨a,x,y,b⟩,z⟩ ⟨⟨a',x',y',b'⟩,z'⟩ ⟨⟨_,_,hy,_⟩,hz⟩
    exact congrArg₂ B (hy rfl) (hz rfl)
  · rintro ⟨a,x,y,b⟩
    rw [Finset.sum_eq_single x]
    · by_cases ha : a = f x <;> by_cases hb : b = g y <;>
        simp [wire,maskCarrier, ha, hb, Ne.symm]
    · intro z _ hz
      simp [wire,Ne.symm hz]
    · simp


private lemma reflect_min {A b : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b)
    (hj : ∀ r : ℝ, 0 < r → f 0 ≤ r/(r+1) * f 1 + 1/(r+1) * f (-r))
    (hA : A ≤ f 0) (hB : ∀ r, f (-r) ≤ A + r^2*b) :
    A ≤ f 1 := by
  by_contra! h
  let r := (A - f 1)/(b+1)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have he : r*b < A - f 1 := by
    have h := div_mul_cancel₀ (A - f 1) (by positivity : b+1 ≠ 0)
    change r * (b + 1) = A - f 1 at h
    nlinarith only [hr,h]
  have h1 := hA.trans (hj r hr)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div 1,←add_div,le_div_iff₀ (by positivity)] at h1
  nlinarith only [h1,hB r,mul_lt_mul_of_pos_left he hr]

private lemma reflect_bound (Z : α × D × E × δ → K) (l G t r : ℝ) (hr : 0 < r) :
    P.real (carry l G 0 α D E δ) Z ≤
      r/(r+1) * P.real (carry l G t α D E δ) Z +
      1/(r+1) * P.real (carry l G (-r*t) α D E δ) Z := by
  have hsum : r/(r+1) + 1/(r+1) = 1 := by rw [←add_div,div_self (by positivity)]
  have h := (P.convexOn_real (carrierLayout (0 : Fin 4) 1 2 3 α D E δ) Z).2
    (Set.mem_univ ![xy (-1) 0,xy 0 t,xy l t,xy (l+G) 0])
    (Set.mem_univ ![xy (-1) 0,xy 0 (-r*t),xy l (-r*t),xy (l+G) 0])
    (by positivity : 0 ≤ r/(r+1)) (by positivity : 0 ≤ 1/(r+1)) hsum
  have hid (z : Plane) : (r/(r+1)) • z + (1/(r+1)) • z = z := by
    rw [← add_smul,hsum,one_smul]
  have hxy (x : ℝ) :
      (r/(r+1)) • xy x t + (1/(r+1)) • xy x (-r*t) = xy x 0 := by
    ext i
    fin_cases i
    · change r / (r + 1) * x + 1 / (r + 1) * x = x
      rw [←add_mul,hsum,one_mul]
    · change r / (r + 1) * t + 1 / (r + 1) * (-r*t) = 0
      field_simp; ring
  simpa [-one_div,-neg_mul,carrierLayout,carry,coords,maskL,Layout.map_prod,Layout.map_atom,hid,hxy] using h

/-- The value at any common ordinate is at least the exact flat fee,
not merely the flat fee minus an additional reflected error. -/
public theorem mask_lower [Nonempty α] [Nonempty D] [Nonempty δ]
    (hl : 0 ≤ l) (hG : 0 < G) (t : ℝ)
    (hf : StackBound.Balanced f) (hg : StackBound.Balanced g)
    (hc : Nat.card D = Nat.card E) (hr : StackBound.HasLeftInv B) :
    ↑(costAt l G 0 (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ))) ≤
      P.val (carry l G t α D E δ) (maskCarrier f g B) := by
  have path : dist (coords l G 0 .A) (coords l G 0 .T) =
      dist (coords l G 0 .A) (coords l G 0 .L) +
      dist (coords l G 0 .L) (coords l G 0 .M) +
      dist (coords l G 0 .M) (coords l G 0 .T) := by
    simp [dist_AT hl hG.le,dist_AL,dist_LM hl,dist_MT,sqrt_sq hG.le]
  have flat0 := StackBound.flat P _ _ _ _ path hf hg hc hr
  rw [costAt_eq hl] at flat0
  have hn : maskCarrier f g B ≠ 0 := by
    intro h
    change carrier f g B = 0 at h
    rw [h,P.val_zero] at flat0
    exact WithBot.coe_ne_bot (bot_unique flat0)
  rw [P.val_eq_real _ hn,WithBot.coe_le_coe]
  rw [P.val_eq_real _ (show carrier f g B ≠ 0 from hn),WithBot.coe_le_coe] at flat0
  let x := log (Nat.card α)
  let y := log (Nat.card δ)
  let d := log (Nat.card D)
  have hx : 0 ≤ x := log_natCast_nonneg _
  have hy : 0 ≤ y := log_natCast_nonneg _
  have hmin := reflect_min (A := costAt l G 0 x d y) (b := t^2*(x/2+y/(2*G)))
    (f := fun s => P.real (carry l G (s*t) α D E δ) (maskCarrier f g B))
    (by positivity) (fun r hr => by simpa using reflect_bound P (maskCarrier f g B) l G t r hr)
    (by simpa only [zero_mul] using! flat0)
  rw [← one_mul t]
  apply hmin
  intro r
  have h := mask_upper P (coords l G (-r*t) .A) (coords l G (-r*t) .L)
    (coords l G (-r*t) .M) (coords l G (-r*t) .T) f g B
  rw [P.val_eq_real _ hn,WithBot.coe_le_coe,costAt_eq hl] at h
  refine h.trans ?_
  change costAt l G (-r*t) x d y ≤ costAt l G 0 x d y + r^2 * (t^2 * (x/2+y/(2*G)))
  linarith only [costAt_loss hG hx hy l (-r*t) d]

end Singmaster.Growing.Price
