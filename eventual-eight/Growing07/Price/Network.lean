import Growing07.Price.Masked
import Growing07.Price.Diagonal

/-! # Transport and shared-node pricing

Factor the transmitted input mask **outside** the interpolation sum.
The remaining layout lives entirely on the rectangle, so its sum loss
pays the rectangle perimeter and not the full six-site perimeter.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


open Real
open scoped Classical

variable {K α D E δ A X J : Type} [Field K] [Finite α] [Finite D] [Finite E]
  [Finite δ] [Finite A] [Finite X] [Nonempty α] [Nonempty D] [Nonempty δ]
  (P : PlanePrice (trivAV K))

lemma wire_dist (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    P.val (Layout.wire a b I) (wire I K) = ↑(dist a b * log (Nat.card I)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

@[simp] lemma map_maskL {S S' : Type} (u : S → S') (A L M T : S) (α D E δ : Type) :
    (maskL A L M T α D E δ).map u = maskL (u A) (u L) (u M) (u T) α D E δ := by
  simp [maskL,Layout.map_prod,Layout.map_atom]

omit [Finite α] [Finite D] [Finite E] [Finite δ] [Nonempty α] [Nonempty D] [Nonempty δ] in
@[simp] lemma map_maskCarrier {R R' : Type} [CommRing R] [CommRing R']
    (u : R →+* R') (f : D → α) (g : E → δ) (B : Matrix E D R) (w : α × D × E × δ) :
    u (maskCarrier f g B w) = maskCarrier f g (B.map u) w := by
  simp only [maskCarrier, Matrix.map_apply]
  split <;> simp

/-- Layout of a masked pair, plus any ordinary data and a tag at M. -/
def taggedL (U L M T : Plane) (R : Layout Plane X) (A α D E δ : Type) :=
  (Layout.atom M A).prod ((maskL U L M T α D E δ).prod R)

def coresL (L M T : Plane) (R : Layout Plane X) (A D E δ : Type) :=
  (Layout.atom M A).prod (((Layout.atom L D).prod
    ((Layout.atom M E).prod (Layout.atom T δ))).prod R)

omit [Finite X] in
lemma cores_supp {L M T : Plane} {R : Layout Plane X} {s : Finset Plane}
    (hL : L ∈ s) (hM : M ∈ s) (hT : T ∈ s) (hR : R.supp ⊆ s)
    (A D E δ : Type) : (coresL L M T R A D E δ).supp ⊆ s := by
  unfold coresL
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hL)
    | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hM)
    | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)
    | exact hR

def center (g : E → δ) (B : A → Matrix E D K) (v : X → K) :
    A × (D × E × δ) × X → K :=
  fun (i,(x,y,b),r) => (if b = g y then B i y x else 0) * v r

lemma center_upper (L M T : Plane) {R : Layout Plane X}
    (g : E → δ) (B : A → Matrix E D K) {v : X → K} (hv : R.Pure v) :
    P.val (coresL L M T R A D E δ) (center g B v) ≤
      ↑(dist L M * log (Nat.card D) + dist M T * log (Nat.card δ)) := by
  rw [WithBot.coe_add,←wire_dist P,←wire_dist P,←P.val_tmul]
  let := Fintype.ofFinite D
  let F := coresL L M T R A D E δ
  have hr : (F.prod (Layout.atom M D)).Local R (fun u => u.1.2.2) :=
    fun _ _ _ h => h.1.2.2
  have hs : (F.prod (Layout.atom M D)).At M
      (fun u => B u.1.1 u.1.2.1.2.1 u.2) := by
    intro p q h
    exact congrArg₂ (fun i y => B i y p.2) (h.1.1 rfl) (h.1.2.1.2.1 rfl) |>.trans
      (congrArg _ (h.2 rfl))
  refine P.val_le_of_pull_contract (.atom M D)
    (fun ((_,(x,y,b),_),z) => ((x,z),g y,b))
    _ ?_ (hs.pure.mul (hv.pull hr)) (fun _ => trivAV_le_one _) ?_
  · rintro s p q ⟨⟨_,⟨hx,hy,hb⟩,_⟩,hz⟩
    exact ⟨⟨hx,hz⟩,(fun h => congrArg g (hy h)),hb⟩
  · rintro ⟨i,⟨x,y,b⟩,r⟩
    rw [Finset.sum_eq_single x]
    · by_cases h : b = g y
      · simp [tmul,center,wire,h]
      · simp [tmul,center,wire,h,Ne.symm h]
    · intro y _ h
      simp [wire,tmul,Ne.symm h]
    · simp

omit [Nonempty α] in
/-- Add an index at A read as a function of variables available at L.
This works for the complete stack and for the tested error tensors. -/
theorem reattach {S : Type} {F : Layout S X} {U L : S} (f : X → α)
    (hf : F.At L f) (Z : X → K) :
    (F.prod (Layout.wire U L α)).Res (tmul Z (wire α K))
      ((Layout.atom U α).prod F) (fun (a,x) => if a = f x then Z x else 0) := by
  have hg : ((Layout.atom U α).prod F).Local (F.prod (Layout.wire U L α))
      (fun (a,x) => (x,a,f x)) := by
    intro s p q h
    exact ⟨h.2,h.1,fun hs => hf p.2 q.2 (hs ▸ h.2)⟩
  have h := Layout.res_pull (tmul Z (wire α K)) hg
  convert h using 1
  funext ⟨a,x⟩
  simp [tmul,wire]

lemma nodes_upper [Fintype J] (U L M T : Plane) {R : Layout Plane X}
    {s : Finset Plane} (hL : L ∈ s) (hM : M ∈ s) (hT : T ∈ s) (hR : R.supp ⊆ s)
    (f : D → α) (g : E → δ) (B : J → A → Matrix E D K)
    (v : J → X → K) (hv : ∀ j, R.Pure (v j)) :
    P.val (taggedL U L M T R A α D E δ)
      (fun (i,w,r) => ∑ j, maskCarrier f g (B j i) w * v j r) ≤
    ↑(dist U L * log (Nat.card α) + dist L M * log (Nat.card D) +
      dist M T * log (Nat.card δ) + Flat.width s * log (Fintype.card J)) := by
  let Z := ∑ j, center g (B j) (v j)
  have hZ := P.val_sum_le (s := s) ⟨L,hL⟩ (cores_supp hL hM hT hR A D E δ)
    (fun j => center_upper P L M T g (B j) (hv j))
  let F := coresL L M T R A D E δ
  have hf : F.At L (fun x => f x.2.1.1) := by
    intro x y h
    exact congrArg f (h.2.1.1 rfl)
  let h := P.val_le_of_res (reattach (U := U) _ hf Z)
  rw [P.val_tmul, wire_dist] at h
  have hh := h.trans (add_le_add_left hZ _)
  rw [←WithBot.coe_add,←WithBot.coe_add] at hh
  rw [show dist U L * log (Nat.card α) + dist L M * log (Nat.card D) +
      dist M T * log (Nat.card δ) + Flat.width s * log (Fintype.card J) =
    (dist L M * log (Nat.card D) + dist M T * log (Nat.card δ) +
      Flat.width s * log (Fintype.card J)) + dist U L * log (Nat.card α) by ring]
  refine le_trans ?_ hh
  refine P.val_le_of_pull (f := fun (i,(a,x,y,b),r) => (a,i,(x,y,b),r)) ?_ ?_
  · rintro _ _ _ ⟨hi,⟨ha,hx,hy,hb⟩,hr⟩
    exact ⟨ha,hi,⟨hx,hy,hb⟩,hr⟩
  · rintro ⟨i,⟨a,x,y,b⟩,r⟩
    by_cases h : a = f x <;> simp [h,maskCarrier,Z,Finset.sum_apply,center]

/-- The interpolation coefficients can depend on the tag, the input
and the output carried at M, but **not** on any corner index. -/
theorem cheapU [Fintype J] {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    {R : Layout Plane X} (hR : R.supp ⊆ ↑(rect l G t)) (f : D → α) (g : E → δ)
    (B : A → Matrix E D K) (Q : A → X → K)
    (c : A → J → K) (v : J → X → K) (hv : ∀ j, R.Pure (v j))
    (he : ∀ i r, Q i r = ∑ j, c i j * v j r)
    {d n : ℝ} (hd : log (Fintype.card J) ≤ d + n) :
    P.val ((Layout.atom (coords l G t .M) A).prod ((carry l G t α D E δ).prod R))
      (fun (i,w,r) => maskCarrier f g (B i) w * Q i r) ≤
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
      (l + G + t) * d + (l + G + t) * n) := by
  have hn := nodes_upper P (coords l G t .A) (coords l G t .L)
    (coords l G t .M) (coords l G t .T) (by simp [coords,rect]) (by simp [coords,rect])
    (by simp [coords,rect]) hR f g (fun j i => c i j • B i) v hv
  have eq : (fun (i,w,r) => ∑ j, maskCarrier f g (c i j • B i) w * v j r) =
      (fun (i,w,r) => maskCarrier f g (B i) w * Q i r) := by
    funext ⟨i,w,r⟩
    dsimp only
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [maskCarrier,Matrix.smul_apply,smul_eq_mul]
    split <;> ring
  rw [eq,dist_AL,dist_LM hl,dist_MT,width_rect hl hG ht] at hn
  refine hn.trans (WithBot.coe_le_coe.mpr ?_)
  unfold costAt
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ l + G + t)]

end Singmaster.Growing.Price
