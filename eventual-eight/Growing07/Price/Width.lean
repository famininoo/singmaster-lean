module

public import Growing07.Price.Cuts
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat MeasureTheory
open scoped Classical RealInnerProductSpace

variable (l G t : ℝ)

def rect : Finset Plane :=
  {xy 0 t,xy l t,xy (l+G) t,xy (l+G) 0,xy 0 0}

def sites : Finset Plane := insert (xy (-1) 0) (rect l G t)

def tri : Finset Plane := {xy (-1) 0,xy l t,xy (l+G) 0}

@[simp] lemma mem_sites (i : Site) : coords l G t i ∈ sites l G t := by
  cases i <;> simp [sites,rect,coords]

lemma sites_supp {X : Type} (L : Layout Site X) :
    (L.map (coords l G t)).supp ⊆ ↑(sites l G t) := by
  rw [Layout.supp_map]
  rintro _ ⟨i,_,rfl⟩
  exact mem_sites _ _ _ _

@[simp] lemma sites_nonempty : (sites l G t).Nonempty := Finset.insert_nonempty ..

@[simp] lemma rect_nonempty : (rect l G t).Nonempty := Finset.insert_nonempty ..

@[simp] lemma tri_nonempty : (tri l G t).Nonempty := Finset.insert_nonempty ..

lemma inner_xy (x y : ℝ) (v : Plane) : ⟪xy x y,v⟫ = x * v 0 + y * v 1 := by
  simp [xy,PiLp.inner_apply,Fin.sum_univ_two]
  ring

variable {l G t}

private lemma supp_rect (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) (v : Plane) :
    Cap.support (rect l G t) v =
    Cap.support {xy 0 t,xy 0 0} v + Cap.support {xy (l+G) 0,xy 0 0} v := by
  simp only [rect,Cap.ins (Finset.insert_nonempty ..),Cap.ins (Finset.singleton_nonempty _),
    Cap.support_one,inner_xy,zero_mul,zero_add,add_zero]
  rcases le_total 0 (v 0) with h|h
  · have h1 := mul_nonneg hl h
    have h2 := mul_nonneg hG h
    have h3 := mul_nonneg (add_nonneg hl hG) h
    simp only [add_mul] at *
    grind
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hl h
    have h3 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hl hG) h
    rw [max_eq_right h3,add_zero]
    grind


private lemma supp_sites (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) (v : Plane) :
    Cap.support (sites l G t) v =
    Cap.support {xy (-1) 0,xy 0 t,xy 0 0} v +
      Cap.support {xy (l+G) 0,xy 0 0} v := by
  rw [sites,Cap.ins (rect_nonempty ..),supp_rect hl hG]
  simp only [Cap.ins (Finset.insert_nonempty ..),Cap.ins (Finset.singleton_nonempty _),
    Cap.support_one,inner_xy,zero_mul,zero_add,add_zero,neg_one_mul]
  rcases le_total 0 (v 0) with h|h
  · have h3 := mul_nonneg (add_nonneg hl hG) h
    grind
  · have h3 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hl hG) h
    grind

private lemma width_split {s u v : Finset Plane}
    (h : ∀ g, Cap.support s g = Cap.support u g + Cap.support v g) :
    width s = width u + width v := by
  rw [Cap.width_eq,Cap.width_eq,Cap.width_eq,←mul_add,
    ←integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall h))

lemma width_rect (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    width (rect l G t) = l + G + t := by
  rw [width_split (supp_rect hl hG t),Cap.width_pair,Cap.width_pair,
    dist_xy,dist_xy]
  simp [-neg_add_rev,sqrt_sq ht,sqrt_sq (add_nonneg hl hG),add_comm t]

lemma width_sites (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    width (sites l G t) = 1 + l + G + (t + sqrt (1+t^2) - 1) / 2 := by
  rw [width_split (supp_sites hl hG t),Cap.width_triangle,perim3,Cap.width_pair,
    dist_xy,dist_xy,dist_xy,dist_xy]
  simp [-neg_add_rev,sqrt_sq ht,sqrt_sq (add_nonneg hl hG)]
  ring

lemma width_sites_le (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    width (sites l G t) ≤ common l G t := by
  rw [width_sites hl hG ht,common]
  have h : sqrt (1+t^2) ≤ 1+t := (sqrt_le_iff.mpr ⟨by positivity,by linarith⟩)
  linarith only [h]

lemma width_sites_pos (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    0 < width (sites l G t) := by
  rw [width_sites hl hG ht]
  linarith only [hl,hG,ht,sqrt_nonneg (1+t^2)]

lemma dist_AT (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) :
    dist (coords l G t .A) (coords l G t .T) = 1 + l + G := by
  rw [coords,coords,dist_xy]
  simpa only [sub_self,pow_two (0:ℝ),zero_mul,add_zero,show l+G - -1 = 1+l+G by ring]
    using sqrt_sq (show 0 ≤ 1+l+G by positivity)

lemma dist_AL (l G t : ℝ) :
    dist (coords l G t .A) (coords l G t .L) = sqrt (1+t^2) := by
  simp [coords,dist_xy]

lemma dist_MT (l G t : ℝ) :
    dist (coords l G t .M) (coords l G t .T) = sqrt (G^2+t^2) := by
  simp [coords,dist_xy]

lemma dist_LM (hl : 0 ≤ l) (G t : ℝ) :
    dist (coords l G t .L) (coords l G t .M) = l := by
  simp [coords,dist_xy,sqrt_sq hl]

lemma width_tri (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) :
    width (tri l G t) =
      (sqrt ((1+l)^2+t^2) + sqrt (G^2+t^2) + (1 + l + G))/2 := by
  change width {coords l G t .A,coords l G t .M,coords l G t .T} = _
  rw [Cap.width_triangle,perim3,dist_comm (coords l G t .T),dist_AT hl hG,dist_MT]
  simp [coords,dist_xy,add_comm l 1]

/-- The detour margin in the actual range; λ = 1/100 in the application. -/
lemma detour (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hG : 0 ≤ G) (ht : t^2 ≤ 1) :
    1 + l + G + t^2 / 7 ≤ width (tri l G t) := by
  rw [width_tri hl hG]
  have h₁ : 1+l+2*t^2/7 ≤ sqrt ((1+l)^2+t^2) := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hl' (sq_nonneg t),
      mul_le_mul_of_nonneg_left ht (sq_nonneg t),sq_nonneg t]
  have h₂ : G ≤ sqrt (G^2+t^2) := (le_sqrt hG (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg t))
  linarith only [h₁,h₂]

end Singmaster.Growing.Price
