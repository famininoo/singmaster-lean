import OAI.NumberTheory.ABC.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Polynomial Filter Asymptotics OAI.NumberTheory.ABC
open scoped Topology

namespace Singmaster.Pair
/-- A fixed denominator can be cleared for every integer argument at once. -/
private theorem clear (P : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∃ Q : ℤ[X], ∀ n : ℕ,
      ((Q.eval (n:ℤ):ℤ):ℚ) = (D:ℚ)*P.eval (n:ℚ) := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨d,hd,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hden : 0 < d.natAbs := Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hev (n : ℕ) : ((Q.eval (n:ℤ):ℤ):ℚ) = (d:ℚ)*P.eval (n:ℚ) := by
    have h := congrArg (Polynomial.eval (n:ℚ)) he
    rw [eval_smul,Algebra.smul_def,eval_map] at h
    have hh := eval₂_at_apply (p:=Q) (algebraMap ℤ ℚ) (n:ℤ)
    have hn : algebraMap ℤ ℚ (n:ℤ) = (n:ℚ) := by simp
    rw [hn] at hh
    rw [hh] at h
    simpa using h
  refine ⟨d.natAbs,hden,if 0 ≤ d then Q else -Q,?_⟩
  intro n
  by_cases hd' : 0 ≤ d
  · have hc : (d.natAbs:ℚ) = (d:ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z:ℚ)) ((Int.natCast_natAbs d).trans (abs_of_nonneg hd'))
    rw [ite_eq_left hd',hev,hc]
  · have hd'' : d < 0 := lt_of_not_ge hd'
    have hc : (d.natAbs:ℚ) = -(d:ℚ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using
        congrArg (fun z : ℤ => (z:ℚ)) ((Int.natCast_natAbs d).trans (abs_of_neg hd''))
    rw [ite_eq_right hd',eval_neg,Int.cast_neg,hev,hc,neg_mul]

private theorem natAbs_sides {A : ℤ} {D : ℕ} (hA : D < A.natAbs) :
    A.natAbs = (A-(D:ℤ)).natAbs + D ∨ (A-(D:ℤ)).natAbs = A.natAbs + D := by
  by_cases hn : 0 ≤ A
  · left
    have hD : (D:ℤ) < A := by
      have hh : (D:ℤ) < (A.natAbs:ℤ) := by exact_mod_cast hA
      rwa [Int.natCast_natAbs,abs_of_nonneg hn] at hh
    have hh : 0 ≤ A - (D:ℤ) := by omega
    omega
  · right
    omega

private theorem radical_le_of_subset {u v : ℕ} (hv : 0 < v)
    (h : u.primeFactors ⊆ v.primeFactors) : radical u ≤ v := by
  apply Nat.le_of_dvd hv
  exact (Finset.prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd _)

/-- The rational bound for a numerator and fixed denominator after cancellation. -/
private theorem bound_int (h : Conjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0:ℝ), ∀ (A : ℤ) (D B : ℕ), 0 < D → 0 < B → D < A.natAbs →
      (A.natAbs*(A-(D:ℤ)).natAbs*D).primeFactors ⊆ B.primeFactors →
      (A.natAbs:ℝ) ≤ (D:ℝ)*K*(B:ℝ)^(1+ε) := by
  obtain ⟨K,hK,habc⟩ := h ε hε
  refine ⟨K,hK,?_⟩
  intro A D B hD hB hA hs
  have hsum (x z : ℕ) (hx : 0 < x) (he : x+D=z)
      (hp : (x*D*z).primeFactors ⊆ B.primeFactors) :
      (z:ℝ) ≤ (D:ℝ)*K*(B:ℝ)^(1+ε) := by
    let g := x.gcd D
    let u := x/g
    let v := D/g
    let w := z/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hD
    have hgD : g ∣ D := Nat.gcd_dvd_right _ _
    have hgX : g ∣ x := Nat.gcd_dvd_left _ _
    have hgZ : g ∣ z := he ▸ dvd_add hgX hgD
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hx hgX) hg
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hD hgD) hg
    have huw : u+v=w := by simpa [u,v,w,he] using (Nat.add_div_of_dvd_left (a:=x) hgD).symm
    have hw : 0 < w := by omega
    have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
    have hdiv : u*v*w ∣ x*D*z := by
      exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgX) (Nat.div_dvd_of_dvd hgD))
        (Nat.div_dvd_of_dvd hgZ)
    have hxyz : x*D*z ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hx.ne' hD.ne') (by omega)
    have hr := radical_le_of_subset hB ((Nat.primeFactors_mono hdiv hxyz).trans hp)
    have hbound : (w:ℝ) ≤ K*(B:ℝ)^(1+ε) := (habc u v w hu hv hw huw hcop).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hr) (by positivity)) hK.le)
    have heZ : (z:ℝ) = (w:ℝ)*(g:ℝ) := by exact_mod_cast (Nat.div_mul_cancel hgZ).symm
    rw [heZ,mul_comm (w:ℝ) (g:ℝ),mul_assoc]
    apply mul_le_mul _ hbound (by positivity) (by positivity)
    exact_mod_cast Nat.le_of_dvd hD hgD
  rcases natAbs_sides hA with h | h
  · apply hsum ((A-(D:ℤ)).natAbs) A.natAbs (by omega) h.symm
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hs
  · apply (Nat.cast_le.mpr (show A.natAbs ≤ (A-(D:ℤ)).natAbs by omega)).trans
      (hsum A.natAbs (A-(D:ℤ)).natAbs (by omega) h.symm _)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hs

private theorem growth (P : ℚ[X]) (hp : P ≠ 0) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∃ N : ℕ, ∀ n ≥ N,
      L * (n:ℝ)^P.natDegree ≤ |((P.eval (n:ℚ):ℚ):ℝ)| ∧
      |((P.eval (n:ℚ):ℚ):ℝ)| ≤ U * (n:ℝ)^P.natDegree := by
  let Q := P.map (Rat.castHom ℝ)
  have hmap : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  have hlc : (Rat.castHom ℝ) P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hmap).mpr (leadingCoeff_ne_zero.mpr hp)
  have hc : Q.leadingCoeff ≠ 0 := by
    simpa only [Q,leadingCoeff_map_of_injective hmap] using hlc
  have h := (Q.isEquivalent_atTop_lead).isTheta
  have h' := (isTheta_const_mul_right hc).mp h
  obtain ⟨U,hU,hu⟩ := h'.isBigO.exists_pos
  obtain ⟨D,hD,hl⟩ := h'.symm.isBigO.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (hu.bound.and hl.bound))
  refine ⟨1/D,U,by positivity,hU,N,fun n hn => ?_⟩
  obtain ⟨h0,h1⟩ := hN n hn
  have hNd : Q.natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc
  have he : Q.eval (n:ℝ) = ((P.eval (n:ℚ):ℚ):ℝ) := by
    change (P.map (Rat.castHom ℝ)).eval (n:ℝ) = _
    rw [show (n:ℝ) = (Rat.castHom ℝ) (n:ℚ) by simp,eval_map,eval₂_at_apply]
    rfl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he,hNd,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^P.natDegree)] at h0 h1
  refine ⟨?_,h0⟩
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hD]
  exact h1.trans_eq (mul_comm _ _)

/-- Above a fixed bound on P(n), a natural argument cannot belong to any
prescribed finite prefix. -/
private theorem input_large (P : ℚ[X]) (M : ℕ) :
    ∃ T : ℕ, ∀ t n : ℕ, T ≤ t → P.eval (n:ℚ) = (t:ℚ) → M ≤ n := by
  let v (n : ℕ) := ⌈|((P.eval (n:ℚ):ℚ):ℝ)|⌉₊
  refine ⟨(Finset.range M).sup v + 1,fun t n ht he => ?_⟩
  by_contra! hn
  have hc : v n ≤ (Finset.range M).sup v := Finset.le_sup (Finset.mem_range.mpr hn)
  have hv : t ≤ v n := by
    have hh : (t:ℝ) ≤ (v n:ℝ) := by
      dsimp only [v]
      rw [he,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.le_ceil _
    exact_mod_cast hh
  omega

/-- An equality containing a high power does not charge its multiplicity
to the radical. The constants clearing rational coefficients are charged. -/
private theorem support_transfer (m : ℕ) (A H J U V W : ℤ) (D C F : ℕ)
    (hC : 0 < C) (hD : 0 < D) (hH : H ≠ 0) (hJ : J ≠ 0)
    (he : (H*J)^m * (C:ℤ) = A*(A-(D:ℤ))*(U*V*W)*(F:ℤ)^m) :
    (A.natAbs*(A-(D:ℤ)).natAbs*D).primeFactors ⊆
      ((D*C)*(H.natAbs*J.natAbs)).primeFactors := by
  have ha := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ha
  have hdiv : A.natAbs*(A-(D:ℤ)).natAbs ∣ (H.natAbs*J.natAbs)^m*C :=
    ⟨(U.natAbs*V.natAbs*W.natAbs)*F^m, by simpa only [mul_assoc] using ha⟩
  have hdiv' : A.natAbs*(A-(D:ℤ)).natAbs*D ∣ (D*C)*(H.natAbs*J.natAbs)^m := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_dvd_mul_right hdiv D
  intro p hp
  obtain ⟨hp,hpD,_⟩ := Nat.mem_primeFactors.mp hp
  have hp' := (hp.dvd_mul).mp (hpD.trans hdiv')
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,?_⟩
  · exact hp.dvd_mul.mpr (hp'.imp id (hp.dvd_of_dvd_pow))
  · exact (Nat.mul_pos (Nat.mul_pos hD hC)
      (Nat.mul_pos (Int.natAbs_pos.mpr hH) (Int.natAbs_pos.mpr hJ))).ne'

private theorem natAbs_cast_eval (A : ℤ) (D : ℕ) (x : ℚ)
    (h : (A:ℚ) = (D:ℚ)*x) : (A.natAbs:ℝ) = (D:ℝ)*|(x:ℝ)| := by
  have h' : (A:ℝ) = (D:ℝ)*(x:ℝ) := by exact_mod_cast h
  have ha : (A.natAbs:ℝ) = |(A:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs A)
  simp only [ha,h',abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D)]

private theorem clear_relation
    (m dR dH dJ dU dV dW : ℕ) (A H J U V W : ℤ) (r f g u v w : ℚ)
    (ha : (A:ℚ) = (dR:ℚ)*r) (hf : (H:ℚ) = (dH:ℚ)*f)
    (hg : (J:ℚ) = (dJ:ℚ)*g) (hu : (U:ℚ) = (dU:ℚ)*u)
    (hv : (V:ℚ) = (dV:ℚ)*v) (hw : (W:ℚ) = (dW:ℚ)*w)
    (he : (f*g)^m = r*(r-1)*(u*v*w)) :
    (H*J)^m * ((dR^2*dU*dV*dW:ℕ):ℤ) =
      A*(A-(dR:ℤ))*(U*V*W)*((dH*dJ:ℕ):ℤ)^m := by
  apply Rat.intCast_injective
  push_cast
  rw [ha,hf,hg,hu,hv,hw,show ((dH:ℚ)*f)*((dJ:ℚ)*g) = ((dH:ℚ)*dJ)*(f*g) by ring,
    mul_pow,he]
  ring

private theorem product_growth {a b t B C Ca Cb : ℝ} {d k r s : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (_hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hda : a^d ≤ Ca*t) (hkb : b^k ≤ Cb*t)
    (hprod : B ≤ C*b^s*a^r) :
    B^(d*k) ≤ (C^(d*k)*Cb^(s*d)*Ca^(r*k)) * t^(s*d+r*k) := by
  have hpa : a^(r*(d*k)) ≤ (Ca*t)^(r*k) := by
    rw [show r*(d*k) = d*(r*k) by ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hda _
  have hpb : b^(s*(d*k)) ≤ (Cb*t)^(s*d) := by
    rw [show s*(d*k) = k*(s*d) by ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hkb _
  calc
    _ ≤ (C*b^s*a^r)^(d*k) := pow_le_pow_left₀ hB hprod _
    _ = C^(d*k)*b^(s*(d*k))*a^(r*(d*k)) := by
      simp only [mul_pow,pow_mul]
    _ ≤ C^(d*k)*(Cb*t)^(s*d)*(Ca*t)^(r*k) := by
      gcongr
    _ = _ := by rw [mul_pow,mul_pow,pow_add]; ring

private theorem separate_powers {t B C G : ℝ} {r D e : ℕ}
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hC : 0 ≤ C) (_hG : 0 ≤ G)
    (he : e < r*D) (h : t^r ≤ C*B^(1 + 1/((e+1:ℕ):ℝ)))
    (hg : B^D ≤ G*t^e) :
    t ≤ C^((e+1)*D)*G^(e+2) := by
  let v := e+1
  have hv : (v:ℝ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have heq : (B^(1+1/(v:ℝ)))^v = B^(v+1) := calc
    _ = (B^(1+1/(v:ℝ)))^(v:ℝ) := (Real.rpow_natCast _ _).symm
    _ = B^((1+1/(v:ℝ))*(v:ℝ)) := (Real.rpow_mul hB _ _).symm
    _ = B^((v+1:ℕ):ℝ) := by push_cast; congr 1; field_simp
    _ = _ := Real.rpow_natCast _ _
  have h1 := pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ t) _) h v
  change (t^r)^v ≤ (C*B^(1+1/(v:ℝ)))^v at h1
  rw [mul_pow,heq] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 D
  rw [mul_pow,← pow_mul C,← pow_mul (B:ℝ),mul_comm (v+1) D,pow_mul B] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg hB _) hg (v+1)) (by positivity))
  rw [mul_pow,← pow_mul t,← pow_mul t,← pow_mul t] at h3
  have hE : e*(v+1)+1 ≤ r*v*D := by
    have hV : v ≤ r*D := by omega
    calc
      _ = v*v := by dsimp [v]; ring
      _ ≤ (r*D)*v := Nat.mul_le_mul_right _ hV
      _ = _ := by ring
  have hh := (pow_le_pow_right₀ ht hE).trans h3
  rw [pow_succ] at hh
  have hc : C^(v*D) * (G^(v+1) * t^(e*(v+1))) =
      t^(e*(v+1)) * (C^(v*D)*G^(v+1)) := by ring
  rw [hc] at hh
  exact le_of_mul_le_mul_left hh (pow_pos (by linarith : 0 < t) _)

/-- A strict loss in the sum of the two polynomial degrees contradicts
ordinary rational abc along unbounded positive integral common values. -/
theorem impossible (h : Conjecture) (f g R H J : ℚ[X])
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hr : 0 < R.natDegree)
    (hH : H ≠ 0) (hJ : J ≠ 0)
    (hdiv : ∃ m : ℕ, ∃ U V W : ℚ[X], ∀ x y z : ℚ, f.eval x=z → g.eval y=z →
      (H.eval y * J.eval x)^m =
        R.eval z*(R.eval z-1)*(U.eval x*V.eval y*W.eval z))
    (hdeg : H.natDegree*f.natDegree + J.natDegree*g.natDegree <
      R.natDegree*f.natDegree*g.natDegree) :
    ∃ T : ℕ, ∀ a b t : ℕ, T ≤ t → f.eval (a:ℚ)=(t:ℚ) → g.eval (b:ℚ)=(t:ℚ) → False := by
  obtain ⟨m,U,V,W,hUV⟩ := hdiv
  obtain ⟨dR,hdR,RR,hRR⟩ := clear R
  obtain ⟨dH,hdH,HH,hHH⟩ := clear H
  obtain ⟨dJ,hdJ,JJ,hJJ⟩ := clear J
  obtain ⟨dU,hdU,UU,hUU⟩ := clear U
  obtain ⟨dV,hdV,VV,hVV⟩ := clear V
  obtain ⟨dW,hdW,WW,hWW⟩ := clear W
  obtain ⟨Lf,_,hLf,_,Nf,hf'⟩ := growth f (ne_zero_of_natDegree_gt hf)
  obtain ⟨Lg,_,hLg,_,Ng,hg'⟩ := growth g (ne_zero_of_natDegree_gt hg)
  obtain ⟨LR,_,hLR,_,NR,hR'⟩ := growth R (ne_zero_of_natDegree_gt hr)
  obtain ⟨LH,UH,hLH,hUH,NH,hH'⟩ := growth H hH
  obtain ⟨LJ,UJ,hLJ,hUJ,NJ,hJ'⟩ := growth J hJ
  obtain ⟨Ta,hTa⟩ := input_large f (max Nf (max NJ 1))
  obtain ⟨Tb,hTb⟩ := input_large g (max Ng (max NH 1))
  let d := f.natDegree
  let k := g.natDegree
  let s := H.natDegree
  let r := J.natDegree
  let e := s*d+r*k
  let D := d*k
  let ε : ℝ := 1 / ((e+1:ℕ):ℝ)
  obtain ⟨K,hK,hK'⟩ := bound_int h (show 0 < ε by dsimp [ε]; positivity)
  let C₀ := dR^2*dU*dV*dW
  let L := (dR:ℝ)*LR
  let CA := (dR:ℝ)*K/L
  let CB := ((dR*C₀:ℕ):ℝ)*(dH:ℝ)*(dJ:ℝ)*UH*UJ
  let G := CB^D*(1/Lg)^(s*d)*(1/Lf)^(r*k)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hCA : 0 < CA := by dsimp only [CA]; positivity
  have hCB : 0 < CB := by dsimp only [CB,C₀]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (max (1/LR) (CA^((e+1)*D)*G^(e+2)))
  refine ⟨max (max Ta Tb) (max (max NR 1) T),?_⟩
  intro a b t ht ha hb
  have htAB := (le_max_left _ _).trans ht
  have htRT := (le_max_right _ _).trans ht
  have htR := (le_max_left _ _).trans htRT
  have hTt := (le_max_right _ _).trans htRT
  have hta := hTa t a ((le_max_left _ _).trans htAB) ha
  have htb := hTb t b ((le_max_right _ _).trans htAB) hb
  have hta' := (le_max_right _ _).trans hta
  have htb' := (le_max_right _ _).trans htb
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from (le_max_right _ _).trans hta')
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from (le_max_right _ _).trans htb')
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from (le_max_right _ _).trans htR)
  have ha' := (hf' a ((le_max_left _ _).trans hta)).1
  have hb' := (hg' b ((le_max_left _ _).trans htb)).1
  rw [ha,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (t:ℝ))] at ha'
  rw [hb,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (t:ℝ))] at hb'
  have haD : (a:ℝ)^d ≤ (1/Lf)*(t:ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hLf,mul_comm]
    exact ha'
  have hbD : (b:ℝ)^k ≤ (1/Lg)*(t:ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hLg,mul_comm]
    exact hb'
  let A := RR.eval (t:ℤ)
  let H₀ := HH.eval (b:ℤ)
  let J₀ := JJ.eval (a:ℤ)
  let B := (dR*C₀)*(H₀.natAbs*J₀.natAbs)
  have hrN := (hR' t ((le_max_left _ _).trans htR)).1
  obtain ⟨hHlow,hHhi⟩ := hH' b ((le_max_left _ _).trans htb')
  obtain ⟨hJlow,hJhi⟩ := hJ' a ((le_max_left _ _).trans hta')
  have hRA := natAbs_cast_eval A dR _ (hRR t)
  have hHA := natAbs_cast_eval H₀ dH _ (hHH b)
  have hJA := natAbs_cast_eval J₀ dJ _ (hJJ a)
  have hHN : H₀ ≠ 0 := by
    have hh : 0 < (H₀.natAbs:ℝ) := by
      rw [hHA]
      exact mul_pos (Nat.cast_pos.mpr hdH) ((mul_pos hLH (pow_pos (by linarith) _)).trans_le hHlow)
    exact Int.natAbs_pos.mp (Nat.cast_pos.mp hh)
  have hJN : J₀ ≠ 0 := by
    have hh : 0 < (J₀.natAbs:ℝ) := by
      rw [hJA]
      exact mul_pos (Nat.cast_pos.mpr hdJ) ((mul_pos hLJ (pow_pos (by linarith) _)).trans_le hJlow)
    exact Int.natAbs_pos.mp (Nat.cast_pos.mp hh)
  have hBp : 0 < B := by
    exact Nat.mul_pos (Nat.mul_pos hdR hC₀)
      (Nat.mul_pos (Int.natAbs_pos.mpr hHN) (Int.natAbs_pos.mpr hJN))
  have hRt : 1 / LR < (t:ℝ) :=
    ((le_max_left _ _).trans_lt hT).trans_le (Nat.cast_le.mpr hTt)
  have hRval : 1 < |((R.eval (t:ℚ):ℚ):ℝ)| := calc
    1 < LR * (t:ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ hLR).mp hRt
    _ ≤ LR * (t:ℝ)^R.natDegree :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ ht₁ hr.ne') hLR.le
    _ ≤ _ := hrN
  have hAd : dR < A.natAbs := by
    have hh : (dR:ℝ) < (A.natAbs:ℝ) := by
      rw [hRA]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hRval (Nat.cast_pos.mpr hdR)
    exact Nat.cast_lt.mp hh
  have hcr := clear_relation m dR dH dJ dU dV dW A H₀ J₀ _ _ _ _ _ _ _ _ _
    (hRR t) (hHH b) (hJJ a) (hUU a) (hVV b) (hWW t) (hUV a b t ha hb)
  have hsup := support_transfer m A H₀ J₀ _ _ _ dR C₀ (dH*dJ) hC₀ hdR hHN hJN hcr
  have hAupper := hK' A dR B hdR hBp hAd hsup
  have hAlower : L * (t:ℝ)^R.natDegree ≤ (A.natAbs:ℝ) := by
    dsimp only [L]
    rw [hRA,mul_assoc]
    exact mul_le_mul_of_nonneg_left hrN (Nat.cast_nonneg _)
  have hAP : (t:ℝ)^R.natDegree ≤ CA*(B:ℝ)^(1+ε) := by
    have hh : (t:ℝ)^R.natDegree * L ≤ (dR:ℝ)*K*(B:ℝ)^(1+ε) := by
      rw [mul_comm]
      exact hAlower.trans hAupper
    have hh' := (le_div_iff₀ hL).mpr hh
    convert hh' using 1
    dsimp only [CA]
    ring
  have hBR : (B:ℝ) ≤ CB*(b:ℝ)^s*(a:ℝ)^r := by
    dsimp only [B]
    push_cast
    rw [hHA,hJA]
    calc
      _ ≤ (dR:ℝ)*(C₀:ℝ)*((dH:ℝ)*(UH*(b:ℝ)^s)*((dJ:ℝ)*(UJ*(a:ℝ)^r))) := by
        gcongr
      _ = _ := by push_cast [CB]; ring
  have hBP : (B:ℝ)^D ≤ G*(t:ℝ)^e :=
    product_growth (by linarith) (by linarith) (by linarith) (by positivity) hCB.le
      (by positivity) (by positivity) haD hbD hBR
  have hdg : e < R.natDegree * D := by simpa only [e,D,d,k,r,s,mul_assoc] using hdeg
  have hfin := separate_powers ht₁ (Nat.cast_nonneg B) hCA.le hG.le hdg hAP hBP
  exact ((le_max_right _ _).trans_lt hT).not_ge (hfin.trans' (Nat.cast_le.mpr hTt))

end Singmaster.Pair

