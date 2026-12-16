import Singmaster.WittJetProduct
import Singmaster.WittChunk
import Singmaster.WittGlobal
import Singmaster.WittExpansion
import Singmaster.WittRemainder

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {n : Fin 2 → ℕ} {v : Fin 2 → ℝ} {b t D B : ℕ} {r d e c z ρ : ℝ}
variable {F H : WP (Fin 2) s K}

/-- Retain a cheap polynomial in the two source variables.
After multiplication by the initial base power the difference
admits a stronger, bounded all-center factorization. -/
def WSplit (S : Set (σ → W p s K)) (M : σ → ℕ) (g : σ)
    (x : Fin 2 → σ) (n : Fin 2 → ℕ) (v : Fin 2 → ℝ)
    (b t : ℕ) (r d e z : ℝ) (F : WP (Fin 2) s K) : Prop :=
  ∃ A, WBox p n d A ∧ Deg (scaledWt p v) e A ∧
    JetFactor S M g t r z (X (g,(0:Fin s))^b *
      waeval (p := p) (fun j => wx (x j)) (F-A))

namespace WSplit

theorem low (hf : WBox p n d F) (he : Deg (scaledWt p v) e F) :
    WSplit S M g x n v b t r d e z F := by
  refine ⟨F,hf,he,?_⟩
  rw [sub_self,map_zero,mul_zero]
  exact JetFactor.zero

theorem high (hf : JetFactor S M g t r z (X (g,(0:Fin s))^b *
    waeval (p := p) (fun j => wx (x j)) F)) :
    WSplit S M g x n v b t r d e z F := by
  refine ⟨0,WBox.zero,Deg.zero,?_⟩
  rw [sub_zero]
  exact hf

theorem zero : WSplit S M g x n v b t r d e z 0 := low WBox.zero Deg.zero

theorem add (hf : WSplit S M g x n v b t r d e z F) (hh : WSplit S M g x n v b t r d e z H) :
    WSplit S M g x n v b t r d e z (F+H) := by
  obtain ⟨A,hA,ha,hf'⟩ := hf
  obtain ⟨B,hB,hb,hh'⟩ := hh
  refine ⟨A+B,hA.add hB,ha.add hb,?_⟩
  rw [add_sub_add_comm,map_add,mul_add]
  exact hf'.add hh'

theorem sum {ι : Type*} {u : Finset ι} {Q : ι → WP (Fin 2) s K}
    (hQ : ∀ j ∈ u, WSplit S M g x n v b t r d e z (Q j)) :
    WSplit S M g x n v b t r d e z (∑ j ∈ u, Q j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact add (hQ _ (Finset.mem_insert_self _ _)) (ih (fun a ha => hQ _ (Finset.mem_insert_of_mem ha)))

end WSplit

omit [NeZero s] in
theorem WBox.waeval_axes (hf : WBox p n d F) (hd : 0 ≤ d)
    (hx : Function.Injective x) (hm : ∀ j, n j ≤ M (x j)) :
    WBox p M d (waeval (p := p) (fun j => wx (R := K) (x j)) F) := by
  simpa only [map_zero,sub_zero] using hf.embed hd hx hm (fun _ => 0)


variable [CharP K p]
local notation "P" => p^(s-1)
local notation "Pℝ" => ((p:ℝ)^(s-1))

/-- Split a single term, retaining it for small extracted power,
otherwise replacing the base powers in all jets. -/
theorem wSplit_term (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ) (n : Fin 2 → ℕ)
    (hx : Function.Injective x) (hm : ∀ i, n i ≤ M (x i)) (hg : 1 ≤ M g)
    (hy : ∀ i, 1 ≤ M (y i)) (v : Fin 2 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i*n i ≤ c)
    (b t D : ℕ) {j k : ℕ} (hj : j ≤ D) (hk : k ≤ D)
    (hF : WBox p n ((D+2:ℝ)*Pℝ) F)
    (he : Deg (scaledWt p v) ((ρ*D+2*c)*Pℝ) F) :
    WSplit (wCenters p s K x g y n) M g x n v (b*P) (t*P) (Pℝ/2)
      ((3*D+2:ℝ)*Pℝ) ((ρ*D+(↑(t-b)+2)*c)*Pℝ) ((5*D+b+2:ℝ)*Pℝ)
      ((wAxisChunk K s 0 (n 0) P)^j * (wAxisChunk K s 1 (n 1) P)^k * F) := by
  have hcap : 0 ≤ c := (mul_nonneg (hv 0) (Nat.cast_nonneg _)).trans (hc 0)
  have hP : 0 ≤ Pℝ := by positivity
  by_cases h : b+j+k < t
  · apply WSplit.low
    · have h₀ := (wAxisChunk_box (K:=K) (p:=p) (s:=s) n 0 P).pow j
      have h₁ := (wAxisChunk_box (K:=K) (p:=p) (s:=s) n 1 P).pow k
      refine ((h₀.mul h₁).mul hF).mono ?_
      push_cast
      have hsum : (j:ℝ)+k ≤ 2*D := by exact_mod_cast (show j+k ≤ 2*D from by omega)
      linarith [mul_le_mul_of_nonneg_right hsum hP]
    · have h₀ := (wAxisChunk_deg_scaledWt (K:=K) (p:=p) (s:=s) n 0 P v (hv 0) (hc 0)).pow j
      have h₁ := (wAxisChunk_deg_scaledWt (K:=K) (p:=p) (s:=s) n 1 P v (hv 1) (hc 1)).pow k
      refine ((h₀.mul h₁).mul he).mono ?_
      rw [Nat.cast_pow]
      have hsum : (j:ℝ)+k ≤ ↑(t-b) := by exact_mod_cast (show j+k ≤ t-b from by omega)
      linarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hcap hP)]
  · apply WSplit.high
    rw [map_mul,map_mul,map_pow,map_pow]
    have h₀ := (wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g n M 0 (hy 0)).pow j
    have h₁ := (wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g n M 1 (hy 1)).pow k
    have h₂ := (h₀.mul h₁).mul_right (hF.waeval_axes (by positivity) hx hm)
    have ht : t*P ≤ b*P+(P*j+P*k) := by
      calc
        _ ≤ (b+j+k)*P := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    refine ((JetFactor.base_pow _ _ _ _ _).mul_weaken h₂ hg ht).mono ?_ le_rfl
    push_cast
    have hsum : (j:ℝ)+k ≤ 2*D := by exact_mod_cast (show j+k ≤ 2*D from by omega)
    linarith [mul_le_mul_of_nonneg_right hsum hP]


/-- The bounded monic reduction of A.4, including an explicit
positive-slot contribution ρD and a polynomial quotient on every jet. -/
theorem witt_split (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ) (n : Fin 2 → ℕ)
    (hx : Function.Injective x) (hn : ∀ i, 0 < n i)
    (hm : ∀ i, n i ≤ M (x i)) (hg : 1 ≤ M g) (hy : ∀ i, 1 ≤ M (y i))
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ρ) (hc : ∀ i, v i*n i ≤ c)
    (b t D : ℕ) (hF : WBox p n ((D:ℝ)*Pℝ) F) :
    WSplit (wCenters p s K x g y n) M g x n v (b*P) (t*P) (Pℝ/2)
      ((3*D+2:ℝ)*Pℝ) ((ρ*D+(↑(t-b)+2)*c)*Pℝ) ((5*D+b+2:ℝ)*Pℝ) F := by
  have hF' : WBox p n ((D:ℝ)*((P:ℕ):ℝ)) F := by simpa only [Nat.cast_pow] using hF
  have hF'' := hF'
  rw [show n = ![n 0,n 1] from funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)] at hF''
  have hP : 0 < P := pow_pos (Fact.out (p := p.Prime)).pos _
  obtain ⟨U,V,hUV,heq⟩ :=
    exists_witt_axis_expansion (n 0) (n 1) D P (hn 0) (hn 1) hP F hF''
  rw [heq]
  apply WSplit.sum
  intro a ha
  apply WSplit.sum
  intro j hj
  apply WSplit.sum
  intro k hk
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hU := (hUV a ha j hj').1
  have hV := (hUV a ha k hk').2
  have hb := hF'.wittRemainderTerm ha (U a j) (V a k) hU hV
  have he := hF'.deg_scaledWt_wittRemainderTerm ha (U a j) (V a k) hU hV v hv hc
  rw [Nat.cast_pow] at hb he
  exact wSplit_term x y g M n hx hm hg hy v (fun i => (hv i).1) hc b t D hj' hk' hb he

end Singmaster
