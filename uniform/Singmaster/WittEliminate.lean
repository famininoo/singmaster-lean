import Singmaster.WittRep
import OAI.NumberTheory.ABC.Zero.Eliminate
import OAI.NumberTheory.ABC.Zero.Wronskian

/-!
# Eliminate top-slot tangent components at unbounded side lengths

Follows the full-length tangent argument in OAI/NumberTheory/ABC/Zero/Eliminate.lean
(at d8a83e95f2784780115951f4e26343f0de305676), using *energy* for
nilpotence and keeping the actual bounded polynomial combination
throughout, in place of pointwise lower indices.
-/

set_option autoImplicit false
noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero MvPolynomial
variable {σ K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime]
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s K} {a : ℕ} {k l : Fin s}
local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

structure WCarrier (p : ℕ) [Fact p.Prime] (m : σ → ℕ) (d r : ℝ)
    (f g : WP σ s K) : Prop where
  ne : g ≠ 0
  box : WBox p m d g
  rep : WRep p m d r f g

namespace WCarrier

theorem mono (hf : WCarrier p m d r f g) (he : d ≤ e) (ht : r ≤ t) :
    WCarrier p m e t f g :=
  ⟨hf.ne, hf.box.mono he, hf.rep.mono he ht⟩

omit [DecidableEq σ] in
private theorem preserve (i : σ) (k : Fin s) {j : σ} {l : Fin s}
    (hf : D p j l g = 0) (n : ℕ) : D p j l ((D p i k)^[n] g) = 0 := by
  rw [(commute_D p j i l k).iterate_right n g, hf]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (i : σ) (k : Fin s) (hf : g ≠ 0)
    (ha : (D p i k)^[a] g = 0) :
    ∃ n < a, (D p i k)^[n] g ≠ 0 ∧ ∀ j > n, (D p i k)^[j] g = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] g = 0
    · obtain ⟨n,hn,h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro j hj
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

variable [CharP K p]

theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : WCarrier p m (a*P[k]) r f g) :
    ∃ q, WCarrier p m (jump a * P[k]) (r + a*P[l]) f q ∧
      D p i k q = 0 ∧ ∀ j, D p j k g = 0 → D p j k q = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne
    (iterate_D_eq_zero_of_energy i k (by omega) a hf.box.en)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] g)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) g n hne hkill
  have hM (x y : Fin (n + 1)) : WBox p m (a*P[k]) (M x y) :=
    (hf.box.iter i k _).iter i l _
  have hb : ((n:ℝ)+1)*(a*P[k]) ≤ jump a * P[k] := by
    rw [jump, Nat.cast_mul, Nat.cast_add_one, mul_assoc]
    gcongr; omega
  have hr (x : Fin (n+1)) : WRep p m (a*P[k]) (r + a*P[l]) f (M x 0) :=
    (hf.rep.iter i l x.val).mono le_rfl (by gcongr; omega)
  refine ⟨M.det, ⟨hne', (WBox.det hM).mono ?_, (WRep.det_col hM hr).mono hb le_rfl⟩, hz, ?_⟩
  · simpa using hb
  · intro j hj
    exact killed_det _ M (fun x y => preserve i l (preserve i k hj _) _)

theorem eliminate_set (hkl : k.val = l.val + 1) (hf : WBox p m (a*P[k]) f)
    (hne : f ≠ 0) (u : Finset σ) :
    ∃ q, WCarrier p m (jump^[u.card] a * P[k]) (jump^[u.card] a * P[l]) f q ∧
      ∀ i ∈ u, D p i k q = 0 := by
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨f, ⟨hne, hf, WRep.refl (by positivity) (by positivity)⟩, by simp⟩
  | @insert i u hi ih =>
    obtain ⟨g,hg,hkill⟩ := ih
    obtain ⟨q,hq,hqi,hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hi, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

variable [NeZero s]

theorem kill_base (hf : WCarrier p m d r f g) (h : ∀ i, D p i k g = 0)
    (u : Finset σ) :
    ∃ q, WCarrier p m d (r + u.card * P[k]) f q ∧ (∀ i, D p i k q = 0) ∧
      ∀ i ∈ u, D p i 0 q = 0 := by
  induction u using Finset.induction_on with
  | empty => exact ⟨g, by simpa, h, by simp⟩
  | @insert i u hi ih =>
    obtain ⟨q, hq, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hq.ne he
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_, ⟨hne, hq.box.iter i 0 n, (hq.rep.iter i 0 n).mono le_rfl ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n+1) (by omega)
      · exact preserve i 0 (hbase j h) n


/-- One full descent. No power boosting and no height-dependent side loss. -/
theorem descend [Fintype σ] [PerfectRing K p] (hkl : k.val = l.val + 1)
    (ha : jump^[Fintype.card σ] a ≤ p) (hne : f ≠ 0) (hf : WBox p m (a*P[k]) f) :
    ∃ q, q ≠ 0 ∧ WBox p m (jump^[Fintype.card σ] a * P[l]) q ∧
      WRep p m (jump^[Fintype.card σ] a * P[k])
        (((Fintype.card σ:ℝ)+1)*P[k]) f (q^p) := by
  obtain ⟨g,hg,hkill⟩ := eliminate_set hkl hf hne Finset.univ
  obtain ⟨u,hu,_,hbase⟩ := kill_base hg (fun i => hkill i (Finset.mem_univ i)) Finset.univ
  obtain ⟨q,rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ] at hu
  have hb := hu.box
  rw [hkl, pow_succ', mul_left_comm] at hb
  refine ⟨q, (pow_ne_zero_iff (Fact.out (p := p.Prime)).ne_zero).mp hu.ne, hb.root,
    hu.rep.mono le_rfl ?_⟩
  rw [add_mul, one_mul, add_comm _ (_ * P[k])]
  exact add_le_add_right (by rw [hkl, pow_succ']; gcongr) _

end WCarrier
end Singmaster
