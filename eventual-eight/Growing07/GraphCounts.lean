import Growing07.GraphCellWeights
import OAI.NumberTheory.ABC.Decoder.Ratio

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Graph
open OAI.NumberTheory.ABC.Witt Finsupp

variable {σ : Type*} {s p : ℕ} [Fact p.Prime]

theorem smallWt_le_pow [NeZero s] (i : Slot σ s) :
    smallWt p i ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    (Nat.le_pred_of_lt (i.2.isLt.trans_le (step_le i.1)))

variable [Fintype σ] [NeZero s]

theorem sum_smallWt_le (p : ℕ) [Fact p.Prime] :
    (∑ i : Slot σ s, smallWt p i) ≤ (Fintype.card (Slot σ s) : ℝ)*(p:ℝ)^(s-1) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Slot σ s) _ => smallWt_le_pow (p:=p) i)

@[instance_reducible] private noncomputable def weightedFintype {ι : Type*} [Finite ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (d : ℝ) : Fintype {m : ι →₀ ℕ // weight w m ≤ d} :=
  @Fintype.ofFinite _ (finite_weight_le hw d)

/-- The monomial support of the aperture at small-weight cutoff `d`. -/
def smallMonomials (σ : Type*) [Fintype σ] (s : ℕ) (p : ℕ) [Fact p.Prime] (d : ℝ) :
    Finset (Slot σ s →₀ ℕ) :=
  @Set.toFinset _ {m | weight (smallWt p) m ≤ d}
    (weightedFintype _ (fun i => zero_lt_one.trans_le (smallWt_one_le i)) d)

/-- The monomial support at large-weight cutoff `d`. -/
def largeMonomials (σ : Type*) [Fintype σ] (s : ℕ) [NeZero s] (p : ℕ)
    [Fact p.Prime] (d : ℝ) : Finset (Slot σ s →₀ ℕ) :=
  @Set.toFinset _ {m | weight (largeWt p) m ≤ d}
    (weightedFintype _ (fun i => zero_lt_one.trans_le (largeWt_one_le i)) d)

omit [NeZero s] in
@[simp] theorem mem_smallMonomials {d : ℝ} {m : Slot σ s →₀ ℕ} :
    m ∈ smallMonomials σ s p d ↔ weight (smallWt p) m ≤ d :=
  @Set.mem_toFinset _ _ (weightedFintype _ _ d) _

@[simp] theorem mem_largeMonomials {d : ℝ} {m : Slot σ s →₀ ℕ} :
    m ∈ largeMonomials σ s p d ↔ weight (largeWt p) m ≤ d :=
  @Set.mem_toFinset _ _ (weightedFintype _ _ d) _

omit [NeZero s] in
theorem smallMonomials_card_pos {d : ℝ} (hd : 0 ≤ d) :
    0 < (smallMonomials σ s p d).card :=
  Finset.card_pos.mpr ⟨0, mem_smallMonomials.mpr (by simpa using hd)⟩

theorem slot_card_pos : 0 < Fintype.card (Slot σ s) := by
  let r : Root σ s := .inr ⟨0, by simp⟩
  let i : Slot σ s := ⟨r, ⟨0, step_pos r⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨i⟩

set_option linter.style.haveILetI false in
omit [NeZero s] in
private theorem count_ratio_aux {X : Type*} [Fintype X]
    {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    {f : X → Slot σ s →₀ ℕ} (hf : Function.Injective f)
    (h : ∀ x, weight (smallWt p) (f x) + ∑ i : Slot σ s, smallWt p i ≤ a*C) :
    (Fintype.card X : ℝ) ≤ C^Fintype.card (Slot σ s)*(smallMonomials σ s p a).card := by
  letI inst := weightedFintype (smallWt (σ:=σ) (s:=s) p)
    (fun i => zero_lt_one.trans_le (smallWt_one_le i)) a
  have hc := OAI.NumberTheory.ABC.Decoder.count_ratio (w:=smallWt p)
    (fun i => (smallWt_one_le i).trans' zero_le_one) hf ha hC h
  have he : (smallMonomials σ s p a).card = @Fintype.card _ inst :=
    @Set.toFinset_card _ {m | weight (smallWt p) m ≤ a} inst
  rw [he]
  exact hc

/-- Ratio of the large-weight and small-weight dimensions. -/
theorem largeMonomials_card_div_smallMonomials_card_le
    {a₀ L₀ q : ℝ} (ha : 0 < a₀) (hq : 0 < q) (hL : 0 ≤ L₀) :
    ((largeMonomials σ s p (L₀*q*(p:ℝ)^(s-1))).card : ℝ) /
      (smallMonomials σ s p (a₀*q*(p:ℝ)^(s-1))).card ≤
      ((L₀ + (Fintype.card (Slot σ s) : ℝ)/q)/a₀)^Fintype.card (Slot σ s) := by
  let P := (p:ℝ)^(s-1)
  let W₀ := Fintype.card (Slot σ s)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 < (W₀:ℝ) := by exact_mod_cast (slot_card_pos (σ:=σ) (s:=s))
  have hC : 0 < (L₀+(W₀:ℝ)/q)/a₀ := by positivity
  let X := ↥(largeMonomials σ s p (L₀*q*P))
  have hc := count_ratio_aux (p:=p) (X:=X) (a:=a₀*q*P) (C:=(L₀+(W₀:ℝ)/q)/a₀)
    (by positivity) hC (f := fun x => x.val) Subtype.val_injective ?_
  · rw [div_le_iff₀]
    · simpa [X, W₀, P] using hc
    · change (0:ℝ) < ((smallMonomials σ s p (a₀*q*P)).card : ℝ)
      exact_mod_cast (smallMonomials_card_pos (σ:=σ) (s:=s) (p:=p)
        (d:=a₀*q*P) (by positivity))
  · intro x
    have hx := mem_largeMonomials.mp x.property
    calc
      _ ≤ L₀*q*P + (W₀:ℝ)*P :=
        add_le_add ((OAI.NumberTheory.ABC.Witt.weight_mono (smallWt_le_largeWt p) x.val).trans hx) (sum_smallWt_le p)
      _ = _ := by field_simp

/-- Growth of the small-weight dimension when its aperture is increased. -/
theorem smallMonomials_card_growth
    {a₀ t q : ℝ} (ha : 0 < a₀) (hq : 0 < q) (ht : 0 ≤ t) :
    ((smallMonomials σ s p ((a₀+t)*q*(p:ℝ)^(s-1))).card : ℝ) /
      (smallMonomials σ s p (a₀*q*(p:ℝ)^(s-1))).card ≤
      (1+(t+(Fintype.card (Slot σ s) : ℝ)/q)/a₀)^Fintype.card (Slot σ s) := by
  let P := (p:ℝ)^(s-1)
  let W₀ := Fintype.card (Slot σ s)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hC : 0 < 1+(t+(W₀:ℝ)/q)/a₀ := by positivity
  let X := ↥(smallMonomials σ s p ((a₀+t)*q*P))
  have hc := count_ratio_aux (p:=p) (X:=X) (a:=a₀*q*P) (C:=1+(t+(W₀:ℝ)/q)/a₀)
    (by positivity) hC (f := fun x => x.val) Subtype.val_injective ?_
  · rw [div_le_iff₀]
    · simpa [X, W₀, P] using hc
    · change (0:ℝ) < ((smallMonomials σ s p (a₀*q*P)).card : ℝ)
      exact_mod_cast (smallMonomials_card_pos (σ:=σ) (s:=s) (p:=p)
        (d:=a₀*q*P) (by positivity))
  · intro x
    calc
      _ ≤ (a₀+t)*q*P + (W₀:ℝ)*P :=
        add_le_add (mem_smallMonomials.mp x.property) (sum_smallWt_le p)
      _ = _ := by field_simp; ring

end Singmaster.Growing.Graph
