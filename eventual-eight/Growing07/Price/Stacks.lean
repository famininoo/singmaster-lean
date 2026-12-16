import Growing07.Price.Local
import OAI.NumberTheory.ABC.Cost.MarkedTools

set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter


/-- A shared zero row for pullbacks, auxiliary and true rows. -/
abbrev Tag (A B : Type) := Option (A ⊕ B)

variable {K X A B : Type} [Field K] {L : Layout Plane X} {M : Plane}

def stackL (L : Layout Plane X) (M : Plane) (A B : Type) : Layout Plane (Tag A B × X) :=
  (Layout.atom M _).prod L

def stack {R : Type} [Zero R] (u : A → X → R) (c : B → X → R) : Tag A B × X → R
  | (none, _) => 0
  | (some (.inl i), x) => u i x
  | (some (.inr j), x) => c j x

section
variable {R R' : Type} [CommRing R] [CommRing R']

@[simp] lemma stack_map (f : R →+* R') (u : A → X → R) (c : B → X → R) :
    f ∘ stack u c = stack (fun a => f ∘ u a) (fun b => f ∘ c b) := by
  funext ⟨i,x⟩
  rcases i with _|(_|_) <;> simp [stack]

lemma stack_sub (u u' : A → X → R) (c c' : B → X → R) :
    stack u c - stack u' c' = stack (u - u') (c - c') := by
  funext ⟨i,x⟩
  rcases i with _|(_|_) <;> simp [stack]

lemma stack_ne_zero (u : A → X → R) {c : B → X → R} (hc : c ≠ 0) : stack u c ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hj
  exact Function.ne_iff.mpr ⟨(some (.inr j),x),hx⟩

end

theorem stackL_supp {s : Set Plane} (A B : Type) (hL : L.supp ⊆ s) (hm : M ∈ s) :
    (stackL L M A B).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hm)) hL)

variable [Finite X] [Fintype A] [Finite B]
  {u : A → X → K} {d c e : B → X → K}

/-- Select either sort of letter using only the distinguished-position
flag and the output tag at M. No cost log m is paid on this side. -/
theorem marked_stack_diff (H : ColdPrice K) (m : ℕ)
    (h : c = e ∨ c - e = d) :
    H.val (wave (stackL L M A B) M m)
        (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c -
          stack (0 : A → X → K) e)) ≤
      ↑((m : ℝ) * H.real (stackL L M A B) (stack u d)) := by
  classical
  let choose (b : Bool) (tag : Tag A B) : Tag A B :=
    match tag with
    | none => none
    | some (.inl a) => if b then none else some (.inl a)
    | some (.inr j) => if b ∧ c ≠ e then some (.inr j) else none
  refine markedTensor_price_le _ _ _ _ _ _ _ (fun (b,t,x) => (choose b t,x)) ?_ ?_ ?_
  · rintro s ⟨b,t,x⟩ ⟨b',t',x'⟩ ⟨hb,ht,hx⟩
    exact ⟨fun eq => congrArg₂ choose (hb eq) (ht eq), hx⟩
  · rintro ⟨t,x⟩
    rcases t with _|(_|_) <;> simp [stack,choose]
  · rintro ⟨t,x⟩
    rcases t with _|(_|_) <;> simp [stack,choose]
    by_cases he : c = e
    · simp [he]
    rw [ite_eq_right he]
    rw [← h.resolve_left he]
    rfl

/-- Recovered true rows; coefficients may depend on the M-index y of the
transport matrix, in addition to the tag and the finite place. -/
def rows (u : A → X → K) (g : B → X → A → K) (b : B) (x : X) : K :=
  ∑ a, u a x * g b x a

theorem stack_res {g : B → X → A → K}
    (hg : ∀ b a, L.At M (fun x => g b x a)) :
    (stackL L M A B).Res (stack u d) (stackL L M A B) (stack u (d + rows u g)) := by
  classical
  let f (z : (Tag A B × X) × Option A) : Tag A B × X :=
    match z.2 with
    | none => z.1
    | some a => (some (.inl a),z.1.2)
  let k (z : (Tag A B × X) × Option A) : K :=
    match z.2, z.1.1 with
    | none, _ => 1
    | some a, some (.inr b) => g b z.1.2 a
    | _, _ => 0
  let N := Layout.atom M (Option A)
  have hf : ((stackL L M A B).prod N).Local (stackL L M A B) f := by
    rintro s ⟨⟨t,x⟩,a⟩ ⟨⟨t',x'⟩,a'⟩ ⟨⟨ht,hx⟩,ha⟩
    constructor
    · intro eq
      obtain rfl : t = t' := ht eq
      obtain rfl : a = a' := ha eq
      cases a <;> rfl
    · cases a <;> cases a' <;> exact hx
  have hk : ((stackL L M A B).prod N).At M k := by
    rintro ⟨⟨t,x⟩,a⟩ ⟨⟨t',x'⟩,a'⟩ ⟨⟨ht,hx⟩,ha⟩
    obtain rfl : t = t' := ht rfl
    obtain rfl : a = a' := ha rfl
    cases a with
    | none => rfl
    | some a =>
      rcases t with _|(_|b)
      · rfl
      · rfl
      · exact hg b a x x' hx
  convert Layout.res_pull_contract (stack u d) hf hk.pure using 1
  funext ⟨t,x⟩
  rw [Fintype.sum_option]
  rcases t with _|(_|b) <;> simp [stack,k,f,rows]


lemma stack_true :
    (stackL L M A B).Res (stack u d) (stackL L M A B) (stack 0 d) := by
  let f (z : Tag A B × X) : Tag A B × X :=
    match z.1 with
    | some (.inr _) => z
    | _ => (none,z.2)
  have hf : (stackL L M A B).Local (stackL L M A B) f := by
    rintro s ⟨t,x⟩ ⟨t',x'⟩ ⟨ht,hx⟩
    constructor
    · intro eq
      obtain rfl : t = t' := ht eq
      rcases t with _|(_|_) <;> rfl
    · rcases t with _|(_|_) <;> rcases t' with _|(_|_) <;> exact hx
  convert Layout.res_pull (stack u d) hf using 1
  funext ⟨t,x⟩
  rcases t with _|(_|_) <;> rfl

lemma stack_residual {g : B → X → A → K}
    (hg : ∀ b a, L.At M (fun x => g b x a)) :
    (stackL L M A B).Res (stack u d) (stackL L M A B)
      (stack u d - stack u (rows u g)) := by
  have hn : ∀ b a, L.At M (fun x => (-g) b x a) :=
    fun b a x y h => congrArg Neg.neg (hg b a x y h)
  have hh : rows u (-g) = -rows u g := by
    funext b x
    simp [rows,Finset.sum_neg_distrib]
  rw [stack_sub, sub_self, sub_eq_add_neg d, ← hh]
  exact (stack_res hn).trans stack_true

omit [Finite X] [Finite B] [Fintype A] in
theorem stack_bound {v : AbsoluteValue K ℝ} {a : ℝ} {x : Tag A B × X}
    (hu : ∀ i x, v (u i x) ≤ Real.exp a) (hd : ∀ j x, v (d j x) ≤ Real.exp a) :
    v (stack u d x) ≤ Real.exp a := by
  rcases x with ⟨_|(i|j),x⟩
  · simpa [stack] using (Real.exp_pos a).le
  · exact hu i x
  · exact hd j x

variable [NumberField K] {H : ColdPrice K}

/-- Assembly-ready local transfer. The inputs are the actual linear
combinations of the auxiliary rows in the true rows, on all places over
each rational prime. No restriction or height claim about their
coefficients is needed away from that place. -/
theorem Coherent.cheap_stack (hH : Coherent H) {S : Finset Nat.Primes}
    {s : Finset Plane} {m a : ℝ}
    (hm : 1 ≤ m) (ha : 0 < a)
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hw : 0 < Flat.width s)
    (hgap : 2 * m^2 * (2 * Flat.width s ^ 2 + 1) * Price.arch (stack u d) < a * S.card)
    (hi : ∀ x, IsIntegral ℤ (stack u d x)) (hn : d ≠ 0)
    (hr : ∀ v : FinPlace K, v.resPrime ∈ S → ∃ g : B → X → A → K,
      (∀ b a, L.At M (fun x => g b x a)) ∧
      ∀ b x, v.abv (d b x - rows u g b x) ≤ Real.exp (-a)) :
    stack u (0 : B → X → K) ≠ 0 ∧
    m * (H.real (stackL L M A B) (stack u d) -
      H.real (stackL L M A B) (stack u 0)) < 1 := by
  refine hH.cheap_extra hm ha ⟨M,hM⟩ (stackL_supp A B hL hM) hw hgap hi
    (stack_ne_zero u hn) ?_
  intro v hv
  obtain ⟨g,hg,he⟩ := hr v hv
  refine ⟨stack u (rows u g), ?_, stack_residual hg, ?_⟩
  · simpa only [zero_add] using
      (stack_res (d := (0 : B → X → K)) (u := u) hg)
  · rintro ⟨_|(i|j),x⟩
    · simpa [stack] using (Real.exp_pos (-a)).le
    · simpa [stack] using (Real.exp_pos (-a)).le
    · exact he j x


omit [Finite X] [Finite B] in
/-- A direct bridge from congruences in 𝓞 K. -/
lemma rows_error_of_mem {u : A → X → 𝓞 K} {d : B → X → 𝓞 K}
    {g : B → X → A → 𝓞 K}
    {v : FinPlace K} {n : ℕ} {a : ℝ} (b : B) (x : X)
    (hm : d b x - ∑ i, u i x * g b x i ∈ (v.asIdeal ^ v.e)^n)
    (hn : a ≤ n * Real.log v.resPrime.val) :
    v.abv ((d b x : K) -
      rows (fun i z => (u i z : K)) (fun j z i => (g j z i : K)) b x) ≤ Real.exp (-a) := by
  have h := (mem_ramified_sub_iff v rfl _ _ n).mp hm
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hn))
  simpa [rows] using h

end Singmaster.Growing.Price
