import Growing07.Transport.Repair

/-!
# Lockstep families of transports

The true matrix is chosen before the small prime is specified. Every
auxiliary matrix realizes an exact local copy, while all share the same
formal ordering. Only the graph relay later introduces a common unit.
-/
set_option autoImplicit false
noncomputable section
namespace Singmaster.Growing.Transport

open Singmaster.Growing.Graph OAI.NumberTheory.ABC.Transport
open scoped Classical

variable {σ I D E R : Type} [Fintype σ] [CommRing R] [IsDomain R]
  {s b : ℕ} [NeZero s] {P : Profile σ s} [Fintype D] [Fintype E]
  {L : I → ℕ} {h k : ℝ × ℝ} {r t : ℝ}

def Joint (R : Type) [CommRing R] (P : Profile σ s) (L : I → ℕ) (b : ℕ)
    (x y : D → G σ s ℤ) (x' y' : I → D → G σ s ℤ) (h : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ A : Matrix D D R, Works P x y A h.1 r ∧
    ∀ i, ∃ C : Matrix D D R, Works P (x' i) (y' i) C h.2 r ∧ Copies (L i) b C A

namespace Joint
variable {x y z : D → G σ s ℤ} {x' y' z' : I → D → G σ s ℤ}

omit [IsDomain R] in
theorem mono (u : Joint R P L b x y x' y' h r) (hh : h ≤ k) (hr : r ≤ t) :
    Joint R P L b x y x' y' k t := by
  obtain ⟨A,ha,ha'⟩ := u
  refine ⟨A,ha.mono hh.1 hr, fun i => ?_⟩
  obtain ⟨C,hc,hc'⟩ := ha' i
  exact ⟨C,hc.mono hh.2 hr,hc'⟩

theorem trans (u : Joint R P L b x y x' y' h r) (v : Joint R P L b y z y' z' k t) :
    Joint R P L b x z x' z' (h+k) (r+t) := by
  obtain ⟨A,ha,ha'⟩ := u
  obtain ⟨B,hb,hb'⟩ := v
  refine ⟨B*A,ha.trans hb, fun i => ?_⟩
  obtain ⟨C,hc,hc'⟩ := ha' i
  obtain ⟨D,hd,hd'⟩ := hb' i
  exact ⟨D*C,hc.trans hd,hc'.trans hd'⟩

theorem reindex (u : Joint R P L b x y x' y' h r) (e f : E ≃ D) :
    Joint R P L b (x ∘ e) (y ∘ f) (fun i => x' i ∘ e) (fun i => y' i ∘ f) h r := by
  obtain ⟨A,ha,ha'⟩ := u
  refine ⟨A.submatrix f e,ha.reindex e f, fun i => ?_⟩
  obtain ⟨C,hc,hc'⟩ := ha' i
  exact ⟨C.submatrix f e,hc.reindex e f,hc'.reindex e f⟩

theorem first {x y : E × D → G σ s ℤ} {x' y' : I → E × D → G σ s ℤ}
    (u : ∀ e, Joint R P L b (fun j => x (e,j)) (fun j => y (e,j))
      (fun i j => x' i (e,j)) (fun i j => y' i (e,j)) h r) :
    Joint R P L b x y x' y' h r := by
  choose A ha ha' using u
  refine ⟨firstBlock A,Works.first ha,fun i => ?_⟩
  choose C hc hc' using fun e => ha' e i
  exact ⟨firstBlock C,Works.first hc,Copies.first hc'⟩

theorem block {x y : D × E → G σ s ℤ} {x' y' : I → D × E → G σ s ℤ}
    (u : ∀ e, Joint R P L b (fun j => x (j,e)) (fun j => y (j,e))
      (fun i j => x' i (j,e)) (fun i j => y' i (j,e)) h r) :
    Joint R P L b x y x' y' h r := by
  choose A ha ha' using u
  refine ⟨Matrix.blockDiagonal A,Works.block ha,fun i => ?_⟩
  choose C hc hc' using fun e => ha' e i
  exact ⟨Matrix.blockDiagonal C,Works.block hc,Copies.block hc'⟩

theorem perm {X : Type} {u v : D → X} (hu : Match u v r)
    (f : X → G σ s ℤ) (g : I → X → G σ s ℤ) :
    Joint R P L b (f ∘ u) (f ∘ v) (fun i => g i ∘ u) (fun i => g i ∘ v) 0 r := by
  obtain ⟨e,he⟩ := hu
  have ht (j : X → G σ s ℤ) : Works P (j ∘ u) (j ∘ v) (shuffle R e) 0 r := by
    apply Works.perm
    refine le_trans (b:=((Nat.card {i // u i ≠ v (e i)}):ℝ)) ?_ he
    apply Nat.cast_le.mpr
    exact Nat.card_le_card_of_injective
      (fun i => ⟨i.val,fun h => i.property (congrArg j h)⟩)
      (by intro i k h; apply Subtype.ext; exact Subtype.mk.inj h)
  exact ⟨shuffle R e,ht f,fun i => ⟨shuffle R e,ht (g i),Copies.refl _ _ _⟩⟩

end Joint
end Singmaster.Growing.Transport
