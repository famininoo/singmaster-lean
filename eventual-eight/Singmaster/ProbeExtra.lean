import Singmaster.ProbeCoords

set_option autoImplicit false
noncomputable section
namespace Singmaster.Probes

/-- Addresses of the row, quotient and remainder digits. The certificate
needs only the resulting identities, not independence of the addresses. -/
structure Extra (d k E h : ℕ) where
  a : Fin (k/d+2) → Fin (data k)
  y : Fin (data k)
  v : Fin (E+1) → Fin (E*k+1) → Fin (h*k) → Fin (data k)
  neg : Fin (E+1) → Fin (E*k+1) → Fin (data k)
  w : Fin (E+1) → Fin (E*k+1) → Fin (2*E*k+2) → Fin (data k)

variable {d k E h : ℕ}

def Extra.Ready (D : Extra d k E h) (θ G : ℕ) (b : Fin (data k) → ℕ) : Prop :=
  d ≤ (∑ i, θ^i.val * b (D.a i)) ∧
  Nat.descFactorial (∑ i, θ^i.val * b (D.a i)) d = G * b D.y ∧
  ∀ e : Fin (E+1), ∀ i : Fin (E*k+1),
    G^e.val * θ^i.val + b (D.neg e i) =
    (∑ j, θ^j.val * b (D.v e i j)) + G^h * (∑ j, θ^j.val * b (D.w e i j))

end Singmaster.Probes

