import Singmaster.ShortTail
import Growing07.Outer
import Singmaster.Inner

/-! Both outer estimates in one environment, and the unconditional
MRSTT theorem. NarrowScale is supplied by the sharper slot lemma. -/
set_option autoImplicit false
namespace Singmaster

theorem joined (h : ∃ s q : ℕ, WittScale s q ∧ Probes.NarrowScale s q)
    (hfix : FixedPairFinite) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t ≥ T, (solutions t).ncard ≤ 8 ∧ N t ≤ 8 :=
  sharp_from_scale h Growing.outer hfix (publishedInner_of_input mrstt)

end Singmaster
