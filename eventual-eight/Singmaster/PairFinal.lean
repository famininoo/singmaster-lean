import Singmaster.PairBelyi
import Singmaster.PairCritical
import Singmaster.PairEstimate
import Singmaster.SharpConditional
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.FiniteObstruction

/-! The fixed-column input, without a Siegel or BST hypothesis. -/
set_option autoImplicit false
namespace Singmaster
open Polynomial Pair OAI.NumberTheory.ABC

theorem fixed_pair : FixedPairFinite := by
  intro d e hd he
  have hf : 2 ≤ (col d).natDegree := by simpa only [col_deg] using hd
  have hg : (col d).natDegree < (col e).natDegree := by simpa only [col_deg] using he
  obtain ⟨R,H,J,hr,hH,hJ,hdiv,hdeg⟩ :=
    Pair.marked hf hg (Pair.critical_alg hd he)
  obtain ⟨T,hT⟩ := Pair.impossible (Rational.reduction finite_obstruction)
    (col d) (col e) R H J (by omega) (by omega) hr hH hJ hdiv hdeg
  refine ⟨T,fun t ht u v hu hv hu' hv' => ?_⟩
  obtain ⟨_,hua,hut⟩ := hu
  obtain ⟨_,hvb,hvt⟩ := hv
  apply hT u.1 v.1 t ht
  · rw [← hu',Pair.col_eval (by omega),hut]
  · rw [← hv',Pair.col_eval (by omega),hvt]

end Singmaster
