import EEPRH.JointTower
import EEPRH.Riemann

/-!
# Riemann hypothesis from a concrete joint Euler--EEP tower

This theorem is the finite-forbidden-patch endpoint.  It does not assume a
Hilbert-space recovery norm.  Its concrete inputs are instead:

* legal projectively compatible patches for every nontrivial zeta zero;
* a finite detector for every multiplier greater than one;
* an arithmetic bridge to that multiplier; and
* critical reflection.
-/

namespace EEPRH

/--
A concrete legal joint Euler tower and finite expanding-mode detector imply
mathlib's exact `RiemannHypothesis` proposition.
-/
theorem riemannHypothesis_of_joint_eep
    {X : JointPatchTower}
    (Z : JointEulerRealization X IsNontrivialRiemannZero)
    (D : ExpandingModeDetector X)
    (B : EulerModeBridge X IsNontrivialRiemannZero Z D)
    (hreflect : HasCriticalReflection IsNontrivialRiemannZero) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff]
  exact B.criticalLineHypothesis hreflect

end EEPRH
