import EEPRH.JointTower
import Mathlib.Tactic.NormNum

/-!
# Scale invariance does not manufacture an expanding-mode detector

The one-patch tower below is legal, exactly scale-compatible, and recoverable
at every depth.  Nevertheless no `ExpandingModeDetector` exists because every
finite patch is legal.  This tiny countermodel prevents the detector required
by the RH route from being inferred merely from the abstract tower laws.

The concrete EEP must derive its detector from additional normalized
arithmetic matching or passivity rules.
-/

namespace EEPRH

/-- A scale-compatible tower with exactly one legal patch at every depth. -/
def onePatchTower : JointPatchTower where
  Patch := fun _ => Unit
  Legal := fun _ => True
  restrict := fun _ => ()
  inflate := fun _ => ()
  restrict_inflate := by
    intro J x
    cases x
    rfl

/--
Legality, restriction, and inflation alone do not force a finite obstruction
for expanding modes.
-/
theorem onePatchTower_has_no_expandingModeDetector :
    ¬ Nonempty (ExpandingModeDetector onePatchTower) := by
  rintro ⟨D⟩
  obtain ⟨J, hillegal⟩ := D.forbidden 2 (by norm_num)
  exact hillegal trivial

end EEPRH
