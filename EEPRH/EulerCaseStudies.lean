import EEPRH.EulerCombinations
import EEPRH.PenroseObstruction

/-!
# Exact case-study interfaces

This file connects the general completion theory to two concrete failure
patterns.

* `converterAttemptSystem` packages the already-proved native Penrose
  access-structure obstruction: a secret-independent terminal view cannot be
  locally converted into a correctly decodable source view.
* `PenroseRigidityCertificate` states the stronger, presentation-invariant
  geometric theorem still required to exclude every native Penrose
  extension.

The distinction is intentional.  Lean proves all consequences of each exact
premise but does not promote the first, narrower obstruction into the second.
-/

namespace EEPRH

open EulerPatchSystem

/-- One proposed local conversion from a terminal view into a decodable view. -/
structure ConverterAttempt
    (Secret View Target : Type)
    (terminalView : Secret → View) where
  convert : View → Target
  decode : Target → Secret
  correct :
    Function.LeftInverse decode
      (fun secret => convert (terminalView secret))

/--
The depth-independent patch system whose patches are correct converter
attempts.  If the access-structure obstruction applies, this patch system is
empty already at depth zero.
-/
def converterAttemptSystem
    (Secret View Target : Type)
    (terminalView : Secret → View) :
    EulerPatchSystem where
  Patch _ := ConverterAttempt Secret View Target terminalView
  Legal _ := True
  project _ attempt := attempt
  project_refl _ := rfl
  project_trans _ _ _ := rfl
  project_legal _ _ _ := trivial

/--
The existing access-structure theorem makes every converter-attempt type
empty when two distinct secrets have the same terminal view.
-/
theorem converterAttempt_isEmpty
    {Secret View Target : Type}
    (terminalView : Secret → View)
    (hconstant : ∀ s t : Secret, terminalView s = terminalView t)
    (s t : Secret)
    (hdistinct : s ≠ t) :
    IsEmpty (ConverterAttempt Secret View Target terminalView) := by
  constructor
  intro attempt
  exact
    (no_correct_converter_of_constant_view
      terminalView hconstant s t hdistinct)
      ⟨attempt.convert, attempt.decode, attempt.correct⟩

/-- The frozen native converter carrier has a finite obstruction at depth 0. -/
theorem converterAttempt_finite_obstruction
    {Secret View Target : Type}
    (terminalView : Secret → View)
    (hconstant : ∀ s t : Secret, terminalView s = terminalView t)
    (s t : Secret)
    (hdistinct : s ≠ t) :
    ¬ ∃ p :
        (converterAttemptSystem Secret View Target terminalView).Patch 0,
        (converterAttemptSystem Secret View Target terminalView).Legal p := by
  rintro ⟨attempt, _⟩
  change ConverterAttempt Secret View Target terminalView at attempt
  letI : IsEmpty (ConverterAttempt Secret View Target terminalView) :=
    converterAttempt_isEmpty terminalView hconstant s t hdistinct
  exact isEmptyElim attempt

/--
The stronger presentation-invariant Penrose theorem required by the proposed
universal classification.
-/
structure PenroseRigidityCertificate
    (P : EulerPatchSystem) : Prop where
  noGlobalEulerCompletion :
    ¬ Nonempty P.Branch

/--
A proved Penrose rigidity certificate plus finite local complexity produces a
finite Euler obstruction.
-/
theorem PenroseRigidityCertificate.finiteObstruction
    {P : EulerPatchSystem}
    [∀ depth : ℕ, Finite (P.Patch depth)]
    (certificate : PenroseRigidityCertificate P) :
    ∃ depth : ℕ, ¬ ∃ p : P.Patch depth, P.Legal p :=
  P.finite_obstruction_of_no_branch
    certificate.noGlobalEulerCompletion

/--
A base system truncated at depth `cutoff` realizes the second negative case:
all base Euler rules remain valid below the cutoff, but no global completion
exists.
-/
theorem finiteDepthImpostor_profile
    (X : EulerPatchSystem)
    (cutoff : ℕ)
    (hlegal :
      ∀ depth : ℕ, depth ≤ cutoff →
        ∃ p : X.Patch depth, X.Legal p) :
    (∀ depth : ℕ, depth ≤ cutoff →
      ∃ p : (X.truncateAt cutoff).Patch depth,
        (X.truncateAt cutoff).Legal p) ∧
      ¬ Nonempty (X.truncateAt cutoff).Branch := by
  constructor
  · intro depth hdepth
    obtain ⟨p, hp⟩ := hlegal depth hdepth
    exact X.truncateAt_legal_below cutoff depth hdepth p hp
  · exact X.truncateAt_no_branch cutoff

/-- Every Einstein carrier supplies a positive normal-form witness for itself. -/
def EinsteinCarrier.selfNormalForm
    (carrier : EinsteinCarrier) :
    EinsteinNormalForm carrier.system where
  carrier := carrier
  localEquiv := EulerPatchEquiv.refl carrier.system

end EEPRH
