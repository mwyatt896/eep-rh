import EEPRH.AnalyticEEP.NativeHatCAPEndpointCohomologyObservabilityBoundary
import EEPRH.AnalyticEEP.NativeDirectedEulerCAPCells

/-!
# Execution of the proposed primitive endpoint-sector repair

The endpoint-observability plan proposes reducing the six-port defect carrier
to a five-dimensional sector by deriving one nonzero linear conservation row
from the authenticated primitive Hat/CAP rules.

This file executes the first finite gate.  The existing tile-first CAP layer
has five arithmetic roles and two reciprocal root channels per role.  The
already-proved constructor `arbitraryFiveCellCurrent` realizes *every* choice
of those ten native phase root coordinates as a coherent completed CAP current.

We embed the six endpoint-defect coordinates into six of those ten root
coordinates and decode them back.  The maps are complex-linear and their
composite is the identity.  Consequently every six-port vector occurs inside
a primitive-legal coherent current.  Any linear conservation row which is
claimed to vanish for all currents admitted by the present primitive rules
must therefore be the zero row.

This does not rule out a smaller sector for the *canonical Euler formula*.
It proves that such a restriction cannot follow from present geometric
closedness and occurrence refinement alone.  It must use an additional
arithmetic-specific cross-role law, authenticated independently of a Xi zero
or centeredness.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatCAPCanonicalEndpointSectorExecution

open NativeDirectedEulerCAPCells
open NativeEulerCAPFiniteColligation
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeHatCAPEndpointCohomologyObservabilityBoundary
open NativeHatCAPFullVectorDefectDecayBoundary
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Six endpoint coordinates inside the primitive root carrier -/

/-- The ten freely selectable reciprocal root coordinates of the current
tile-first five-role CAP carrier. -/
abbrev PrimitiveEulerRootSource :=
  EulerCAPCellKind → Fin 2 → PhaseScalar

/-- Native phase version of the six endpoint channels.  The primitive CAP
current is defined over this phase ring, so this is the correct carrier for
the incidence-freedom theorem. -/
abbrev NativeSixPortDefect :=
  HatCAPDefectPort → PhaseScalar

/-- Embed the six endpoint ports into the first three arithmetic roles, two
reciprocal channels per role.  The remaining four root coordinates are zero.
This fixed coordinate placement is only an independence audit; it does not
claim that these six slots are the final canonical Euler readout. -/
def sixPortRootSource
    (defect : NativeSixPortDefect) : PrimitiveEulerRootSource :=
  fun kind channel =>
    if kind = primeCell then
      if channel = 0 then defect .parent else defect .gamma
    else if kind = archimedeanCell then
      if channel = 0 then defect .coarse else defect .detail
    else if kind = poleCell then
      if channel = 0 then defect .ordering else defect .boundary
    else 0

/-- Read the same six primitive root coordinates back into the endpoint
carrier. -/
def rootSourceSixPort
    (source : PrimitiveEulerRootSource) : NativeSixPortDefect :=
  fun role =>
    match role with
    | .parent => source primeCell 0
    | .gamma => source primeCell 1
    | .coarse => source archimedeanCell 0
    | .detail => source archimedeanCell 1
    | .ordering => source poleCell 0
    | .boundary => source poleCell 1

/-- The six-port embedding is complex-linear. -/
def sixPortRootSourceLinear :
    NativeSixPortDefect →ₗ[PhaseScalar] PrimitiveEulerRootSource where
  toFun := sixPortRootSource
  map_add' left right := by
    funext kind channel
    fin_cases kind <;> fin_cases channel <;>
      simp [sixPortRootSource, primeCell, archimedeanCell, poleCell]
  map_smul' scalar defect := by
    funext kind channel
    fin_cases kind <;> fin_cases channel <;>
      simp [sixPortRootSource, primeCell, archimedeanCell, poleCell]

/-- The six-coordinate root readout is complex-linear. -/
def rootSourceSixPortLinear :
    PrimitiveEulerRootSource →ₗ[PhaseScalar] NativeSixPortDefect where
  toFun := rootSourceSixPort
  map_add' left right := by
    ext role
    cases role <;>
      simp [rootSourceSixPort]
  map_smul' scalar source := by
    ext role
    cases role <;>
      simp [rootSourceSixPort]

/-- Decoding after embedding recovers every six-port defect exactly. -/
@[simp]
theorem rootSourceSixPort_sixPortRootSource
    (defect : NativeSixPortDefect) :
    rootSourceSixPort (sixPortRootSource defect) = defect := by
  ext role
  cases role <;>
    simp [rootSourceSixPort, sixPortRootSource,
      primeCell, archimedeanCell, poleCell]

/-- Linear-map form of the same left-inverse identity. -/
theorem rootSourceSixPortLinear_comp_sixPortRootSourceLinear :
    rootSourceSixPortLinear.comp sixPortRootSourceLinear =
      LinearMap.id := by
  apply LinearMap.ext
  intro defect
  exact rootSourceSixPort_sixPortRootSource defect

/-- In particular the six-port embedding is injective. -/
theorem sixPortRootSource_injective :
    Function.Injective sixPortRootSource := by
  intro left right heq
  apply_fun rootSourceSixPort at heq
  simpa using heq

/-! ## Every embedded six-port vector has a primitive-legal CAP current -/

/-- Completed primitive CAP current carrying one chosen six-port vector in
its root coordinates. -/
def primitiveLegalCurrentOfSixPort
    (defect : NativeSixPortDefect) :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  arbitraryFiveCellCurrent (sixPortRootSource defect)

/-- The root decoder recovers all six embedded endpoint coordinates. -/
theorem primitiveLegalCurrentOfSixPort_root
    (defect : NativeSixPortDefect) :
    rootSourceSixPort
        (fun kind channel =>
          closedCAPCoordinatesToReciprocal
            (((primitiveLegalCurrentOfSixPort defect).coordinateLayer 0)
              |>.coordinate kind) channel) =
      defect := by
  rw [show (fun kind channel =>
      closedCAPCoordinatesToReciprocal
        (((primitiveLegalCurrentOfSixPort defect).coordinateLayer 0)
          |>.coordinate kind) channel) = sixPortRootSource defect by
    funext kind channel
    exact congrFun
      (arbitraryFiveCellCurrent_root_decode
        (sixPortRootSource defect) kind) channel]
  exact rootSourceSixPort_sixPortRootSource defect

/-- The same current satisfies the authenticated occurrence refinement law
in every arithmetic role. -/
theorem primitiveLegalCurrentOfSixPort_occurrence_coherent
    (defect : NativeSixPortDefect)
    (kind : EulerCAPCellKind) :
    coarsenOccurrencePorts
        (orientedOccurrenceLift
          ((arbitraryFiveCellSeed (sixPortRootSource defect)).toLayer.cell
            kind)) =
      (refineEulerCAPLayer
        (arbitraryFiveCellSeed (sixPortRootSource defect)).toLayer).cell
          kind := by
  exact arbitraryFiveCellCurrent_occurrence_coherent
    (sixPortRootSource defect) kind

/-! ## No nonzero primitive whole-carrier balance -/

/-- Any linear balance that vanishes on the six-port readout of every
primitive-legal root source is the zero balance. -/
theorem universalPrimitiveSixPortBalance_eq_zero
    (balance : NativeSixPortDefect →ₗ[PhaseScalar] PhaseScalar)
    (hbalance : ∀ source : PrimitiveEulerRootSource,
      balance (rootSourceSixPort source) = 0) :
    balance = 0 := by
  apply LinearMap.ext
  intro defect
  have h := hbalance (sixPortRootSource defect)
  simpa using h

/-- Contrapositive form: every nonzero proposed conservation row is violated
by some source which the present primitive CAP rules realize coherently. -/
theorem exists_primitiveLegal_violation_of_balance_ne_zero
    (balance : NativeSixPortDefect →ₗ[PhaseScalar] PhaseScalar)
    (hbalance : balance ≠ 0) :
    ∃ defect : NativeSixPortDefect,
      balance defect ≠ 0 ∧
        (∀ kind : EulerCAPCellKind,
          coarsenOccurrencePorts
              (orientedOccurrenceLift
                ((arbitraryFiveCellSeed (sixPortRootSource defect)).toLayer.cell
                  kind)) =
            (refineEulerCAPLayer
              (arbitraryFiveCellSeed (sixPortRootSource defect)).toLayer).cell
                kind) := by
  have hexists : ∃ defect : NativeSixPortDefect,
      balance defect ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hbalance
    apply LinearMap.ext
    intro defect
    simpa using hnone defect
  rcases hexists with ⟨defect, hdefect⟩
  exact ⟨defect, hdefect,
    primitiveLegalCurrentOfSixPort_occurrence_coherent defect⟩

/-- Exact result of the approved first gate: the current primitive incidence
rules cannot furnish the desired nonzero whole-carrier conservation row. -/
theorem primitiveEndpointSectorRepair_boundary :
    ¬ ∃ balance : NativeSixPortDefect →ₗ[PhaseScalar] PhaseScalar,
      balance ≠ 0 ∧
        ∀ source : PrimitiveEulerRootSource,
          balance (rootSourceSixPort source) = 0 := by
  rintro ⟨balance, hnonzero, hvanishes⟩
  exact hnonzero
    (universalPrimitiveSixPortBalance_eq_zero balance hvanishes)

end

end NativeHatCAPCanonicalEndpointSectorExecution
end AnalyticEEP
end HatHull
end EEPRH
