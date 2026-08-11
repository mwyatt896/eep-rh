import EEPRH.AnalyticEEP.NativeEulerCAPGradedGreenColligation
import EEPRH.AnalyticEEP.NativeEulerCAPCenteredScaleDifferential
import EEPRH.AnalyticEEP.NativeJointArithmeticHatConnection

/-!
# Execution: positive cross-role tensor incidence

The proposed positive tensor Fold carrier is already the graded Hat scale
connection.  This file records that reuse explicitly and executes the
decisive finite Green gate.

The tensor carrier and both Fold/refinement squares are unconditional.  The
signed one-cell Green identity is also unconditional.  What is not supplied
by the tensor carrier is equality of its scale-facing Green flux with the
independently constructed arithmetic Euler source flux.  At a nonzero closed
Euler boundary, that positive cross-role factorization is equivalent to the
centered spectral equation.

Thus the tensor construction completes the positive cross-role *carrier*,
but it does not independently prove the arithmetic flux match.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPPositiveCrossRoleTensorExecution

open scoped RealInnerProductSpace TensorProduct
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPGradedGreenColligation
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPSourceFacingColligation
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Reuse of the already-constructed tensor Fold carrier -/

/-- The proposed positive collar event carrier is the existing degree-two
authenticated Hat tensor carrier. -/
abbrev PositiveCrossRoleCollarParentHilbert :=
  DegreeTwoHatParentHilbert

/-- The proposed positive boundary event carrier is the existing
degree-three authenticated Hat tensor carrier. -/
abbrev PositiveCrossRoleBoundaryParentHilbert :=
  DegreeThreeHatParentHilbert

/-- The proposed complete five-role tensor state is the existing graded
Euler--CAP parent state. -/
abbrev PositiveCrossRoleTensorParentState :=
  GradedEulerCAPParentState

/-- The tensor Fold synthesis proposed in the proof plan is exactly the
existing native tensor Fold synthesis. -/
def positiveCrossRoleTensorFold
    (prime archimedean pole : AtomicHatParentHilbert) :
    PositiveCrossRoleTensorParentState :=
  nativeTensorFoldParentState prime archimedean pole

/-- The parameter-weighted tensor Fold commutes with authenticated
occurrence refinement for every real multiplier.  No zero or spectral
inequality is used. -/
theorem positiveCrossRoleTensorFold_scaled_commutes
    (multiplier : ℝ)
    (prime archimedean pole : AtomicHatParentHilbert) :
    scaledGradedOccurrenceTransport multiplier
        (positiveCrossRoleTensorFold prime archimedean pole) =
      nativeTensorFoldOccurrenceState
        (scaledAtomicOccurrenceTransport multiplier prime)
        (scaledAtomicOccurrenceTransport multiplier archimedean)
        (scaledAtomicOccurrenceTransport multiplier pole) := by
  exact scaledGradedOccurrenceTransport_nativeTensorFold
    multiplier prime archimedean pole

/-! ## The finite positive cross-role Green gate -/

/-- The intended finite positive cross-role arithmetic factorization.  Its
scale-facing terms come from the tensor Fold carrier, while its exterior
source flux is independently constructed from the Euler Fold tangent. -/
def PositiveCrossRoleTensorFiniteGreen
    (cutoff : ℕ) (point : SpectralPoint)
    (state : PositiveCrossRoleCollarParentHilbert) : Prop :=
  ‖state‖ ^ 2 -
      ‖gradedGreenVisible (hierarchyMultiplier point) state‖ ^ 2 =
    ‖gradedGreenDetail (hierarchyMultiplier point) state‖ ^ 2 +
      signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- The proposed positive factorization is exactly equality of the already
constructed scale-facing and arithmetic-facing Green fluxes.  This theorem
contains no zero or centeredness premise. -/
theorem positiveCrossRoleTensorFiniteGreen_iff_fluxMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : PositiveCrossRoleCollarParentHilbert) :
    PositiveCrossRoleTensorFiniteGreen cutoff point state ↔
      GradedArithmeticCAPFluxMatch cutoff point state := by
  have hcell := gradedGreen_oneCellIdentity
    (hierarchyMultiplier point) state
  unfold PositiveCrossRoleTensorFiniteGreen
    GradedArithmeticCAPFluxMatch
  constructor <;> intro h
  · linarith
  · linarith

/-- Decisive finite acceptance boundary: at a nonzero closed Euler port, the
intended positive tensor factorization is equivalent to the center-line
equation.  Hence it is not independently supplied by tensor functoriality or
occurrence positivity. -/
theorem positiveCrossRoleTensorFiniteGreen_iff_centered_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    {state : PositiveCrossRoleCollarParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    PositiveCrossRoleTensorFiniteGreen cutoff point state ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [positiveCrossRoleTensorFiniteGreen_iff_fluxMatch]
  exact gradedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
    hstate hzero

/-- A hypothetical strict-right closed nonzero mode cannot satisfy the
positive tensor factorization.  This is an exact symbolic obstruction, not a
numerical test. -/
theorem not_positiveCrossRoleTensorFiniteGreen_of_strictRight
    {cutoff : ℕ} {point : SpectralPoint}
    {state : PositiveCrossRoleCollarParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ PositiveCrossRoleTensorFiniteGreen cutoff point state := by
  intro hgreen
  have hcenter : point.1 = (1 / 2 : ℝ) :=
    (positiveCrossRoleTensorFiniteGreen_iff_centered_of_boundary_zero
      hstate hzero).mp hgreen
  linarith

/-- Bundled execution result: the tensor Fold square is complete, while the
positive arithmetic Green factorization remains exactly the centered-line
gate at a nonzero closed state. -/
theorem positiveCrossRoleTensorExecution_boundary
    {cutoff : ℕ} {point : SpectralPoint}
    {state : PositiveCrossRoleCollarParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    (PositiveCrossRoleTensorFiniteGreen cutoff point state ↔
      point.1 = (1 / 2 : ℝ)) :=
  positiveCrossRoleTensorFiniteGreen_iff_centered_of_boundary_zero
    hstate hzero

end

end NativeEulerCAPPositiveCrossRoleTensorExecution
end AnalyticEEP
end HatHull
end EEPRH
