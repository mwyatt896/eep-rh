import EEPRH.AnalyticEEP.NativeEulerCAPPositiveCrossRoleTensorExecution

/-!
# Audit: positive cross-role tensor execution
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPPositiveCrossRoleTensorExecutionAudit

open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPPositiveCrossRoleTensorExecution

example
    (multiplier : ℝ)
    (prime archimedean pole : AtomicHatParentHilbert) :
    scaledGradedOccurrenceTransport multiplier
        (positiveCrossRoleTensorFold prime archimedean pole) =
      nativeTensorFoldOccurrenceState
        (scaledAtomicOccurrenceTransport multiplier prime)
        (scaledAtomicOccurrenceTransport multiplier archimedean)
        (scaledAtomicOccurrenceTransport multiplier pole) :=
  positiveCrossRoleTensorFold_scaled_commutes
    multiplier prime archimedean pole

example
    {cutoff : ℕ} {point : SpectralPoint}
    {state : PositiveCrossRoleCollarParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    PositiveCrossRoleTensorFiniteGreen cutoff point state ↔
      point.1 = (1 / 2 : ℝ) :=
  positiveCrossRoleTensorFiniteGreen_iff_centered_of_boundary_zero
    hstate hzero

#print axioms positiveCrossRoleTensorFold_scaled_commutes
#print axioms positiveCrossRoleTensorFiniteGreen_iff_fluxMatch
#print axioms positiveCrossRoleTensorFiniteGreen_iff_centered_of_boundary_zero

end NativeEulerCAPPositiveCrossRoleTensorExecutionAudit
end AnalyticEEP
end HatHull
end EEPRH
