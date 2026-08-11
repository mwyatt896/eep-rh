import EEPRH.AnalyticEEP.NativeEulerCAPArithmeticScaleFluxMatchExecution

/-!
# Audit: arithmetic--scale flux-match execution
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPArithmeticScaleFluxMatchExecutionAudit

open NativeCriticalStripDependency
open NativeEulerCAPArithmeticScaleFluxMatchExecution
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeSpectralEulerHalfPlane

example
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ CommonEventFiniteGreen cutoff point state :=
  not_commonEventFiniteGreen_of_boundary_zero_of_strictUpperHalf
    hstate hzero hpoint

example
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hgreen : CommonEventFiniteGreen cutoff point state) :
    point.1 ≤ (1 / 2 : ℝ) :=
  upperHalf_of_commonEventFiniteGreen_of_boundary_zero
    hstate hzero hgreen

#print axioms commonArithmeticScaleEventCurrent_boundary
#print axioms commonArithmeticScaleEventMemory_telescope
#print axioms not_commonEventFiniteGreen_of_boundary_zero_of_strictUpperHalf
#print axioms upperHalf_of_commonEventFiniteGreen_of_boundary_zero

end NativeEulerCAPArithmeticScaleFluxMatchExecutionAudit
end AnalyticEEP
end HatHull
end EEPRH
