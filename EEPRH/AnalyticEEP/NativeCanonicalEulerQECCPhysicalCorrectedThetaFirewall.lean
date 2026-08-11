import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion
import EEPRH.AnalyticEEP.NativeCanonicalEulerColouredGreenSelectionBoundary

/-!
# Logical firewall for the corrected physical theta route

This file fixes the exact remaining theorem contract after the physical
QECC seam, normalized tile carrier, finite hierarchy Green--Stokes law,
corrected theta router, and bilateral completion square have all been
constructed.

The missing statement is universal theta-source Dirichlet-to-Neumann
dominance at native Xi zeros.  The theorems below prove that this statement
is equivalent to the already isolated nonnegative corrected coloured-Green
boundary, and therefore equivalent to the native critical-line law.  The
equivalence is a firewall: the remaining statement may not be inserted as a
carrier field, renamed as tail closure, or inferred from ordinary incidence
alone.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalCorrectedThetaFirewall

open NativeCanonicalEulerColouredGreenSelectionBoundary
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeRiemannReduction

noncomputable section

/-- Exact universal source-dominance statement still required by the
corrected physical route. -/
def EveryNativeXiZeroHasPhysicalThetaSourceDominance : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      HasPhysicalThetaSourceDominance (canonicalCarrier sigma tau)

/-- Source dominance at every native Xi zero is exactly the previously
isolated corrected coloured-Green sign statement. -/
theorem everyPhysicalThetaSourceDominance_iff_everyCorrectedGreenNonnegative :
    EveryNativeXiZeroHasPhysicalThetaSourceDominance ↔
      EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen := by
  constructor
  · intro hdominance sigma tau hzero
    have hnonnegative :
        0 ≤ correctedBoundaryScaleFluxMismatch
          (canonicalCarrier sigma tau) :=
      (hasPhysicalThetaSourceDominance_iff_correctedMismatch_nonnegative
        (canonicalCarrier sigma tau)).mp
        (hdominance sigma tau hzero)
    rwa [correctedCarrier_colouredGreenBoundary_eq_mismatch]
  · intro hgreen sigma tau hzero
    apply
      (hasPhysicalThetaSourceDominance_iff_correctedMismatch_nonnegative
        (canonicalCarrier sigma tau)).mpr
    rw [← correctedCarrier_colouredGreenBoundary_eq_mismatch]
    exact hgreen sigma tau hzero

/-- Exact strength classification of the remaining corrected physical
Dirichlet-to-Neumann theorem. -/
theorem everyPhysicalThetaSourceDominance_iff_nativeXiCriticalLineLaw :
    EveryNativeXiZeroHasPhysicalThetaSourceDominance ↔
      NativeXiCriticalLineLaw := by
  rw [everyPhysicalThetaSourceDominance_iff_everyCorrectedGreenNonnegative,
    everyZero_colouredGreen_nonnegative_iff_nativeXiCriticalLineLaw]

/-- Conditional terminal theorem with the one remaining premise exposed in
its exact corrected-carrier form. -/
theorem riemannHypothesis_of_everyPhysicalThetaSourceDominance
    (hdominance : EveryNativeXiZeroHasPhysicalThetaSourceDominance) :
    RiemannHypothesis :=
  riemannHypothesis_of_everyZero_colouredGreen_nonnegative
    ((everyPhysicalThetaSourceDominance_iff_everyCorrectedGreenNonnegative).mp
      hdominance)

end

end NativeCanonicalEulerQECCPhysicalCorrectedThetaFirewall
end AnalyticEEP
end HatHull
end EEPRH
