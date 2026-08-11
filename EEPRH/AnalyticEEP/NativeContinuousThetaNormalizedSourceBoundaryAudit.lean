import EEPRH.AnalyticEEP.NativeContinuousThetaNormalizedSourceRelation
import EEPRH.AnalyticEEP.NativeContinuousThetaVisibility

/-!
# Boundary audit for the normalized continuous-theta source

The normalized coordinate removes the mismatch between the primitive affine
theta equation and the reservoir row.  It does **not** make the affine source
disappear.  This file records the exact remaining boundary calculation.

At the central logarithmic scale the geometric connection vanishes, so the
normalized source is the unit source.  If that source is erased before the
Green pairing is formed, the reservoir defect contains the cross-flux

`I * (leftSource * right + left * rightSource)`.

Equality of the lower and upper source traces (the seam supplied by a Xi
zero) does not by itself force this cross-flux to vanish: the identical trace
`(1,1)` is a concrete counterexample.  Consequently a valid global relation
must either retain a genuine source companion in the positive state or
derive an additional oriented cancellation law.  Merely reclassifying the
distributed source as an endpoint port is not a Green identity.

No zero-location premise, admission law, critical-line statement, or RH
premise is used below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaNormalizedSourceBoundaryAudit

open NativeContinuousThetaNormalizedSourceRelation
open NativeContinuousThetaSourceExtendedGreenAudit
open NativeContinuousThetaVisibility

noncomputable section

/-- Cross-flux left after the affine source has been removed from the
positive reservoir state.  The left variables follow the conjugated-jet
convention used throughout the finite Green audits. -/
def normalizedSourceCrossFlux
    (left leftSource right rightSource : ℂ) : ℂ :=
  Complex.I * (leftSource * right + left * rightSource)

/-- The source-erased reservoir Green defect is the ordinary first-order
boundary derivative minus the normalized source cross-flux. -/
theorem erasedSourceReservoirGreenDefectJet_eq_boundary_sub_crossFlux
    (left leftFirst leftSource right rightFirst rightSource : ℂ) :
    erasedSourceReservoirGreenDefectJet
        left leftFirst leftSource right rightFirst rightSource =
      firstOrderBoundaryDerivativeJet
          left leftFirst right rightFirst -
        normalizedSourceCrossFlux left leftSource right rightSource := by
  rw [erasedSourceReservoirGreenDefectJet_eq]
  rfl

/-- The normalized source is the unit source at the central scale.  This is
an intrinsic consequence of evenness of the centered theta kernel, not a
spectral or zero-location hypothesis. -/
theorem normalizedThetaSource_zero (alpha : ℂ) :
    normalizedThetaSource alpha 0 = 1 := by
  simp [normalizedThetaSource,
    deriv_centeredThetaKernelComplex_zero]

/-- The same central unit-source statement holds for the upper completion. -/
theorem normalizedThetaUpperSource_zero (alpha : ℂ) :
    normalizedThetaUpperSource alpha 0 = 1 := by
  simp [normalizedThetaUpperSource,
    deriv_centeredThetaKernelComplex_zero]

/-- Identity-seam closure of two source traces does not imply disappearance
of the distributed source cross-flux. -/
theorem identity_seam_does_not_cancel_source_crossFlux :
    ∃ lower upper : ℂ × ℂ,
      upper = lower ∧
        normalizedSourceCrossFlux
          lower.1 lower.2 upper.1 upper.2 ≠ 0 := by
  refine ⟨(1, 1), (1, 1), rfl, ?_⟩
  norm_num [normalizedSourceCrossFlux]

/-- More explicitly, the identical unit coordinate/unit source trace is
closed by the identity seam but fails the source-erased pure-boundary Green
law. -/
theorem identical_unit_trace_fails_source_erased_pureBoundary :
    erasedSourceReservoirGreenDefectJet 1 0 1 1 0 1 ≠
      firstOrderBoundaryDerivativeJet 1 0 1 0 := by
  rw [erasedSourceReservoirGreenDefectJet_eq_boundary_sub_crossFlux]
  norm_num [normalizedSourceCrossFlux,
    firstOrderBoundaryDerivativeJet]

/-- Retaining the adjoint source row cancels the same cross-flux exactly.
This is the finite algebraic reason the source cannot simply be forgotten. -/
theorem retained_source_row_repairs_unit_trace :
    erasedSourceReservoirGreenDefectJet 1 0 1 1 0 1 +
        retainedSourceGreenDefectJet 1 0 1 1 0 1 =
      firstOrderBoundaryDerivativeJet 1 0 1 0 +
        firstOrderBoundaryDerivativeJet 1 0 1 0 := by
  exact retainedReservoirSourceGreenDefect_eq_boundaries
    1 0 1 0 1 0 1 0

/-- The canonical normalized source is therefore genuinely present at the
central scale on both sides of a closed Xi seam.  Xi closure identifies the
two copies; it does not turn either copy into zero. -/
theorem centeredXi_closes_but_does_not_erase_normalized_source
    (alpha : ℂ) (hzero :
      NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    normalizedThetaUpperBoundaryTrace alpha 0 =
        normalizedThetaLowerBoundaryTrace alpha 0 ∧
      (normalizedThetaLowerBoundaryTrace alpha 0).2 = 1 ∧
      (normalizedThetaUpperBoundaryTrace alpha 0).2 = 1 := by
  refine ⟨normalizedThetaBoundaryTrace_eq_of_centeredXi
      alpha 0 hzero, ?_, ?_⟩
  · exact normalizedThetaSource_zero alpha
  · exact normalizedThetaUpperSource_zero alpha

end

end NativeContinuousThetaNormalizedSourceBoundaryAudit
end AnalyticEEP
end HatHull
end EEPRH
