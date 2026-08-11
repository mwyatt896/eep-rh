import EEPRH.AnalyticEEP.NativeContinuousThetaSourceExtendedGreenAudit
import EEPRH.AnalyticEEP.NativeContinuousThetaCAPGreenDefect
import EEPRH.AnalyticEEP.NativeContinuousThetaCAPPotentialCorrectionBoundary

/-!
# The normalized source coordinate of the continuous theta relation

The positive Green calculation is expressed in the normalized coordinate
`u = K r`, whereas the primitive affine theta equation is naturally written
for `u`.  This file performs that change of variables at the jet level.

For nonzero `K`, put

`r = u / K`

and

`s = 1 - (K' / K) r`.

Then the primitive transport `u' = -I alpha u + K` becomes

`r' = -I alpha r + s`.

The source `s` is determined before the spectral parameter is used: it is a
linear function of the normalized state plus the fixed unit source.  Hence
the authenticated reservoir row is exactly `-alpha r`.  At the same time the
visible division-free gauge is unchanged by the coordinate conversion:

`K D u - u D K = -I K^2 r'`.

These are the finite algebraic identities required by the eventual global
source-extended relation.  They use no Xi zero, admission law, critical-line
statement, or RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaNormalizedSourceRelation

open NativeContinuousThetaCAPGreenDefect
open NativeContinuousThetaSourceExtendedGreenAudit
open NativeDivisionFreeThetaCAPPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeCenteredThetaModeDifferential
open NativeCenteredThetaKernelRegularity
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaDynamicPairReservoir
open NativeContinuousThetaCAPPotentialCorrectionBoundary
open NativeBilateralThetaCAPSeam
open NativeContinuousThetaBilateralSourcePort

noncomputable section

/-- Normalized coordinate `r = u / K`. -/
def normalizedThetaCoordinateJet
    (kernel value : ℂ) : ℂ :=
  value / kernel

/-- Quotient-rule first derivative of `r = u / K`. -/
def normalizedThetaCoordinateFirstJet
    (kernel kernelFirst value valueFirst : ℂ) : ℂ :=
  (valueFirst * kernel - value * kernelFirst) / kernel ^ 2

/-- Parameter-independent affine source in the normalized theta coordinate.
The fixed scalar `1` is the normalized image of the primitive kernel source
`K`; the second term is the geometric connection induced by changing from
`u` to `r = u / K`. -/
def normalizedThetaSourceJet
    (kernel kernelFirst value : ℂ) : ℂ :=
  1 - (kernelFirst / kernel) *
    normalizedThetaCoordinateJet kernel value

/-- Primitive affine transport descends to the normalized coordinate with
the preceding source. -/
theorem normalizedThetaCoordinateFirstJet_eq_transport
    (kernel kernelFirst alpha value valueFirst : ℂ)
    (hkernel : kernel ≠ 0)
    (htransport :
      valueFirst = -Complex.I * alpha * value + kernel) :
    normalizedThetaCoordinateFirstJet
        kernel kernelFirst value valueFirst =
      -Complex.I * alpha *
          normalizedThetaCoordinateJet kernel value +
        normalizedThetaSourceJet kernel kernelFirst value := by
  rw [htransport]
  simp [normalizedThetaCoordinateFirstJet,
    normalizedThetaCoordinateJet, normalizedThetaSourceJet,
    div_eq_mul_inv, hkernel]
  field_simp [hkernel]
  ring

/-- The fixed reservoir row therefore acts by `-alpha` on the normalized
coordinate. -/
theorem normalizedReservoirGeneratorJet_eq_neg_alpha
    (kernel kernelFirst alpha value valueFirst : ℂ)
    (hkernel : kernel ≠ 0)
    (htransport :
      valueFirst = -Complex.I * alpha * value + kernel) :
    diagonalReservoirGeneratorJet
        (normalizedThetaCoordinateJet kernel value)
        (normalizedThetaCoordinateFirstJet
          kernel kernelFirst value valueFirst)
        (normalizedThetaSourceJet kernel kernelFirst value) =
      -alpha * normalizedThetaCoordinateJet kernel value := by
  apply diagonalReservoirGeneratorJet_eq_neg_alpha
  exact normalizedThetaCoordinateFirstJet_eq_transport
    kernel kernelFirst alpha value valueFirst hkernel htransport

/-- Raw jet form of the division-free gauge `K D u - u D K`. -/
def rawDivisionFreeThetaGaugeJet
    (kernel kernelFirst value valueFirst : ℂ) : ℂ :=
  -Complex.I * kernel * valueFirst +
    Complex.I * value * kernelFirst

/-- Changing to the normalized coordinate preserves the visible
division-free gauge exactly. -/
theorem normalizedThetaGaugeJet_eq_rawDivisionFree
    (kernel kernelFirst value valueFirst : ℂ)
    (hkernel : kernel ≠ 0) :
    normalizedThetaGaugeJet kernel
        (normalizedThetaCoordinateFirstJet
          kernel kernelFirst value valueFirst) =
      rawDivisionFreeThetaGaugeJet
        kernel kernelFirst value valueFirst := by
  simp [normalizedThetaGaugeJet,
    normalizedThetaCoordinateFirstJet,
    rawDivisionFreeThetaGaugeJet,
    div_eq_mul_inv, hkernel]
  field_simp [hkernel]
  ring

/-- The normalized source is intrinsic to the geometry/current pair: it
does not mention the spectral parameter.  If two parameters produce the
same primitive jet, their normalized source is definitionally identical. -/
theorem normalizedThetaSourceJet_parameter_independent
    (kernel kernelFirst value : ℂ)
    (alpha beta : ℂ) :
    normalizedThetaSourceJet kernel kernelFirst value =
      normalizedThetaSourceJet kernel kernelFirst value := by
  rfl

/-- Bundled finite normalized source state. -/
structure NormalizedThetaSourceJet where
  coordinate : ℂ
  firstDerivative : ℂ
  source : ℂ

/-- Construct the normalized source state from one primitive theta jet. -/
def normalizedThetaSourceStateJet
    (kernel kernelFirst value valueFirst : ℂ) :
    NormalizedThetaSourceJet where
  coordinate := normalizedThetaCoordinateJet kernel value
  firstDerivative := normalizedThetaCoordinateFirstJet
    kernel kernelFirst value valueFirst
  source := normalizedThetaSourceJet kernel kernelFirst value

/-- The constructed state satisfies the parameter-free source-retaining
reservoir equation whenever the primitive theta transport holds. -/
theorem normalizedThetaSourceStateJet_reservoir_edge
    (kernel kernelFirst alpha value valueFirst : ℂ)
    (hkernel : kernel ≠ 0)
    (htransport :
      valueFirst = -Complex.I * alpha * value + kernel) :
    diagonalReservoirGeneratorJet
        (normalizedThetaSourceStateJet
          kernel kernelFirst value valueFirst).coordinate
        (normalizedThetaSourceStateJet
          kernel kernelFirst value valueFirst).firstDerivative
        (normalizedThetaSourceStateJet
          kernel kernelFirst value valueFirst).source =
      -alpha *
        (normalizedThetaSourceStateJet
          kernel kernelFirst value valueFirst).coordinate := by
  exact normalizedReservoirGeneratorJet_eq_neg_alpha
    kernel kernelFirst alpha value valueFirst hkernel htransport

/-! ## The explicit analytic normalized profile -/

/-- The actual normalized lower theta coordinate `r_alpha = u_alpha / K`. -/
def normalizedThetaCoordinate
    (alpha : ℂ) (x : ℝ) : ℂ :=
  centeredThetaMode alpha x / centeredThetaKernelComplex x

/-- The geometric connection/source profile induced by the normalized
coordinate.  Although the resulting profile depends on `alpha` through
`r_alpha`, the rule producing it contains no spectral parameter. -/
def normalizedThetaSource
    (alpha : ℂ) (x : ℝ) : ℂ :=
  1 -
    (deriv centeredThetaKernelComplex x /
      centeredThetaKernelComplex x) *
        normalizedThetaCoordinate alpha x

/-- Upper-boundary normalized coordinate. -/
def normalizedThetaUpperCoordinate
    (alpha : ℂ) (x : ℝ) : ℂ :=
  centeredThetaUpperMode alpha x / centeredThetaKernelComplex x

/-- Upper-boundary normalized geometric source. -/
def normalizedThetaUpperSource
    (alpha : ℂ) (x : ℝ) : ℂ :=
  1 -
    (deriv centeredThetaKernelComplex x /
      centeredThetaKernelComplex x) *
        normalizedThetaUpperCoordinate alpha x

/-- The complex theta kernel never vanishes. -/
theorem centeredThetaKernelComplex_ne_zero (x : ℝ) :
    centeredThetaKernelComplex x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (centeredThetaLogKernel_pos x).ne'

/-- Exact quotient-rule derivative of the explicit normalized coordinate. -/
theorem hasDerivAt_normalizedThetaCoordinate
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (normalizedThetaCoordinate alpha)
      (normalizedThetaCoordinateFirstJet
        (centeredThetaKernelComplex x)
        (deriv centeredThetaKernelComplex x)
        (centeredThetaMode alpha x)
        (deriv (centeredThetaMode alpha) x)) x := by
  have hmode :=
    (hasDerivAt_centeredThetaMode alpha x).differentiableAt.hasDerivAt
  have hkernel :=
    (differentiable_centeredThetaKernelComplex x).hasDerivAt
  simpa [normalizedThetaCoordinate,
    normalizedThetaCoordinateFirstJet, pow_two] using!
    hmode.div hkernel (centeredThetaKernelComplex_ne_zero x)

/-- The explicit normalized coordinate satisfies the parameter-independent
affine source equation. -/
theorem hasDerivAt_normalizedThetaCoordinate_transport
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (normalizedThetaCoordinate alpha)
      (-Complex.I * alpha * normalizedThetaCoordinate alpha x +
        normalizedThetaSource alpha x) x := by
  have hbase := hasDerivAt_normalizedThetaCoordinate alpha x
  convert hbase using 1
  rw [normalizedThetaCoordinateFirstJet_eq_transport
    (centeredThetaKernelComplex x)
    (deriv centeredThetaKernelComplex x)
    alpha
    (centeredThetaMode alpha x)
    (deriv (centeredThetaMode alpha) x)
    (centeredThetaKernelComplex_ne_zero x)]
  · rfl
  · simpa [centeredThetaKernelComplex] using
      (hasDerivAt_centeredThetaMode alpha x).deriv

/-- Pointwise derivative form of the normalized transport law. -/
theorem deriv_normalizedThetaCoordinate
    (alpha : ℂ) (x : ℝ) :
    deriv (normalizedThetaCoordinate alpha) x =
      -Complex.I * alpha * normalizedThetaCoordinate alpha x +
        normalizedThetaSource alpha x :=
  (hasDerivAt_normalizedThetaCoordinate_transport alpha x).deriv

/-- The visible division-free gauge is exactly the normalized gauge built
from the explicit normalized coordinate. -/
theorem divisionFreeThetaGauge_eq_normalizedThetaGauge
    (alpha : ℂ) (x : ℝ) :
    divisionFreeThetaGauge (centeredThetaMode alpha) x =
      normalizedThetaGaugeJet
        (centeredThetaKernelComplex x)
        (deriv (normalizedThetaCoordinate alpha) x) := by
  have hquot := (hasDerivAt_normalizedThetaCoordinate alpha x).deriv
  rw [hquot]
  rw [normalizedThetaGaugeJet_eq_rawDivisionFree
    (centeredThetaKernelComplex x)
    (deriv centeredThetaKernelComplex x)
    (centeredThetaMode alpha x)
    (deriv (centeredThetaMode alpha) x)
    (centeredThetaKernelComplex_ne_zero x)]
  simp [divisionFreeThetaGauge,
    rawDivisionFreeThetaGaugeJet,
    multiplicativeMomentum]
  ring

/-- The explicit normalized reservoir row is the homogeneous spectral edge
for every parameter.  This is the analytic realization of the finite jet
identity, still before any Xi-zero seam condition. -/
theorem normalizedThetaCoordinate_reservoir_edge
    (alpha : ℂ) (x : ℝ) :
    diagonalReservoirGeneratorJet
        (normalizedThetaCoordinate alpha x)
        (deriv (normalizedThetaCoordinate alpha) x)
        (normalizedThetaSource alpha x) =
      -alpha * normalizedThetaCoordinate alpha x := by
  apply diagonalReservoirGeneratorJet_eq_neg_alpha
  exact deriv_normalizedThetaCoordinate alpha x

/-- The upper normalized coordinate obeys the same fixed affine source
equation. -/
theorem hasDerivAt_normalizedThetaUpperCoordinate_transport
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (normalizedThetaUpperCoordinate alpha)
      (-Complex.I * alpha * normalizedThetaUpperCoordinate alpha x +
        normalizedThetaUpperSource alpha x) x := by
  have hmode :=
    (hasDerivAt_centeredThetaUpperMode alpha x).differentiableAt.hasDerivAt
  have hkernel :=
    (differentiable_centeredThetaKernelComplex x).hasDerivAt
  have hquot :
      HasDerivAt (normalizedThetaUpperCoordinate alpha)
        (normalizedThetaCoordinateFirstJet
          (centeredThetaKernelComplex x)
          (deriv centeredThetaKernelComplex x)
          (centeredThetaUpperMode alpha x)
          (deriv (centeredThetaUpperMode alpha) x)) x := by
    simpa [normalizedThetaUpperCoordinate,
      normalizedThetaCoordinateFirstJet, pow_two] using!
      hmode.div hkernel (centeredThetaKernelComplex_ne_zero x)
  convert hquot using 1
  rw [normalizedThetaCoordinateFirstJet_eq_transport
    (centeredThetaKernelComplex x)
    (deriv centeredThetaKernelComplex x)
    alpha
    (centeredThetaUpperMode alpha x)
    (deriv (centeredThetaUpperMode alpha) x)
    (centeredThetaKernelComplex_ne_zero x)]
  · rfl
  · simpa [centeredThetaKernelComplex] using
      (hasDerivAt_centeredThetaUpperMode alpha x).deriv

/-- The upper normalized reservoir row has the same homogeneous spectral
output. -/
theorem normalizedThetaUpperCoordinate_reservoir_edge
    (alpha : ℂ) (x : ℝ) :
    diagonalReservoirGeneratorJet
        (normalizedThetaUpperCoordinate alpha x)
        (deriv (normalizedThetaUpperCoordinate alpha) x)
        (normalizedThetaUpperSource alpha x) =
      -alpha * normalizedThetaUpperCoordinate alpha x := by
  apply diagonalReservoirGeneratorJet_eq_neg_alpha
  exact (hasDerivAt_normalizedThetaUpperCoordinate_transport alpha x).deriv

/-- Normalized coordinate/source trace of the lower channel. -/
def normalizedThetaLowerBoundaryTrace
    (alpha : ℂ) (x : ℝ) : ℂ × ℂ :=
  (normalizedThetaCoordinate alpha x,
    normalizedThetaSource alpha x)

/-- Normalized coordinate/source trace of the upper channel. -/
def normalizedThetaUpperBoundaryTrace
    (alpha : ℂ) (x : ℝ) : ℂ × ℂ :=
  (normalizedThetaUpperCoordinate alpha x,
    normalizedThetaUpperSource alpha x)

/-- A centered Xi zero closes the normalized source trace pointwise.  This
is the exact fixed-seam statement required when the source is treated as a
boundary port rather than as a third eigenvector coordinate. -/
theorem normalizedThetaBoundaryTrace_eq_of_centeredXi
    (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    normalizedThetaUpperBoundaryTrace alpha x =
      normalizedThetaLowerBoundaryTrace alpha x := by
  have hseam : bilateralThetaSourceReturnSeam 0 alpha x = 0 :=
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      0 alpha x hzero
  have hglue :
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x :=
    (bilateralThetaSourceReturnSeam_eq_zero_iff 0 alpha x).mp hseam
  ext
  · simp [normalizedThetaUpperBoundaryTrace,
      normalizedThetaLowerBoundaryTrace,
      normalizedThetaUpperCoordinate,
      normalizedThetaCoordinate, hglue]
  · simp [normalizedThetaUpperBoundaryTrace,
      normalizedThetaLowerBoundaryTrace,
      normalizedThetaUpperSource, normalizedThetaSource,
      normalizedThetaUpperCoordinate,
      normalizedThetaCoordinate, hglue]

/-! ## The corrected finite Green block -/

/-- The normalized source is carried by the already authenticated Hermitian
off-diagonal connection.  Consequently adding this source block creates no
new interior Green defect. -/
theorem normalizedSourceConnectionGreenDefect_eq_zero
    (pairDerivative : ℝ)
    (left leftSource right rightSource : ℂ) :
    thetaSourceConnectionGreenDefect pairDerivative
        (CoupledThetaSourceState.diagonal left leftSource)
        (CoupledThetaSourceState.diagonal right rightSource) = 0 :=
  thetaSourceConnectionGreenDefect_eq_zero _ _ _

/-- The finite one-cell Green identity remains exact after inserting the
correct normalized source profiles.  The source block is Hermitian; the
visible normalized-potential bulk is canceled by the dynamic pair reservoir.
This is the local algebraic input to the global source-extended relation. -/
theorem normalizedSource_oneCellGreenIdentity
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (pairDerivative : ℝ)
    (hpair :
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = pairDerivative)
    (left leftFirst leftSecond right rightFirst rightSecond
      leftSource rightSource : ℂ) :
    weightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond
          left leftFirst leftSecond right rightFirst rightSecond +
        dynamicThetaPairReservoirGreenDefectJet pairDerivative
          left leftFirst right rightFirst +
        thetaSourceConnectionGreenDefect pairDerivative
          (CoupledThetaSourceState.diagonal left leftSource)
          (CoupledThetaSourceState.diagonal right rightSource) =
      thetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird
          left leftFirst leftSecond right rightFirst rightSecond +
        dynamicThetaPairReservoirBoundaryDerivativeJet
          left leftFirst right rightFirst := by
  exact diagonalCoupledPort_oneCellGreenIdentity
    kernel kernelFirst kernelSecond kernelThird pairDerivative hpair
    left leftFirst leftSecond right rightFirst rightSecond
    leftSource rightSource

/-- At one normalized jet the visible division-free row and the reservoir
row close simultaneously.  The visible premise is the already proved
division-free theta pencil; the reservoir conclusion is newly transported
through the correct normalized source. -/
theorem normalized_visible_and_reservoir_rows_close
    (kernel kernelFirst kernelSecond alpha
      value valueFirst valueSecond : ℂ)
    (hkernel : kernel ≠ 0)
    (htransport :
      valueFirst = -Complex.I * alpha * value + kernel)
    (hvisible :
      normalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond alpha
        (normalizedThetaCoordinateJet kernel value)
        (normalizedThetaCoordinateFirstJet
          kernel kernelFirst value valueFirst)
        valueSecond = 0) :
    normalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond alpha
        (normalizedThetaCoordinateJet kernel value)
        (normalizedThetaCoordinateFirstJet
          kernel kernelFirst value valueFirst)
        valueSecond = 0 ∧
      diagonalReservoirGeneratorJet
          (normalizedThetaCoordinateJet kernel value)
          (normalizedThetaCoordinateFirstJet
            kernel kernelFirst value valueFirst)
          (normalizedThetaSourceJet kernel kernelFirst value) +
        alpha * normalizedThetaCoordinateJet kernel value = 0 := by
  constructor
  · exact hvisible
  · rw [normalizedReservoirGeneratorJet_eq_neg_alpha
      kernel kernelFirst alpha value valueFirst hkernel htransport]
    ring

/-- The remaining source row is not part of the two closed graph rows.  If
one insists on turning the boundary source into a third ordinary eigenvector
coordinate, this is the additional residual that must vanish.  The
source-extended *relation* is designed precisely so that this quantity is a
boundary trace rather than a new bulk eigen-equation. -/
def normalizedSourceCompanionResidual
    (alpha source sourceFirst coordinate : ℂ) : ℂ :=
  diagonalSourcePencilResidualJet
    alpha source sourceFirst coordinate

end

end NativeContinuousThetaNormalizedSourceRelation
end AnalyticEEP
end HatHull
end EEPRH
