import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroIntervalIntegratedSqueeze

/-!
# Xi-zero source--memory pointwise identity feasibility

K6.19 proves that strong vanishing of the coefficient gap would force an
exact pointwise equality between the cross-role theta source and the fixed
one-step Duhamel memory.  This file evaluates that equality in the primitive
finite coefficient fibre.

Both sides use the same faithful closed-energy embedding.  The vector-valued
identity is therefore equivalent to one scalar Volterra integral equation:

`I * K(x) = -freePhase alpha (x-a) * ∫ t in (x-a)..x, weightedSource alpha t`.

The K5/K6.1 geometric maps neither lose nor create this equation; their
injectivity can only transport it.  A zero-step test proves that the equation
is not a formal identity valid for arbitrary scale steps.  At the physical
nonzero Hat step it remains a genuinely new analytic statement.

No pointwise identity, trace-class structure, closure certificate,
critical-line law, or RH conclusion is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroSourceMemoryPointwiseIdentity

open Filter MeasureTheory Set Topology
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerThetaDuhamelEndpointCollars
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeCanonicalEulerXiZeroCoefficientSpaceConvergence
open NativeCanonicalEulerXiZeroIntervalIntegratedSqueeze
open NativeCenteredThetaGaugePencil
open NativeCenteredThetaModeDifferential
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaThreeRoleAssembly
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeDivisionFreeThetaCAPPencil
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff

noncomputable section

/-! ## Primitive coordinate normal forms -/

/-- The cross-role source is exactly the faithful closed-energy embedding of
`I` times the scalar theta kernel. -/
theorem crossRoleSourceInjection_thetaKernelSourceCoefficientFiber
    (x : ℝ) :
    crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x) =
      closedThetaEnergyCoefficientFiber
        (Complex.I * centeredThetaKernelComplex x) := by
  rfl

/-- The proposed vector identity is equivalent to the underlying scalar
source--memory identity.  No geometric synthesis theorem is needed: both
vectors already use the same injective finite-fibre embedding. -/
theorem crossRoleThetaSource_eq_thetaDuhamelEnergyFiber_iff
    (alpha : ℂ) (a x : ℝ) :
    crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x) =
        thetaDuhamelEnergyFiber alpha a x ↔
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory alpha a x := by
  rw [crossRoleSourceInjection_thetaKernelSourceCoefficientFiber,
    thetaDuhamelEnergyFiber]
  exact closedThetaEnergyCoefficientFiber_injective.eq_iff

/-- The K6.19 fixed residual vanishes pointwise exactly when the scalar
Volterra equation holds at every logarithmic coordinate. -/
theorem thetaSourceDuhamelLimitResidualFunction_eq_zero_iff_scalar
    (alpha : ℂ) (a : ℝ) :
    thetaSourceDuhamelLimitResidualFunction alpha a = 0 ↔
      ∀ x : ℝ,
        Complex.I * centeredThetaKernelComplex x =
          centeredThetaDuhamelScaleMemory alpha a x := by
  constructor
  · intro hzero x
    have hx := congrFun hzero x
    have hvector :
        crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x) =
          thetaDuhamelEnergyFiber alpha a x := by
      exact sub_eq_zero.mp (by
        simpa [thetaSourceDuhamelLimitResidualFunction] using hx)
    exact
      (crossRoleThetaSource_eq_thetaDuhamelEnergyFiber_iff alpha a x).mp
        hvector
  · intro hscalar
    funext x
    have hvector :=
      (crossRoleThetaSource_eq_thetaDuhamelEnergyFiber_iff alpha a x).mpr
        (hscalar x)
    simpa [thetaSourceDuhamelLimitResidualFunction] using
      sub_eq_zero.mpr hvector

/-- Consequently, the strong K6.17 gap squeeze would imply the scalar
Volterra identity at every coordinate. -/
theorem scalar_source_memory_identity_of_gap_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (hgap : Tendsto
      (fun radius : ℕ =>
        canonicalSourceDuhamelCoefficientGap radius hzero)
      atTop (nhds 0)) :
    ∀ x : ℝ,
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep x := by
  exact
    (thetaSourceDuhamelLimitResidualFunction_eq_zero_iff_scalar
      (centeredSpectralParameter sigma tau)
      physicalHierarchyLogStep).mp
        (thetaSourceDuhamelLimitResidualFunction_eq_zero_of_gap_tendsto
          hzero hgap)

/-! ## Feasibility checks -/

/-- With zero scale step, the interval-integrated Duhamel memory is exactly
zero. -/
@[simp]
theorem centeredThetaDuhamelScaleMemory_zero_step
    (alpha : ℂ) (x : ℝ) :
    centeredThetaDuhamelScaleMemory alpha 0 x = 0 := by
  simp [centeredThetaDuhamelScaleMemory]

/-- The source--memory identity is not a structural identity valid at every
scale step: it already fails at the central coordinate for step zero. -/
theorem sourceMemoryPointwiseIdentity_zero_step_false (alpha : ℂ) :
    ¬ ∀ x : ℝ,
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory alpha 0 x := by
  intro hidentity
  have hcentral := hidentity 0
  rw [centeredThetaDuhamelScaleMemory_zero_step] at hcentral
  exact
    (mul_ne_zero Complex.I_ne_zero centeredThetaKernelComplex_zero_ne)
      hcentral

/-- At the physical Hat step, the proposed pointwise identity contains this
explicit central interval equation.  This is an analytic obligation, not a
consequence of K5/K6.1 coordinate injectivity. -/
theorem physicalSourceMemoryPointwiseIdentity_implies_centralIntegral
    (alpha : ℂ)
    (hidentity : ∀ x : ℝ,
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory alpha
          physicalHierarchyLogStep x) :
    Complex.I * centeredThetaKernelComplex 0 =
      -centeredThetaFreePhase alpha (-physicalHierarchyLogStep) *
        (∫ t : ℝ in (-physicalHierarchyLogStep)..0,
          centeredThetaWeightedSource alpha t) := by
  simpa [centeredThetaDuhamelScaleMemory] using hidentity 0

end
end NativeCanonicalEulerXiZeroSourceMemoryPointwiseIdentity
end AnalyticEEP
end HatHull
end EEPRH
