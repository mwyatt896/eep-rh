import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Completion and RH reduction for the canonical fused Stokes gate

This file discharges every step after the finite collared-Hat comparison.
It proves convergence of the actual finite signed Green flux to the already
constructed nonzero completed profile boundary.  Therefore nonnegativity at
all canonical finite cutoffs passes to the completed flux, gives the forward
hierarchy inequality, and the existing native Xi reflection theorem supplies
the reverse inequality and Mathlib's exact `RiemannHypothesis` conclusion.

The one unresolved statement is deliberately named
`HasCanonicalPhysicalFiniteStokesClosure`: the canonical finite terminal
residual vanishes at every cutoff.  It is not a field of the EEP carrier and
no inhabitant is constructed here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeCompletedStokesReduction

open Filter
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeFullScaleEulerThetaPencil
open NativeRiemannReduction

noncomputable section

/-! ## Exact unresolved finite theorem -/

/-- The canonical physical finite Stokes law, with no free scalar or scale.
This is the precise remaining collared-Hat incidence theorem. -/
def HasCanonicalPhysicalFiniteStokesClosure : Prop :=
  ∀ (sigma tau : ℝ) (n : ℕ),
    fusedHodgeCanonicalTerminalStokesResidual
      (canonicalFusedHodgeThetaCutoffNat sigma tau n) n = 0

/-! ## Finite-to-completed Green flux -/

/-- The signed Green pairings converge because both entries of the same
finite boundary port converge in the positive profile Hilbert space. -/
theorem signedGreenFlux_fusedThetaProfileScalePort_nat_tendsto
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ => signedGreenFlux
        (fusedThetaProfileScalePort
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)))
      atTop
      (nhds (signedGreenFlux
        (completedFusedThetaProfileScalePort hzero))) := by
  have hinner : Tendsto
      (fun n : ℕ => inner ℝ
        (fusedThetaProfileScalePort
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)).value
        (fusedThetaProfileScalePort
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)).normalFlux)
      atTop
      (nhds (inner ℝ
        (completedFusedThetaProfileScalePort hzero).value
        (completedFusedThetaProfileScalePort hzero).normalFlux)) :=
    Filter.Tendsto.inner
      (fusedThetaProfileScalePort_value_nat_tendsto hzero)
      (fusedThetaProfileScalePort_normal_nat_tendsto hzero)
  simpa [signedGreenFlux] using Filter.Tendsto.const_mul 2 hinner

/-- Canonical finite Stokes closure makes every finite Fold flux nonnegative
at a native Xi zero. -/
theorem finite_signedGreenFlux_nonnegative_of_canonicalClosure
    (hclosure : HasCanonicalPhysicalFiniteStokesClosure)
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux
      (fusedThetaProfileScalePort
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)) := by
  apply signedGreenFlux_nonnegative_of_nativeXi_of_canonicalResidual_zero
    (canonicalFusedHodgeThetaCutoffNat sigma tau n) n
  · simpa using
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)
  · exact hclosure sigma tau n

/-- Nonnegative finite flux survives inverse-limit completion. -/
theorem completed_signedGreenFlux_nonnegative_of_canonicalClosure
    (hclosure : HasCanonicalPhysicalFiniteStokesClosure)
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux
      (completedFusedThetaProfileScalePort hzero) := by
  apply ge_of_tendsto
    (signedGreenFlux_fusedThetaProfileScalePort_nat_tendsto hzero)
  exact Filter.Eventually.of_forall fun n =>
    finite_signedGreenFlux_nonnegative_of_canonicalClosure
      hclosure n hzero

/-- The finite physical theorem supplies the forward critical-line half. -/
theorem nativeXiZero_sigma_le_half_of_canonicalClosure
    (hclosure : HasCanonicalPhysicalFiniteStokesClosure)
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    sigma ≤ (1 / 2 : ℝ) := by
  exact (completedProfileFlux_nonnegative_iff_sigma_le_half hzero).mp
    (completed_signedGreenFlux_nonnegative_of_canonicalClosure
      hclosure hzero)

/-! ## Existing reflection and exact RH suffix -/

/-- The canonical finite comparison, if constructed from primitive physical
incidence, yields native zero-mode passivity. -/
theorem nativeXiZeroModePassivity_of_canonicalPhysicalFiniteStokesClosure
    (hclosure : HasCanonicalPhysicalFiniteStokesClosure) :
    NativeXiZeroModePassivity := by
  intro point hkernel
  rw [hierarchyMultiplier_le_one_iff]
  exact nativeXiZero_sigma_le_half_of_canonicalClosure hclosure
    ((nativeXiZeroKernel_eq_zero_iff point).1 hkernel)

/-- Reflection turns the forward finite-to-completed estimate into the exact
native critical-line law. -/
theorem nativeXiCriticalLine_of_canonicalPhysicalFiniteStokesClosure
    (hclosure : HasCanonicalPhysicalFiniteStokesClosure) :
    NativeXiCriticalLineLaw := by
  exact nativeXiCriticalLine_of_zeroModePassivity
    (nativeXiZeroModePassivity_of_canonicalPhysicalFiniteStokesClosure
      hclosure)

/-- Fully machine-checked suffix from the one remaining finite physical
Stokes theorem to Mathlib's exact Riemann hypothesis proposition. -/
theorem riemannHypothesis_of_canonicalPhysicalFiniteStokesClosure
    (hclosure : HasCanonicalPhysicalFiniteStokesClosure) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_canonicalPhysicalFiniteStokesClosure hclosure)

end

end NativeCanonicalEulerFusedHodgeCompletedStokesReduction
end AnalyticEEP
end HatHull
end EEPRH
