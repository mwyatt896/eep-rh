import EEPRH.AnalyticEEP.NativeCanonicalEulerFullHodgeFiniteAcceptance
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaFiniteIntertwining
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCanonicalSourceCutoff
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation
import EEPRH.AnalyticEEP.NativeFullScaleEulerThetaPencil

/-!
# Full-Hodge bridge to the profile-faithful theta source

This file joins the corrected tile-native Euler carrier to the already
constructed continuous theta source system without compressing either side
to a scalar readout.  One bundled cutoff retains:

* the corrected arithmetic--geometry--topology carrier;
* its physical finite normal/Dirichlet current;
* the complete two-channel theta energy profile;
* the parameter-independent theta source profile; and
* the authenticated stationary-`H` source-detail route.

The finite theta generator intertwining, source reconstruction, source-node
losslessness, and positivity are all unconditional.  A native Xi zero is
used only to identify the finite energy profile with the canonical closed
theta state and to expose the exact remaining H4 Green residual.  That
residual is calculated, not assumed to vanish.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFullHodgeThetaProfileBridge

open NativeCanonicalEulerFullHodgeFiniteAcceptance
open NativeCanonicalEulerTileCarrier
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeFullScaleEulerThetaPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis
open MetaTile

noncomputable section

/-! ## One fused finite cutoff -/

/-- A cutoff of the analytic theta current attached to one corrected EEP
carrier.  The spectral coordinates occur only in the carrier index; the
physical operators used below are the already fixed, parameter-independent
ones. -/
structure CanonicalEulerFullHodgeThetaCutoff (sigma tau : ℝ) where
  carrier : CanonicalEulerTileCarrier sigma tau
  radius : ℝ

/-- Centered continuous parameter read from the same carrier index. -/
def cutoffCenteredParameter
    {sigma tau : ℝ}
    (_cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) : ℂ :=
  centeredSpectralParameter sigma tau

/-- Corrected physical finite current of the fused cutoff. -/
def cutoffPhysicalCurrent
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :=
  carrierFullHodgeFiniteCurrent cutoff.carrier

/-- Complete positive theta-energy profile; no scalar Mellin readout has
been taken. -/
def cutoffThetaEnergyProfile
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :=
  finiteThetaEnergyProfile cutoff.radius (cutoffCenteredParameter cutoff)

/-- Complete finite source-separated generator profile. -/
def cutoffThetaGeneratorProfile
    {sigma tau : ℝ}
    (pairDerivative : ℝ)
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :=
  finiteThetaGeneratorProfile pairDerivative cutoff.radius
    (cutoffCenteredParameter cutoff)

/-- The genuine parameter-independent theta source on the same logarithmic
cutoff. -/
def cutoffThetaSourceProfile
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :=
  thetaKernelSourceCutoffProfile cutoff.radius

/-- Authenticated orthogonal stationary-`H` detail carrying that source. -/
def cutoffThetaSourceDetail
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :=
  thetaSourceOccurrenceDetail (cutoffThetaSourceProfile cutoff)

/-! ## Full-state reconstruction and finite intertwining -/

/-- The cutoff of the full source-retaining bilateral theta state. -/
def finiteFullThetaSourceFunction
    (radius : ℝ) (alpha : ℂ) :
    ℝ → NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientFiber :=
  (Set.Icc (-radius) radius).indicator
    (NativeContinuousThetaSeamCompression.bilateralThetaSourceCoefficientState
      alpha)

/-- The energy and source profiles reconstruct the complete two-channel
theta state pointwise.  This is the same-current bridge: neither component
is attached after the fact. -/
theorem finiteTheta_energy_add_source_eq_full
    (radius : ℝ) (alpha : ℂ) :
    (fun x => finiteThetaEnergyFunction radius alpha x +
        thetaKernelSourceCutoffFunction radius x) =
      finiteFullThetaSourceFunction radius alpha := by
  funext x
  rw [bilateralThetaSourceCutoff_sub_erasure radius alpha x]
  by_cases hx : x ∈ Set.Icc (-radius) radius
  · simp [finiteThetaEnergyFunction, finiteFullThetaSourceFunction, hx]
  · simp [finiteThetaEnergyFunction, finiteFullThetaSourceFunction, hx]

/-- The finite source-separated Euler generator intertwines with the full
profile on every authenticated Hat depth, before any Xi zero is assumed. -/
theorem cutoffThetaHatIntertwining
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau)
    (pairDerivative : ℝ) (depth : ℕ) :
    thetaProfileHatJ depth
        (cutoffThetaGeneratorProfile pairDerivative cutoff) =
      (-(cutoffCenteredParameter cutoff)) •
        thetaProfileHatJ depth (cutoffThetaEnergyProfile cutoff) := by
  exact thetaProfileHatJ_finiteThetaGenerator depth pairDerivative
    cutoff.radius (cutoffCenteredParameter cutoff)

/-! ## The positive transverse source row -/

/-- Positive transverse source-detail energy supplied by the authenticated
stationary-`H` occurrence. -/
def cutoffThetaTransverseEnergy
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) : ℝ :=
  ‖cutoffThetaSourceDetail cutoff‖ ^ 2

theorem cutoffThetaTransverseEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :
    0 ≤ cutoffThetaTransverseEnergy cutoff := by
  exact sq_nonneg _

/-- Exact PF/QECC incidence value of the transverse source row. -/
theorem cutoffThetaTransverseEnergy_eq
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :
    cutoffThetaTransverseEnergy cutoff =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        ‖cutoffThetaSourceProfile cutoff‖ ^ 2 := by
  simpa [cutoffThetaTransverseEnergy, cutoffThetaSourceDetail] using
    (thetaSourceOccurrenceDetail_energy
      (cutoffThetaSourceProfile cutoff))

/-- The fixed Hat memory colligation routes the genuine theta source
losslessly. -/
theorem cutoffThetaSourceNode_energy
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :
    NativeProfileFaithfulHatThetaScaleMemoryColligation.ThetaProfileScaleMemoryState.energy
        (thetaSourceSystemNodeOutput
          (thetaProfileHatJ 0 (cutoffThetaEnergyProfile cutoff))
          (cutoffThetaSourceProfile cutoff)) =
      NativeProfileFaithfulHatThetaScaleMemoryColligation.ThetaProfileScaleMemoryState.energy
        (thetaSourceSystemNodeInput
          (thetaProfileHatJ 0 (cutoffThetaEnergyProfile cutoff))
          (cutoffThetaSourceProfile cutoff)) := by
  exact thetaSourceSystemNode_energy _ _

/-- The corresponding conservative boundary relation has zero Green defect;
this statement contains no spectral parameter or Xi-zero premise. -/
theorem cutoffThetaSourceBoundary_green_zero
    {sigma tau : ℝ}
    (left right : CanonicalEulerFullHodgeThetaCutoff sigma tau) :
    NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation.thetaSourceAwareBoundaryGreenForm
        (canonicalThetaSourceBoundaryTrace
          (cutoffThetaSourceProfile left))
        (canonicalThetaSourceBoundaryTrace
          (cutoffThetaSourceProfile right)) = 0 := by
  exact canonicalThetaSourceBoundaryTrace_green_zero _ _

/-! ## Combined positive energy and the exact remaining H4 residual -/

/-- The positive finite energy after adding the genuine transverse theta
source detail to the corrected normal block. -/
def cutoffFullHodgeEnergy
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) : ℝ :=
  fullHodgeFiniteEnergy (cutoffPhysicalCurrent cutoff) +
    cutoffThetaTransverseEnergy cutoff

theorem cutoffFullHodgeEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau) :
    0 ≤ cutoffFullHodgeEnergy cutoff := by
  exact add_nonneg
    (fullHodgeFiniteEnergy_nonnegative (cutoffPhysicalCurrent cutoff))
    (cutoffThetaTransverseEnergy_nonnegative cutoff)

/-- A native Xi zero closes the centered analytic boundary for this very
same carrier index. -/
theorem cutoff_centeredXi_zero_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    centeredXiEEP (cutoffCenteredParameter cutoff) = 0 := by
  exact centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero

/-- At a native Xi zero the finite profile is exactly the cutoff of the
canonical closed theta state. -/
theorem cutoffThetaEnergyFunction_eq_closed_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    finiteThetaEnergyFunction cutoff.radius
        (cutoffCenteredParameter cutoff) =
      (Set.Icc (-cutoff.radius) cutoff.radius).indicator fun x =>
        NativeContinuousThetaXiZeroCanonicalCarrier.closedThetaEnergyCoefficientFiber
          (NativeHedenmalmThetaGaugeCandidate.centeredThetaMode
            (cutoffCenteredParameter cutoff) x) := by
  exact finiteThetaEnergyFunction_eq_closed_of_centeredXi
    cutoff.radius (cutoffCenteredParameter cutoff)
    (cutoff_centeredXi_zero_of_nativeXi_zero cutoff hzero)

set_option maxHeartbeats 1000000 in
/-- Exact H4 remainder after the already authenticated positive theta-source
detail is added.  This theorem is diagnostic: it neither defines the source
energy from the desired remainder nor asserts that the remainder vanishes. -/
theorem cutoff_boundary_sub_fullHodgeEnergy_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : CanonicalEulerFullHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fullHodgeFiniteBoundaryResponse (cutoffPhysicalCurrent cutoff) -
        cutoffFullHodgeEnergy cutoff =
      2 * (1 - hierarchyMultiplier (sigma, tau)) *
          (2 * hierarchyMultiplier (sigma, tau) - 1) *
          ‖NativeCanonicalEulerSameCurrentFoldGreen.carrierCollarMode
            cutoff.carrier‖ ^ 2 -
        cutoffThetaTransverseEnergy cutoff := by
  unfold cutoffFullHodgeEnergy cutoffPhysicalCurrent
  rw [show
    fullHodgeFiniteBoundaryResponse
          (carrierFullHodgeFiniteCurrent cutoff.carrier) -
        (fullHodgeFiniteEnergy
            (carrierFullHodgeFiniteCurrent cutoff.carrier) +
          cutoffThetaTransverseEnergy cutoff) =
      (fullHodgeFiniteBoundaryResponse
          (carrierFullHodgeFiniteCurrent cutoff.carrier) -
        fullHodgeFiniteEnergy
          (carrierFullHodgeFiniteCurrent cutoff.carrier)) -
          cutoffThetaTransverseEnergy cutoff by ring]
  rw [carrierFullHodge_boundary_sub_energy_of_nativeXiEEP_eq_zero
    cutoff.carrier hzero]

end

end NativeCanonicalEulerFullHodgeThetaProfileBridge
end AnalyticEEP
end HatHull
end EEPRH
