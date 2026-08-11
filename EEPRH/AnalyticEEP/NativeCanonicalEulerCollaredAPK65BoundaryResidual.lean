import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPCriticalLineK65
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeOrientedEndpointNormalForm
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceBalance

/-!
# The exact radius-coherent residual behind Gate K6.5

This file performs the finite comparison requested by the K6.5 boundary
completion audit.  It does not assume that the comparison closes.

There are two distinct boundary realizations in the existing development:

* the profile-valued Fold flux obtained from the fused Hodge/Duhamel carrier;
* the scalar physical Fold/return pairing obtained from the canonical Euler
  tile carrier and the authenticated QECC seam.

At a native-Xi zero, the K6.4 mixed-metric energy is exactly the positive
interior term in the correctly oriented finite Hodge residual.  Consequently
the K6.5 residual splits, at every radius, into

`profile-to-scalar boundary gap - oriented seam residual`.

This decomposition is the same-current finite Stokes statement available
from the compiled sources.  It also shows that convergence of the oriented
seam residual alone is sufficient for the earlier profile-flux RH suffix,
whereas the present K6.5 target additionally asks for agreement of the two
boundary realizations.  No such agreement or tail convergence is asserted
here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPK65BoundaryResidual

open Filter Topology
open NativeCanonicalEulerCollaredAPCriticalLineK65
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
open NativeCanonicalEulerFusedHodgeCompletedStokesReduction
open NativeCanonicalEulerFusedHodgeOrientedEndpointNormalForm
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeStokesOrientationCorrection
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen

noncomputable section

/-! ## The bounded residual and its two finite constituents -/

/-- The exact K6.5 finite residual: complete K6.4 mixed energy minus the
physical scalar Fold/return boundary read from the same canonical carrier. -/
def k65BoundaryResidual (sigma tau : ℝ) (radius : ℕ) : ℝ :=
  canonicalK64MixedMetricPhysicalEnergy sigma tau radius -
    carrierPhysicalRoleScaleIncidenceGreenPairing
      (canonicalCarrier sigma tau)

/-- Finite profile-valued Fold flux at the canonical radius. -/
def k65FiniteProfileFlux (sigma tau : ℝ) (radius : ℕ) : ℝ :=
  signedGreenFlux
    (fusedThetaProfileScalePort
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius))

/-- Difference between the finite profile boundary and the scalar QECC
Fold/return boundary.  This is not declared to vanish. -/
def k65ProfileToScalarBoundaryGap
    (sigma tau : ℝ) (radius : ℕ) : ℝ :=
  k65FiniteProfileFlux sigma tau radius -
    carrierPhysicalRoleScaleIncidenceGreenPairing
      (canonicalCarrier sigma tau)

/-- K6.4's finite mixed energy is definitionally the canonical fused-Hodge
positive interior energy. -/
@[simp]
theorem canonicalK64MixedMetricPhysicalEnergy_eq_fusedHodgeInterior
    (sigma tau : ℝ) (radius : ℕ) :
    canonicalK64MixedMetricPhysicalEnergy sigma tau radius =
      fusedHodgeCanonicalPositiveInteriorEnergy
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) := by
  rfl

/-- The requested finite residual decomposition.  The source storage is
first oriented as an internal telescope; at a native-Xi zero the exterior
Xi seam closes, leaving exactly the profile boundary minus the complete
mixed-metric interior energy. -/
theorem k65BoundaryResidual_eq_profileGap_sub_orientedResidual
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    k65BoundaryResidual sigma tau radius =
      k65ProfileToScalarBoundaryGap sigma tau radius -
        fusedHodgeCanonicalOrientedTerminalResidual
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius) radius := by
  unfold k65BoundaryResidual k65ProfileToScalarBoundaryGap
    k65FiniteProfileFlux
  rw [canonicalK64MixedMetricPhysicalEnergy_eq_fusedHodgeInterior]
  rw [fusedHodgeCanonicalOrientedTerminalResidual_of_nativeXi_zero
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius) radius hzero]
  rw [← fusedHodgeCanonicalPositiveInteriorEnergy_eq_two_norm_sq]
  ring

/-- The same decomposition written with the earlier unoriented diagnostic
residual.  The extra subtraction is the once-injected source energy which
the raw residual counts a second time after transport.  This is why the raw
`fusedHodgeFiniteTerminalStokesResidual` cannot itself be used as the final
tail without the orientation correction. -/
theorem k65BoundaryResidual_eq_profileGap_sub_rawResidual_sub_injected
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    k65BoundaryResidual sigma tau radius =
      k65ProfileToScalarBoundaryGap sigma tau radius -
        NativeCanonicalEulerFusedHodgeFiniteStokesAssembly.fusedHodgeFiniteTerminalStokesResidual
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
          fusedCanonicalPhysicalScaleStep
          (fusedCanonicalPhysicalMellinMultiplier
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)) radius -
        fusedHodgeCanonicalInjectedSourceEnergy
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius) := by
  rw [k65BoundaryResidual_eq_profileGap_sub_orientedResidual radius hzero]
  rw [fusedHodgeCanonicalOrientedResidual_eq_old_add_injected]
  unfold fusedHodgeCanonicalTerminalStokesResidual
  ring

/-! ## The independent scalar source balance -/

/-- Rewriting the scalar physical pairing by its already proved same-current
theta-source Green--Stokes law does not close the K6.5 residual; it exposes
the retained root-source trace explicitly. -/
theorem k65BoundaryResidual_eq_energy_add_bulk_sub_rootSource
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    k65BoundaryResidual sigma tau radius =
      canonicalK64MixedMetricPhysicalEnergy sigma tau radius +
        carrierPhysicalHierarchyPositiveBulk
          (canonicalCarrier sigma tau) -
        carrierPhysicalHierarchyRootSourceTrace
          (canonicalCarrier sigma tau) := by
  have hbalance :=
    physicalPairing_add_positiveBulk_eq_rootSource_of_nativeXiEEP_eq_zero
      (canonicalCarrier sigma tau) hzero
  unfold k65BoundaryResidual
  linarith

/-! ## Exact convergence reduction -/

/-- The extra boundary agreement required by the K6.5 scalar target. -/
def HasK65ProfileToScalarBoundaryAgreement : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    Tendsto
      (fun radius : ℕ =>
        k65ProfileToScalarBoundaryGap sigma tau radius)
      atTop (nhds 0)

/-- The already isolated oriented seam-tail theorem, given a local name for
the K6.5 decomposition. -/
abbrev HasK65OrientedSeamTailClosure : Prop :=
  HasCanonicalXiZeroOrientedAsymptoticStokesClosure

/-- If the two genuinely independent tails close, then the bounded K6.5
residual converges to zero. -/
theorem k65BoundaryResidual_tendsto_zero_of_components
    (hboundary : HasK65ProfileToScalarBoundaryAgreement)
    (hseam : HasK65OrientedSeamTailClosure)
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto (fun radius : ℕ => k65BoundaryResidual sigma tau radius)
      atTop (nhds 0) := by
  have hgap := hboundary sigma tau hzero
  have horiented := hseam sigma tau hzero
  have hdifference := hgap.sub horiented
  have heventually :
      ∀ᶠ radius : ℕ in atTop,
        k65ProfileToScalarBoundaryGap sigma tau radius -
            fusedHodgeCanonicalOrientedTerminalResidual
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius) radius =
          k65BoundaryResidual sigma tau radius :=
    Filter.Eventually.of_forall fun radius =>
      (k65BoundaryResidual_eq_profileGap_sub_orientedResidual
        radius hzero).symm
  simpa only [sub_zero] using hdifference.congr' heventually

/-- A vanishing K6.5 residual is exactly the desired convergence of the
mixed-metric energies to the constant scalar boundary. -/
theorem k65Completion_of_boundaryResidual_tendsto_zero
    (hresidual : ∀ (sigma tau : ℝ),
      ∀ hzero : nativeXiEEP sigma tau = 0,
        Tendsto (fun radius : ℕ => k65BoundaryResidual sigma tau radius)
          atTop (nhds 0)) :
    HasK65SourceAwareMixedMetricBoundaryCompletion := by
  intro sigma tau hzero
  have hsum := (hresidual sigma tau hzero).add
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ =>
        carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau)) atTop
      (nhds (carrierPhysicalRoleScaleIncidenceGreenPairing
        (canonicalCarrier sigma tau))))
  simpa [k65BoundaryResidual] using hsum

/-- The exact two-premise constructor supplied by the finite decomposition.
Neither premise is hidden in the fused carrier. -/
theorem k65Completion_of_profileAgreement_and_orientedSeamClosure
    (hboundary : HasK65ProfileToScalarBoundaryAgreement)
    (hseam : HasK65OrientedSeamTailClosure) :
    HasK65SourceAwareMixedMetricBoundaryCompletion := by
  apply k65Completion_of_boundaryResidual_tendsto_zero
  intro sigma tau hzero
  exact k65BoundaryResidual_tendsto_zero_of_components
    hboundary hseam hzero

/-! ## What profile-to-scalar agreement means -/

/-- The finite profile-to-scalar gap tends to zero exactly when the completed
profile flux equals the scalar physical pairing.  This is the additional
cross-carrier theorem demanded by the K6.5 target. -/
theorem k65ProfileToScalarBoundaryGap_tendsto_zero_iff
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
        (fun radius : ℕ =>
          k65ProfileToScalarBoundaryGap sigma tau radius)
        atTop (nhds 0) ↔
      signedGreenFlux (completedFusedThetaProfileScalePort hzero) =
        carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau) := by
  have hflux := signedGreenFlux_fusedThetaProfileScalePort_nat_tendsto hzero
  have hconstant : Tendsto
      (fun _ : ℕ =>
        carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau))
      atTop
      (nhds (carrierPhysicalRoleScaleIncidenceGreenPairing
        (canonicalCarrier sigma tau))) := tendsto_const_nhds
  have hgapLimit := hflux.sub hconstant
  constructor
  · intro hzeroGap
    have hlimits := tendsto_nhds_unique
      (show Tendsto
        (fun radius : ℕ =>
          k65ProfileToScalarBoundaryGap sigma tau radius)
        atTop
        (nhds
          (signedGreenFlux (completedFusedThetaProfileScalePort hzero) -
            carrierPhysicalRoleScaleIncidenceGreenPairing
              (canonicalCarrier sigma tau))) by
          simpa [k65ProfileToScalarBoundaryGap, k65FiniteProfileFlux] using
            hgapLimit)
      hzeroGap
    linarith
  · intro heq
    have htarget :
        signedGreenFlux (completedFusedThetaProfileScalePort hzero) -
            carrierPhysicalRoleScaleIncidenceGreenPairing
              (canonicalCarrier sigma tau) = 0 := by
      rw [heq]
      ring
    rw [htarget] at hgapLimit
    simpa [k65ProfileToScalarBoundaryGap, k65FiniteProfileFlux] using
      hgapLimit

/-- At a native-Xi zero, the completed profile/scalar boundary difference is
the common hierarchy factor times the difference of two independently
constructed carrier norms. -/
theorem completedProfileFlux_sub_scalarPairing_eq_normGap
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    signedGreenFlux (completedFusedThetaProfileScalePort hzero) -
        carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau) =
      2 * hierarchyMultiplier (sigma, tau) *
        (1 - hierarchyMultiplier (sigma, tau)) *
        (‖completedFusedThetaProfileHatState hzero‖ ^ 2 -
          ‖carrierCollarMode (canonicalCarrier sigma tau)‖ ^ 2) := by
  rw [signedGreenFlux_completedFusedThetaProfileScalePort]
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    (canonicalCarrier sigma tau) hzero]
  rw [correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero
    (canonicalCarrier sigma tau) hzero]
  ring

end

end NativeCanonicalEulerCollaredAPK65BoundaryResidual
end AnalyticEEP
end HatHull
end EEPRH
