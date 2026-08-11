import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalDirichletGramAudit

/-!
# Finite full-Hodge acceptance block on the corrected Euler carrier

The first full-Hodge candidate must use the normal/current differential, not
the already rejected Gram matrix of raw Dirichlet values.  This file builds
the smallest fixed finite complex retaining all data needed at the selected
physical `H` seam:

* the parent/child/source hierarchy current;
* the two role-labelled physical Dirichlet traces;
* the two role-labelled physical normal traces; and
* the authenticated coloured AP/QECC seam certificate.

Its differential is the direct sum of the source-conservation row and the
two oriented endpoint rows of the physical normal current.  Its energy is a
genuine sum of squares, hence positive.  On the canonical current the source
row vanishes, but the normal incidence remains and agrees, at a native-Xi
zero, with the already constructed hierarchy Dirichlet bulk.

The final calculation is the finite H4 acceptance test.  It computes the
exact difference between the mixed Dirichlet/normal Green response and this
positive normal energy.  The calculation is unconditional; it does not
declare the difference zero and uses no zero-location or critical-line
premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFullHodgeFiniteAcceptance

open scoped RealInnerProductSpace
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerQECCPhysicalDirichletGramAudit
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerQECCPhysicalThetaDominanceBoundary
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency

noncomputable section

/-! ## Fixed finite current and differential -/

/-- The three fixed rows in the first full-Hodge finite acceptance block. -/
inductive FullHodgeFiniteDirection where
  | sourceConservation
  | physicalInitial
  | physicalTerminal
  deriving DecidableEq, Repr

instance : Fintype FullHodgeFiniteDirection where
  elems := {.sourceConservation, .physicalInitial, .physicalTerminal}
  complete direction := by cases direction <;> simp

/-- A finite current retaining hierarchy, physical role, and normal data.
The AP/QECC ownership of the physical rows is supplied by the closed
certificate below rather than by an independently replaceable scalar. -/
structure FullHodgeFiniteCurrent (H : Type*) where
  hierarchy : ThetaSourceAwareCurrent H
  dirichlet : PhysicalRoleScaleCurrent H
  normal : PhysicalRoleScaleCurrent H

/-- Fixed covariant differential: one source row and the two oriented
physical endpoint rows.  The operator itself contains no spectral
parameter. -/
def fullHodgeFiniteDifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : FullHodgeFiniteCurrent H) :
    FullHodgeFiniteDirection → H
  | .sourceConservation => thetaSourceAwareIncidence current.hierarchy
  | .physicalInitial =>
      physicalRoleScaleBoundaryOperator current.normal .initial
  | .physicalTerminal =>
      physicalRoleScaleBoundaryOperator current.normal .terminal

/-- Fixed positive local metric: the ordinary sum of squared norms of every
named differential row. -/
def fullHodgeFiniteEnergy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : FullHodgeFiniteCurrent H) : ℝ :=
  ‖fullHodgeFiniteDifferential current .sourceConservation‖ ^ 2 +
    ‖fullHodgeFiniteDifferential current .physicalInitial‖ ^ 2 +
    ‖fullHodgeFiniteDifferential current .physicalTerminal‖ ^ 2

theorem fullHodgeFiniteEnergy_nonnegative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : FullHodgeFiniteCurrent H) :
    0 ≤ fullHodgeFiniteEnergy current := by
  unfold fullHodgeFiniteEnergy
  positivity

/-! ## Same-carrier canonical current -/

/-- All three current families are projections of one corrected carrier. -/
def carrierFullHodgeFiniteCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    FullHodgeFiniteCurrent
      NativeSpectralHatCoupling.SpectralHatHilbert where
  hierarchy := carrierThetaSourceAwareCurrent carrier
  dirichlet := carrierPhysicalRoleDirichletCurrent carrier
  normal := carrierPhysicalRoleNormalCurrent carrier

@[simp]
theorem carrierFullHodge_sourceDifferential_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    fullHodgeFiniteDifferential
        (carrierFullHodgeFiniteCurrent carrier)
        FullHodgeFiniteDirection.sourceConservation = 0 := by
  change thetaSourceAwareIncidence
      (carrierThetaSourceAwareCurrent carrier) = 0
  exact thetaSourceAwareIncidence_carrier_eq_zero carrier

/-- The positive finite energy reduces exactly to the Gram energy of the
physical normal current; no Dirichlet value has been substituted for a
normal trace. -/
theorem carrierFullHodgeFiniteEnergy_eq_normalIncidence
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    fullHodgeFiniteEnergy (carrierFullHodgeFiniteCurrent carrier) =
      physicalRoleScaleIncidenceEnergy
        (carrierPhysicalRoleNormalCurrent carrier) := by
  unfold fullHodgeFiniteEnergy physicalRoleScaleIncidenceEnergy
  change
    ‖thetaSourceAwareIncidence
        (carrierThetaSourceAwareCurrent carrier)‖ ^ 2 +
        ‖physicalRoleScaleBoundaryOperator
          (carrierPhysicalRoleNormalCurrent carrier) .initial‖ ^ 2 +
        ‖physicalRoleScaleBoundaryOperator
          (carrierPhysicalRoleNormalCurrent carrier) .terminal‖ ^ 2 =
      ‖physicalRoleScaleBoundaryOperator
          (carrierPhysicalRoleNormalCurrent carrier) .initial‖ ^ 2 +
        ‖physicalRoleScaleBoundaryOperator
          (carrierPhysicalRoleNormalCurrent carrier) .terminal‖ ^ 2
  rw [thetaSourceAwareIncidence_carrier_eq_zero]
  simp

/-- At a closed native-Xi boundary the normal-incidence energy is the
existing positive one-collar hierarchy bulk. -/
theorem carrierFullHodgeFiniteEnergy_eq_positiveBulk_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fullHodgeFiniteEnergy (carrierFullHodgeFiniteCurrent carrier) =
      carrierPhysicalHierarchyPositiveBulk carrier := by
  rw [carrierFullHodgeFiniteEnergy_eq_normalIncidence,
    physicalRoleScaleIncidenceEnergy_eq]
  obtain ⟨_returnValue, hreturnNormal⟩ :=
    carrierPhysicalBoundaryReturnCurrents_eq_zero_of_nativeXiEEP_eq_zero
      carrier hzero
  rw [hreturnNormal, sub_zero]
  change
    2 * ‖(carrierFoldScaleCollarBoundaryPort carrier).normalFlux‖ ^ 2 =
      carrierPhysicalHierarchyPositiveBulk carrier
  rw [show
      (carrierFoldScaleCollarBoundaryPort carrier).normalFlux =
          carrierScaleFiniteDifferenceBoundaryMode carrier by rfl]
  exact (carrierPhysicalHierarchyPositiveBulk_eq_detail carrier).symm

/-! ## Mixed Green response and exact H4 acceptance residual -/

/-- The boundary response is the physical mixed Dirichlet/normal Green
pairing on the very same finite current. -/
def fullHodgeFiniteBoundaryResponse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : FullHodgeFiniteCurrent H) : ℝ :=
  physicalRoleScaleIncidenceGreenPairing current.dirichlet current.normal

theorem carrierFullHodgeFiniteBoundaryResponse_eq_mismatch_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fullHodgeFiniteBoundaryResponse
        (carrierFullHodgeFiniteCurrent carrier) =
      correctedBoundaryScaleFluxMismatch carrier := by
  exact carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    carrier hzero

/-- Exact finite gap between the mixed Green boundary and the positive
normal energy.  This is what a genuine transverse Hodge/source component
must account for; it is not defined to vanish. -/
theorem carrierFullHodge_boundary_sub_energy_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fullHodgeFiniteBoundaryResponse
          (carrierFullHodgeFiniteCurrent carrier) -
        fullHodgeFiniteEnergy (carrierFullHodgeFiniteCurrent carrier) =
      2 * (1 - hierarchyMultiplier (sigma, tau)) *
        (2 * hierarchyMultiplier (sigma, tau) - 1) *
        ‖carrierCollarMode carrier‖ ^ 2 := by
  rw [carrierFullHodgeFiniteBoundaryResponse_eq_mismatch_of_nativeXiEEP_eq_zero
      carrier hzero,
    carrierFullHodgeFiniteEnergy_eq_positiveBulk_of_nativeXiEEP_eq_zero
      carrier hzero,
    correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero carrier hzero,
    carrierPhysicalHierarchyPositiveBulk_eq]
  ring

/-! ## Closed provenance and kill-gate statement -/

/-- The finite operator retains the authenticated coloured AP/QECC seam and
uses only same-carrier projections.  It contains no claim that the H4 gap
vanishes. -/
structure FullHodgeFiniteAcceptanceCertificate : Prop where
  topologyNonzero : hMiddleRoleScaleBoundary ≠ 0
  endpointsDistinct :
    physicalHMiddleEndpointPoint .initial ≠
      physicalHMiddleEndpointPoint .terminal
  metricNonnegative :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (current : FullHodgeFiniteCurrent H),
      0 ≤ fullHodgeFiniteEnergy current
  canonicalSourceClosed :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau),
      fullHodgeFiniteDifferential
        (carrierFullHodgeFiniteCurrent carrier)
        FullHodgeFiniteDirection.sourceConservation = 0

theorem fullHodgeFiniteAcceptanceCertificate :
    FullHodgeFiniteAcceptanceCertificate where
  topologyNonzero := hMiddleRoleScaleBoundary_ne_zero
  endpointsDistinct := physicalHMiddleEndpointPoint_ne
  metricNonnegative := fullHodgeFiniteEnergy_nonnegative
  canonicalSourceClosed := carrierFullHodge_sourceDifferential_eq_zero

end

end NativeCanonicalEulerFullHodgeFiniteAcceptance
end AnalyticEEP
end HatHull
end EEPRH
