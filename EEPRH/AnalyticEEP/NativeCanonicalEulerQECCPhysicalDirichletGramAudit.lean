import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
import EEPRH.AnalyticEEP.NativeCanonicalEulerColouredGreenSelectionBoundary

/-!
# Acceptance audit for the physical Dirichlet incidence Gram energy

The exact QECC H-panel seam supplies two related finite quantities.

* Applying its incidence operator twice to the *Dirichlet values* gives the
  positive Gram energy `2 * ‖scaleValue - returnValue‖²`.
* Pairing the Dirichlet values with the independently derived Fold normal
  current gives the corrected signed Green boundary.

They must not be identified.  At a centered native-Xi zero the return role
closes and the Fold normal current vanishes, so the corrected Green boundary
is zero.  The Dirichlet value remains the nonzero collar mode, hence the raw
incidence Gram energy is strictly positive.

This is a constructive acceptance test, not a no-go theorem for the physical
route.  It proves that the remaining positive bulk must be obtained from a
genuine interior current equation / positive Dirichlet-to-Neumann relation.
The boundary incidence Gram by itself is the wrong bulk term.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalDirichletGramAudit

open scoped RealInnerProductSpace
open NativeCanonicalEulerColouredGreenSelectionBoundary
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPScaleCollarGreenFactorization
open NativeEulerMellinCrossCarrierFactorization

noncomputable section

/-- Raw positive incidence energy of the canonical Dirichlet role current. -/
def carrierPhysicalRoleDirichletIncidenceEnergy
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  physicalRoleScaleIncidenceEnergy
    (carrierPhysicalRoleDirichletCurrent carrier)

/-- The raw Gram energy sees only the difference of the two Dirichlet values. -/
theorem carrierPhysicalRoleDirichletIncidenceEnergy_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalRoleDirichletIncidenceEnergy carrier =
      2 * ‖(carrierFoldScaleCollarBoundaryPort carrier).value -
        (carrierBoundaryReturnPort carrier).value‖ ^ 2 := by
  rw [carrierPhysicalRoleDirichletIncidenceEnergy,
    physicalRoleScaleIncidenceEnergy_eq]
  rfl

/-- At a native-Xi zero the return value closes, leaving the transported
collar as the complete Dirichlet incidence datum. -/
theorem carrierPhysicalRoleDirichletIncidenceEnergy_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleDirichletIncidenceEnergy carrier =
      2 * ‖carrierScaleCollarVisibleMode carrier‖ ^ 2 := by
  obtain ⟨hvalue, _hnormal⟩ :=
    carrierBoundaryReturnPort_closed_of_nativeXiEEP_eq_zero carrier hzero
  rw [carrierPhysicalRoleDirichletIncidenceEnergy_eq, hvalue, sub_zero]
  rfl

/-- On the centered line the transported collar value is the collar itself. -/
theorem carrierScaleCollarVisibleMode_eq_collar_of_centered
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hcenter : sigma = (1 / 2 : ℝ)) :
    carrierScaleCollarVisibleMode carrier = carrierCollarMode carrier := by
  unfold carrierScaleCollarVisibleMode scalarScaleCollarVisible
  rw [carrierHierarchyMultiplier_eq,
    (hierarchyMultiplier_eq_one_iff_centered (sigma, tau)).2 hcenter]
  simp

/-- At a centered native-Xi zero the raw physical Dirichlet Gram energy is
strictly positive because the canonical collar mode is nonzero. -/
theorem carrierPhysicalRoleDirichletIncidenceEnergy_pos_of_zero_of_centered
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0)
    (hcenter : sigma = (1 / 2 : ℝ)) :
    0 < carrierPhysicalRoleDirichletIncidenceEnergy carrier := by
  rw [carrierPhysicalRoleDirichletIncidenceEnergy_of_nativeXiEEP_eq_zero
    carrier hzero,
    carrierScaleCollarVisibleMode_eq_collar_of_centered carrier hcenter]
  have hcollar : carrierCollarMode carrier ≠ 0 :=
    carrierCollarMode_ne_zero_of_nativeXiEEP_eq_zero carrier hzero
  have hnorm : 0 < ‖carrierCollarMode carrier‖ :=
    norm_pos_iff.mpr hcollar
  positivity

/-- The corrected physical Green boundary is zero at the same centered zero. -/
theorem carrierPhysicalRoleScaleIncidenceGreenPairing_eq_zero_of_zero_of_centered
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0)
    (hcenter : sigma = (1 / 2 : ℝ)) :
    carrierPhysicalRoleScaleIncidenceGreenPairing carrier = 0 := by
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    carrier hzero]
  rw [correctedBoundaryScaleFluxMismatch_eq,
    carrierBoundaryReturnMode_eq_zero_of_nativeXiEEP_eq_zero carrier hzero]
  rw [(hierarchyMultiplier_eq_one_iff_centered (sigma, tau)).2 hcenter]
  norm_num

/-- Therefore the positive Dirichlet incidence Gram cannot be substituted for
the corrected Green--Stokes boundary, even at the desired centered zeros. -/
theorem dirichletIncidenceEnergy_ne_greenPairing_of_zero_of_centered
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0)
    (hcenter : sigma = (1 / 2 : ℝ)) :
    carrierPhysicalRoleDirichletIncidenceEnergy carrier ≠
      carrierPhysicalRoleScaleIncidenceGreenPairing carrier := by
  have hpositive :=
    carrierPhysicalRoleDirichletIncidenceEnergy_pos_of_zero_of_centered
      carrier hzero hcenter
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_zero_of_zero_of_centered
    carrier hzero hcenter]
  exact ne_of_gt hpositive

end

end NativeCanonicalEulerQECCPhysicalDirichletGramAudit
end AnalyticEEP
end HatHull
end EEPRH
