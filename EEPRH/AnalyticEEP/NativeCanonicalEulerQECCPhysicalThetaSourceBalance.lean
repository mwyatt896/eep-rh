import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes

/-!
# The retained theta-source trace in the physical QECC Green--Stokes law

The finite physical hierarchy Green--Stokes theorem exposes three different
terms which must not be conflated:

* the terminal Fold scale flux;
* the positive Dirichlet energy in the physical hierarchy collar; and
* the trace injected at the root/source end of that collar.

This file packages their exact same-current balance.  It also includes the
oppositely oriented completed-boundary return.  The resulting identity is a
fully constructed finite theorem on the corrected tile-native carrier:

`corrected mismatch + positive bulk = root source - Xi return`.

At a native Xi zero the return term closes, but the root source remains.
Consequently the next theorem really is a theta-source Dirichlet-to-Neumann
estimate; it is not another incidence, tail, or carrier-conversion problem.
No sign, zero location, admission, critical-line law, or RH premise is used
to construct the balance below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalThetaSourceBalance

open scoped RealInnerProductSpace
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeEulerCAPAugmentedSignedGreen

noncomputable section

/-! ## The two independently constructed finite terms -/

/-- Root/source trace retained by summation by parts on the first physical
hierarchy collar. -/
def carrierPhysicalHierarchyRootSourceTrace
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  2 * inner ℝ
    (carrierPhysicalHierarchyPotential carrier 0)
    (physicalHierarchyInwardDifferential
      (carrierPhysicalHierarchyPotential carrier) 0)

/-- Positive physical bulk on the first hierarchy collar, in the signed
boundary convention used by the project. -/
def carrierPhysicalHierarchyPositiveBulk
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  2 * physicalHierarchyDirichletEnergy
    (carrierPhysicalHierarchyPotential carrier) 0

theorem carrierPhysicalHierarchyPositiveBulk_nonnegative
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    0 ≤ carrierPhysicalHierarchyPositiveBulk carrier := by
  unfold carrierPhysicalHierarchyPositiveBulk
  exact mul_nonneg (by norm_num)
    (physicalHierarchyDirichletEnergy_nonnegative _ _)

/-! ## Exact same-current source balance -/

/-- The physical one-cell Green law rewritten so that every term has its
geometric role exposed. -/
theorem carrierScaleFlux_add_positiveBulk_eq_rootSourceTrace
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) +
        carrierPhysicalHierarchyPositiveBulk carrier =
      carrierPhysicalHierarchyRootSourceTrace carrier := by
  rw [carrierPhysicalHierarchy_oneCellGreen]
  unfold carrierPhysicalHierarchyPositiveBulk
    carrierPhysicalHierarchyRootSourceTrace
  ring

/-- Add the oppositely oriented completed-boundary return.  This is the
finite source-aware Green--Stokes identity for the corrected mismatch. -/
theorem correctedMismatch_add_positiveBulk_eq_rootSource_sub_return
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    correctedBoundaryScaleFluxMismatch carrier +
        carrierPhysicalHierarchyPositiveBulk carrier =
      carrierPhysicalHierarchyRootSourceTrace carrier -
        signedGreenFlux (carrierBoundaryReturnPort carrier) := by
  rw [correctedBoundaryScaleFluxMismatch]
  calc
    signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) -
          signedGreenFlux (carrierBoundaryReturnPort carrier) +
          carrierPhysicalHierarchyPositiveBulk carrier =
        (signedGreenFlux (carrierFoldScaleCollarBoundaryPort carrier) +
          carrierPhysicalHierarchyPositiveBulk carrier) -
          signedGreenFlux (carrierBoundaryReturnPort carrier) := by ring
    _ = carrierPhysicalHierarchyRootSourceTrace carrier -
          signedGreenFlux (carrierBoundaryReturnPort carrier) := by
      rw [carrierScaleFlux_add_positiveBulk_eq_rootSourceTrace]

/-- At a native Xi zero, the completed return closes and the physical
role/scale boundary plus its positive bulk is exactly the retained root
source trace. -/
theorem physicalPairing_add_positiveBulk_eq_rootSource_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleScaleIncidenceGreenPairing carrier +
        carrierPhysicalHierarchyPositiveBulk carrier =
      carrierPhysicalHierarchyRootSourceTrace carrier := by
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    carrier hzero]
  rw [correctedMismatch_add_positiveBulk_eq_rootSource_sub_return]
  rw [signedGreenFlux_carrierBoundaryReturnPort_eq_zero_of_nativeXiEEP_eq_zero
    carrier hzero]
  ring

/-! ## The exact remaining positivity gate -/

/-- Root-source dominance is the precise local Dirichlet-to-Neumann estimate
which turns the constructed finite identity into nonnegative physical
boundary flux.  It is named here but not postulated as a field. -/
def HasPhysicalThetaSourceDominance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop :=
  carrierPhysicalHierarchyPositiveBulk carrier ≤
    carrierPhysicalHierarchyRootSourceTrace carrier -
      signedGreenFlux (carrierBoundaryReturnPort carrier)

/-- The dominance estimate is exactly nonnegativity of the corrected
same-current boundary mismatch.  This classification prevents the estimate
from being mistaken for a theorem already supplied by incidence alone. -/
theorem hasPhysicalThetaSourceDominance_iff_correctedMismatch_nonnegative
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasPhysicalThetaSourceDominance carrier ↔
      0 ≤ correctedBoundaryScaleFluxMismatch carrier := by
  unfold HasPhysicalThetaSourceDominance
  have hbalance :=
    correctedMismatch_add_positiveBulk_eq_rootSource_sub_return carrier
  constructor <;> intro h <;> linarith

/-- At a closed native-Xi boundary the same gate is nonnegativity of the
actual QECC physical boundary pairing. -/
theorem hasPhysicalThetaSourceDominance_iff_physicalPairing_nonnegative_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    HasPhysicalThetaSourceDominance carrier ↔
      0 ≤ carrierPhysicalRoleScaleIncidenceGreenPairing carrier := by
  rw [hasPhysicalThetaSourceDominance_iff_correctedMismatch_nonnegative]
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    carrier hzero]

/-! ## Closed finite provenance -/

/-- Everything in the finite source balance is constructed from the same
canonical tile-native carrier and the authenticated QECC hierarchy.  The
record deliberately contains no dominance/sign field. -/
structure QECCPhysicalThetaSourceBalanceCertificate : Prop where
  greenStokes :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (left right : PhysicalHierarchyPotential H) (depth : ℕ),
      physicalHierarchyDirichletPairing left right depth =
        physicalHierarchyExteriorGreen left right depth +
          physicalHierarchyInteriorGreen left right depth
  positiveBulk :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau),
      0 ≤ carrierPhysicalHierarchyPositiveBulk carrier
  finiteBalance :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau),
      correctedBoundaryScaleFluxMismatch carrier +
          carrierPhysicalHierarchyPositiveBulk carrier =
        carrierPhysicalHierarchyRootSourceTrace carrier -
          signedGreenFlux (carrierBoundaryReturnPort carrier)

theorem qecCPhysicalThetaSourceBalanceCertificate :
    QECCPhysicalThetaSourceBalanceCertificate where
  greenStokes := physicalHierarchy_greenStokes
  positiveBulk := carrierPhysicalHierarchyPositiveBulk_nonnegative
  finiteBalance := correctedMismatch_add_positiveBulk_eq_rootSource_sub_return

end

end NativeCanonicalEulerQECCPhysicalThetaSourceBalance
end AnalyticEEP
end HatHull
end EEPRH
