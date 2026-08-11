import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalCorrectedThetaFirewall

/-!
# Local normal form of the corrected physical theta-dominance boundary

The corrected physical hierarchy has now been constructed on one
tile-native carrier.  This file computes the two terms in its finite
Dirichlet-to-Neumann balance.  The computation is an acceptance firewall for
any proposed positive operator:

* the retained root trace is linear in `1 - m`;
* the positive hierarchy bulk is quadratic in `1 - m`; and
* at a completed-Xi zero their dominance is equivalent to `m ≤ 1`.

Thus an older positive energy cannot be substituted merely because it is
nonnegative.  It must be proved to be the Dirichlet energy of this corrected
same-current theta collar and its boundary response must be the retained
root trace below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalThetaDominanceBoundary

open scoped RealInnerProductSpace
open NativeCanonicalEulerColouredGreenSelectionBoundary
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPScaleCollarGreenFactorization

noncomputable section

/-- The positive one-collar hierarchy bulk is the squared norm of the
Fold-derived finite-difference detail. -/
theorem carrierPhysicalHierarchyPositiveBulk_eq_detail
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalHierarchyPositiveBulk carrier =
      2 * ‖carrierScaleFiniteDifferenceBoundaryMode carrier‖ ^ 2 := by
  unfold carrierPhysicalHierarchyPositiveBulk
    physicalHierarchyDirichletEnergy
  simp only [Finset.sum_range_one, zero_add]
  have hdifferential :
      physicalHierarchyDifferential
          (carrierPhysicalHierarchyPotential carrier) 0 =
        -physicalHierarchyInwardDifferential
          (carrierPhysicalHierarchyPotential carrier) 0 := by
    simp [physicalHierarchyDifferential,
      physicalHierarchyInwardDifferential]
  rw [hdifferential, norm_neg,
    carrierPhysicalHierarchyInwardDifferential_zero]

/-- Exact scalar normal form of the positive one-collar hierarchy bulk. -/
theorem carrierPhysicalHierarchyPositiveBulk_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalHierarchyPositiveBulk carrier =
      2 * (1 - hierarchyMultiplier (sigma, tau)) ^ 2 *
        ‖carrierCollarMode carrier‖ ^ 2 := by
  rw [carrierPhysicalHierarchyPositiveBulk_eq_detail,
    carrierScaleFiniteDifferenceBoundaryMode_eq_detail]
  unfold carrierScaleCollarDetailMode scalarScaleCollarDetail
  rw [carrierHierarchyMultiplier_eq]
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |1 - hierarchyMultiplier (sigma, tau)| ^ 2 =
      (1 - hierarchyMultiplier (sigma, tau)) ^ 2 := by
    rw [sq_abs]
  calc
    2 * (|1 - hierarchyMultiplier (sigma, tau)| *
          ‖carrierCollarMode carrier‖) ^ 2 =
        2 * |1 - hierarchyMultiplier (sigma, tau)| ^ 2 *
          ‖carrierCollarMode carrier‖ ^ 2 := by ring
    _ = 2 * (1 - hierarchyMultiplier (sigma, tau)) ^ 2 *
          ‖carrierCollarMode carrier‖ ^ 2 := by rw [habs]

/-- Exact scalar normal form of the retained theta-source root trace. -/
theorem carrierPhysicalHierarchyRootSourceTrace_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalHierarchyRootSourceTrace carrier =
      2 * (1 - hierarchyMultiplier (sigma, tau)) *
        ‖carrierCollarMode carrier‖ ^ 2 := by
  have hbalance :=
    carrierScaleFlux_add_positiveBulk_eq_rootSourceTrace carrier
  rw [signedGreenFlux_carrierFoldScaleCollarBoundaryPort,
    carrierPhysicalHierarchyPositiveBulk_eq] at hbalance
  linarith

/-- At a native-Xi zero, even bare nonnegativity of the retained root trace
is already passivity of the hierarchy multiplier.  This is the local
Dirichlet-to-Neumann acceptance boundary in its weakest scalar form. -/
theorem rootSourceTrace_nonnegative_iff_multiplier_le_one_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ carrierPhysicalHierarchyRootSourceTrace carrier ↔
      hierarchyMultiplier (sigma, tau) ≤ 1 := by
  rw [carrierPhysicalHierarchyRootSourceTrace_eq]
  have hcollar : carrierCollarMode carrier ≠ 0 :=
    carrierCollarMode_ne_zero_of_nativeXiEEP_eq_zero carrier hzero
  have hnorm : 0 < ‖carrierCollarMode carrier‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcollar)
  constructor
  · intro hnonnegative
    by_contra hnot
    have hmgt : 1 < hierarchyMultiplier (sigma, tau) :=
      lt_of_not_ge hnot
    have hneg :
        2 * (1 - hierarchyMultiplier (sigma, tau)) *
          ‖carrierCollarMode carrier‖ ^ 2 < 0 := by
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hmgt)) hnorm
    exact (not_lt_of_ge hnonnegative) hneg
  · intro hmle
    positivity

/-- Weakest scalar form of the same boundary in the Euler coordinate. -/
theorem rootSourceTrace_nonnegative_iff_sigma_le_half_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ carrierPhysicalHierarchyRootSourceTrace carrier ↔
      sigma ≤ (1 / 2 : ℝ) := by
  rw [rootSourceTrace_nonnegative_iff_multiplier_le_one_at_zero
    carrier hzero]
  exact hierarchyMultiplier_le_one_iff (sigma, tau)

/-- At a native-Xi zero, corrected theta-source dominance is exactly
passivity of the carrier's intrinsic hierarchy multiplier. -/
theorem hasPhysicalThetaSourceDominance_iff_multiplier_le_one_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    HasPhysicalThetaSourceDominance carrier ↔
      hierarchyMultiplier (sigma, tau) ≤ 1 := by
  rw [hasPhysicalThetaSourceDominance_iff_correctedMismatch_nonnegative,
    correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero carrier hzero]
  have hmpos : 0 < hierarchyMultiplier (sigma, tau) :=
    hierarchyMultiplier_pos (sigma, tau)
  have hcollar : carrierCollarMode carrier ≠ 0 :=
    carrierCollarMode_ne_zero_of_nativeXiEEP_eq_zero carrier hzero
  have hnorm : 0 < ‖carrierCollarMode carrier‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcollar)
  constructor
  · intro hnonnegative
    by_contra hnot
    have hmgt : 1 < hierarchyMultiplier (sigma, tau) :=
      lt_of_not_ge hnot
    have hneg :
        2 * hierarchyMultiplier (sigma, tau) *
            (1 - hierarchyMultiplier (sigma, tau)) *
            ‖carrierCollarMode carrier‖ ^ 2 < 0 := by
      have hleft :
          0 < 2 * hierarchyMultiplier (sigma, tau) *
            ‖carrierCollarMode carrier‖ ^ 2 := by positivity
      calc
        _ =
            (2 * hierarchyMultiplier (sigma, tau) *
              ‖carrierCollarMode carrier‖ ^ 2) *
              (1 - hierarchyMultiplier (sigma, tau)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hleft (sub_neg.mpr hmgt)
    exact (not_lt_of_ge hnonnegative) hneg
  · intro hmle
    positivity

/-- The same local boundary, stated in the Euler coordinate. -/
theorem hasPhysicalThetaSourceDominance_iff_sigma_le_half_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    HasPhysicalThetaSourceDominance carrier ↔
      sigma ≤ (1 / 2 : ℝ) := by
  rw [hasPhysicalThetaSourceDominance_iff_multiplier_le_one_at_zero
    carrier hzero]
  exact hierarchyMultiplier_le_one_iff (sigma, tau)

end

end NativeCanonicalEulerQECCPhysicalThetaDominanceBoundary
end AnalyticEEP
end HatHull
end EEPRH
