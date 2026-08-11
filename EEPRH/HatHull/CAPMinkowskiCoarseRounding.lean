import EEPRH.HatHull.CAPMinkowskiShiftDensity

/-!
# Uniform coarse rounding in the CAP Minkowski lattice

The published CAP Minkowski columns form a real basis of `ℝ⁴`.  Taking the
coordinatewise integer floor in that basis assigns every purely physical
point `(x,0)` a genuine CAP lattice point.  The residual lies in the
fundamental parallelepiped and therefore has one uniform norm bound.

This is the coarse half of the standard relative-density argument for a
cut-and-project set.  A later finite internal correction must move the
bounded star coordinate into the interior of the exact CAP window.  This
file does not assume that interior certificate and does not claim relative
density by itself.
-/

namespace EEPRH
namespace HatHull
namespace CAPMinkowskiCoarseRounding

open scoped BigOperators
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPMinkowskiTorus
open CAPMinkowskiTopologicalLattice
open CAPMinkowskiShiftDensity

noncomputable section

/-- Uniform radius of the published Minkowski fundamental parallelepiped. -/
def capMinkowskiFundamentalRadius : ℝ :=
  ∑ index : Fin 4, ‖publishedMinkowskiRealBasis index‖

/-- Embed a physical point with zero internal coordinate. -/
def zeroInternalPhysicalLift
    (point : CAPProjectionPlane) :
    CAPMinkowskiSpace :=
  physicalInternalJoin (point, 0)

/--
The canonical coarse lattice representative obtained by flooring the four
coordinates in the published real basis.
-/
def coarseRoundedLatticePoint
    (point : CAPProjectionPlane) :
    capMinkowskiZLattice :=
  ZSpan.floor publishedMinkowskiRealBasis
    (zeroInternalPhysicalLift point)

/-- Published integral coordinates of the coarse lattice representative. -/
def coarseRoundedPublishedCoordinates
    (point : CAPProjectionPlane) :
    CAPPublishedCoordinates :=
  Classical.choose
    ((mem_capMinkowskiZLattice_iff
      (coarseRoundedLatticePoint point :
        CAPMinkowskiSpace)).mp
      (coarseRoundedLatticePoint point).property)

/-- The same coarse representative as an actual CAP coefficient. -/
def coarseRoundedCoefficient
    (point : CAPProjectionPlane) :
    CAPCoeff :=
  publishedCAPCoeff
    (coarseRoundedPublishedCoordinates point)

/-- The coefficient realization is exactly the floored lattice point. -/
theorem capMinkowskiEmbedding_coarseRoundedCoefficient
    (point : CAPProjectionPlane) :
    capMinkowskiEmbedding
        (coarseRoundedCoefficient point) =
      (coarseRoundedLatticePoint point :
        CAPMinkowskiSpace) := by
  have hchosen :=
    Classical.choose_spec
      ((mem_capMinkowskiZLattice_iff
        (coarseRoundedLatticePoint point :
          CAPMinkowskiSpace)).mp
        (coarseRoundedLatticePoint point).property)
  simpa [coarseRoundedCoefficient,
    coarseRoundedPublishedCoordinates,
    publishedMinkowskiMap] using hchosen.symm

/-- The coarse residual is exactly the basis fractional-part map. -/
theorem coarse_rounding_residual_eq_fract
    (point : CAPProjectionPlane) :
    zeroInternalPhysicalLift point -
        (coarseRoundedLatticePoint point :
          CAPMinkowskiSpace) =
      ZSpan.fract publishedMinkowskiRealBasis
        (zeroInternalPhysicalLift point) := by
  rfl

/-- Every coarse residual has the same source-derived norm bound. -/
theorem norm_coarse_rounding_residual_le
    (point : CAPProjectionPlane) :
    ‖zeroInternalPhysicalLift point -
        (coarseRoundedLatticePoint point :
          CAPMinkowskiSpace)‖ ≤
      capMinkowskiFundamentalRadius := by
  rw [coarse_rounding_residual_eq_fract]
  exact
    ZSpan.norm_fract_le
      publishedMinkowskiRealBasis
      (zeroInternalPhysicalLift point)

/-- Physical projection of the lifted point is the original point. -/
@[simp] theorem physicalProjection_zeroInternalPhysicalLift
    (point : CAPProjectionPlane) :
    physicalMinkowskiProjection
        (zeroInternalPhysicalLift point) =
      point := by
  ext <;>
    simp [zeroInternalPhysicalLift,
      physicalInternalJoin,
      physicalMinkowskiProjection]

/-- Internal projection of the lifted point is zero. -/
@[simp] theorem internalProjection_zeroInternalPhysicalLift
    (point : CAPProjectionPlane) :
    internalMinkowskiProjection
        (zeroInternalPhysicalLift point) =
      0 := by
  ext <;>
    simp [zeroInternalPhysicalLift,
      physicalInternalJoin,
      internalMinkowskiProjection]

/-- Each physical coordinate is bounded by the joint Minkowski norm. -/
theorem norm_physicalMinkowskiProjection_le
    (point : CAPMinkowskiSpace) :
    ‖physicalMinkowskiProjection point‖ ≤
      ‖point‖ := by
  rw [Prod.norm_def]
  apply max_le
  · simpa [physicalMinkowskiProjection] using
      norm_le_pi_norm point (0 : Fin 4)
  · simpa [physicalMinkowskiProjection] using
      norm_le_pi_norm point (1 : Fin 4)

/-- Each internal coordinate is bounded by the joint Minkowski norm. -/
theorem norm_internalMinkowskiProjection_le
    (point : CAPMinkowskiSpace) :
    ‖internalMinkowskiProjection point‖ ≤
      ‖point‖ := by
  rw [Prod.norm_def]
  apply max_le
  · simpa [internalMinkowskiProjection] using
      norm_le_pi_norm point (2 : Fin 4)
  · simpa [internalMinkowskiProjection] using
      norm_le_pi_norm point (3 : Fin 4)

/--
The physical coordinate of the coarse lattice representative remains
uniformly close to the requested physical point.
-/
theorem norm_physical_coarse_rounding_error_le
    (point : CAPProjectionPlane) :
    ‖point -
        physicalMinkowskiProjection
          (coarseRoundedLatticePoint point :
            CAPMinkowskiSpace)‖ ≤
      capMinkowskiFundamentalRadius := by
  calc
    ‖point -
        physicalMinkowskiProjection
          (coarseRoundedLatticePoint point :
            CAPMinkowskiSpace)‖ =
        ‖physicalMinkowskiProjection
          (zeroInternalPhysicalLift point -
            (coarseRoundedLatticePoint point :
              CAPMinkowskiSpace))‖ := by
          rw [map_sub,
            physicalProjection_zeroInternalPhysicalLift]
    _ ≤
        ‖zeroInternalPhysicalLift point -
          (coarseRoundedLatticePoint point :
            CAPMinkowskiSpace)‖ :=
      norm_physicalMinkowskiProjection_le _
    _ ≤ capMinkowskiFundamentalRadius :=
      norm_coarse_rounding_residual_le point

/--
The star coordinate of every coarse lattice representative lies in one
uniform closed ball.
-/
theorem norm_internal_coarseRoundedLatticePoint_le
    (point : CAPProjectionPlane) :
    ‖internalMinkowskiProjection
        (coarseRoundedLatticePoint point :
          CAPMinkowskiSpace)‖ ≤
      capMinkowskiFundamentalRadius := by
  have hprojection :=
    norm_internalMinkowskiProjection_le
      (zeroInternalPhysicalLift point -
        (coarseRoundedLatticePoint point :
          CAPMinkowskiSpace))
  rw [map_sub,
    internalProjection_zeroInternalPhysicalLift,
    zero_sub, norm_neg] at hprojection
  exact
    hprojection.trans
      (norm_coarse_rounding_residual_le point)

/-- Coefficient-level form of the uniform physical rounding estimate. -/
theorem norm_physical_coarseRoundedCoefficient_error_le
    (point : CAPProjectionPlane) :
    ‖point -
        capPhysicalProjection
          (coarseRoundedCoefficient point)‖ ≤
      capMinkowskiFundamentalRadius := by
  rw [capPhysicalProjection,
    AddMonoidHom.comp_apply,
    capMinkowskiEmbedding_coarseRoundedCoefficient]
  exact norm_physical_coarse_rounding_error_le point

/-- Coefficient-level form of the uniform star-coordinate estimate. -/
theorem norm_internal_coarseRoundedCoefficient_le
    (point : CAPProjectionPlane) :
    ‖capInternalProjection
        (coarseRoundedCoefficient point)‖ ≤
      capMinkowskiFundamentalRadius := by
  rw [capInternalProjection,
    AddMonoidHom.comp_apply,
    capMinkowskiEmbedding_coarseRoundedCoefficient]
  exact norm_internal_coarseRoundedLatticePoint_le point

end

end CAPMinkowskiCoarseRounding
end HatHull
end EEPRH
