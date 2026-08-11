import EEPRH.HatHull.CAPModelSetInclusion
import EEPRH.HatHull.CAPWindowContactScaffold

/-!
# Local finiteness of the total-window CAP model set

The physical projection of the CAP coefficient module is dense, so physical
boundedness alone cannot give finiteness.  Selection by the compact internal
window supplies the missing internal bound.  The joint physical/internal
bound then meets the genuine rank-four Minkowski lattice in only finitely
many coefficients.

This proves local finiteness of the model set defined from the abstract total
window.  It does not prove relative density, model-set equality with the
source support, natural-density existence, or construction of a physical
tiling hull.
-/

namespace EEPRH
namespace HatHull
namespace CAPModelSetLocalFiniteness

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPTotalInternalWindow
open CAPWindowContactScaffold
open CAPModelSetInclusion

noncomputable section

/-- Coefficients selected by the total window and one physical closed ball. -/
def capModelCoefficientsInClosedBall
    (center : CAPProjectionPlane)
    (radius : ℝ) :
    Set CAPCoeff :=
  {coefficient |
    capInternalProjection coefficient ∈
        capTotalInternalWindow ∧
      capPhysicalProjection coefficient ∈
        Metric.closedBall center radius}

/--
Joint lattice discreteness makes the coefficient selection over every
physical closed ball finite.
-/
theorem finite_capModelCoefficientsInClosedBall
    (center : CAPProjectionPlane)
    (radius : ℝ) :
    (capModelCoefficientsInClosedBall
      center radius).Finite := by
  obtain
      ⟨internalBound, _internalBoundPositive,
        internalBoundProperty⟩ :=
    exists_uniform_capInternalWindows_norm_bound
  have hfinite :
      (JointlyBoundedCAPCoefficients
        (radius + ‖center‖)
        internalBound).Finite :=
    finite_jointlyBoundedCAPCoefficients
      (radius + ‖center‖)
      internalBound
  apply hfinite.subset
  intro coefficient membership
  rcases membership with
    ⟨internalMembership, physicalMembership⟩
  change
    capInternalProjection coefficient ∈
      (capTotalInternalWindow :
        Set CAPProjectionPlane)
    at internalMembership
  rw [mem_capTotalInternalWindow_iff] at internalMembership
  obtain ⟨component, componentMembership⟩ :=
    internalMembership
  constructor
  · rw [Metric.mem_closedBall] at physicalMembership
    calc
      ‖capPhysicalProjection coefficient‖ =
          dist
            (capPhysicalProjection coefficient) 0 := by
        rw [dist_zero_right]
      _ ≤
          dist
              (capPhysicalProjection coefficient)
              center +
            dist center 0 :=
        dist_triangle _ center 0
      _ ≤ radius + ‖center‖ := by
        rw [dist_zero_right]
        exact add_le_add physicalMembership le_rfl
  · exact
      internalBoundProperty
        component
        (capInternalProjection coefficient)
        componentMembership

/--
The total-window model set has finite intersection with every physical
closed ball.
-/
theorem finite_capTotalWindowModelSet_inter_closedBall
    (center : CAPProjectionPlane)
    (radius : ℝ) :
    (capTotalWindowModelSet ∩
      Metric.closedBall center radius).Finite := by
  have hcoefficientFinite :
      (capModelCoefficientsInClosedBall
        center radius).Finite :=
    finite_capModelCoefficientsInClosedBall
      center radius
  have himageFinite :
      (capPhysicalProjection ''
        capModelCoefficientsInClosedBall
          center radius).Finite :=
    hcoefficientFinite.image capPhysicalProjection
  apply himageFinite.subset
  intro point membership
  rcases membership with
    ⟨modelMembership, ballMembership⟩
  rw [mem_capTotalWindowModelSet_iff] at modelMembership
  obtain
    ⟨coefficient, internalMembership,
      physicalEquation⟩ :=
    modelMembership
  refine
    ⟨coefficient, ?_, physicalEquation⟩
  exact
    ⟨internalMembership,
      physicalEquation ▸ ballMembership⟩

end
end CAPModelSetLocalFiniteness
end HatHull
end EEPRH
