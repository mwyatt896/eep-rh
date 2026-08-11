import EEPRH.AnalyticEEP.NativeEulerCAPOrientedCommonColligationExecution
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedThetaRouter
import EEPRH.HatHull.CAPAPFaceSubstitution

/-!
# Execution of the mixed cross-role/scale incidence gate

The intended mixed-cell repair asks for one authenticated total complex whose
horizontal boundary is the nonlinear Euler Fold and whose vertical boundary
is hierarchy refinement.  This file first constructs the strongest mixed
complex already forced by the current data:

* the lower and upper horizontal faces are arbitrary authenticated five-role
  CAP states;
* the vertical memory face is their literal difference; and
* the total boundary identity is the cellular product rule.

The resulting mapping-cone square is exact and parameter independent.  On the
canonical hierarchy interval its memory current is definitionally the already
constructed primitive reservoir side, so its boundary is the known
collar/exterior trace.

The published AP face substitution is also imported and exposed role by role.
It is a genuine parameter-independent chain map, but its arithmetic-role
extension is diagonal: it never changes the role coordinate.  Consequently
the currently authenticated AP data do not add a second cross-role row beyond
the existing nonlinear Fold.

The final theorem is the finite acceptance result.  At a closed exterior and
with nonzero collar, the canonical mixed product cell closes exactly at the
center line.  Thus the product/mapping-cone construction is valid but is the
old Fold-by-scale prism in exact form; it does not independently derive the
new arithmetic--scale gluing required for an RH proof.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPMixedCrossRoleScaleIncidenceExecution

open scoped BigOperators QuadraticAlgebra
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPPrimitiveReservoirIncidence
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The authenticated product interval -/

/-- Two adjacent hierarchy faces on the existing five-role,
twenty-two-occurrence carrier. -/
structure AuthenticatedMixedScaleInterval where
  lower : ArithmeticScaleFace → PhaseScalar
  upper : ArithmeticScaleFace → PhaseScalar

/-- The vertical memory face is the oriented upper-minus-lower side of the
product interval. -/
def mixedScaleMemoryCurrent
    (interval : AuthenticatedMixedScaleInterval) :
    ArithmeticScaleFace → PhaseScalar :=
  fun face => interval.upper face - interval.lower face

/-- Difference of the two horizontal Fold boundaries. -/
def mixedHorizontalBoundaryDifference
    (cutoff : ℕ) (s : ℂ)
    (interval : AuthenticatedMixedScaleInterval) :
    ArithmeticScaleFoldCell → PhaseScalar :=
  fun cell =>
    arithmeticScaleFoldCoboundary cutoff s interval.upper cell -
      arithmeticScaleFoldCoboundary cutoff s interval.lower cell

/-- Total product-boundary defect.  Vanishing is the mapping-cone
`D_mix² = 0` identity in the present two-degree finite model. -/
def mixedTotalBoundaryDefect
    (cutoff : ℕ) (s : ℂ)
    (interval : AuthenticatedMixedScaleInterval) :
    ArithmeticScaleFoldCell → PhaseScalar :=
  fun cell =>
    arithmeticScaleFoldCoboundary cutoff s
        (mixedScaleMemoryCurrent interval) cell -
      mixedHorizontalBoundaryDifference cutoff s interval cell

/-- Boundary of the vertical memory face equals upper boundary minus lower
boundary, using only linearity of the authenticated Fold incidence. -/
theorem mixedMemory_boundary_eq_horizontalDifference
    (cutoff : ℕ) (s : ℂ)
    (interval : AuthenticatedMixedScaleInterval) :
    arithmeticScaleFoldCoboundary cutoff s
        (mixedScaleMemoryCurrent interval) =
      mixedHorizontalBoundaryDifference cutoff s interval := by
  funext cell
  unfold mixedScaleMemoryCurrent mixedHorizontalBoundaryDifference
  exact congrFun
    (arithmeticScaleFoldCoboundary_sub cutoff s
      interval.upper interval.lower) cell

/-- The total product boundary squares to zero identically.  No spectral
parameter property, zero, norm, or centeredness premise is used. -/
@[simp]
theorem mixedTotalBoundaryDefect_zero
    (cutoff : ℕ) (s : ℂ)
    (interval : AuthenticatedMixedScaleInterval) :
    mixedTotalBoundaryDefect cutoff s interval = 0 := by
  funext cell
  unfold mixedTotalBoundaryDefect
  rw [congrFun
    (mixedMemory_boundary_eq_horizontalDifference cutoff s interval) cell]
  exact sub_self _

/-! ## Canonical hierarchy interval -/

/-- The actual interval tested in the arithmetic--scale construction:
uniform hierarchy motion on the lower face and Fold-graded hierarchy motion
on the upper face. -/
def canonicalMixedScaleInterval
    (cutoff : ℕ) (point : SpectralPoint) :
    AuthenticatedMixedScaleInterval where
  lower := uniformHierarchyFaceState cutoff point
  upper := intrinsicGradedHierarchyFaceState cutoff point

/-- Its memory side is exactly the previously constructed primitive
reservoir current, not a new current selected from a desired defect. -/
@[simp]
theorem canonicalMixedScaleInterval_memory
    (cutoff : ℕ) (point : SpectralPoint) :
    mixedScaleMemoryCurrent
        (canonicalMixedScaleInterval cutoff point) =
      primitiveReservoirSideCurrent cutoff point := by
  rfl

/-- The boundary of the canonical mixed memory face is therefore exactly the
authenticated primitive collar/exterior trace at every occurrence. -/
theorem canonicalMixedScaleInterval_boundaryAt
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (mixedScaleMemoryCurrent
          (canonicalMixedScaleInterval cutoff point)) occurrence =
      primitiveReservoirBoundaryTrace cutoff point := by
  rw [canonicalMixedScaleInterval_memory]
  exact primitiveReservoirSide_boundaryAt cutoff point occurrence

/-- Local closure of the canonical mixed product cell at one authenticated
occurrence. -/
def CanonicalMixedScaleCellClosesAt
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) : Prop :=
  authenticatedCrossRoleBoundaryAt cutoff
      (spectralPointComplex point)
      (mixedScaleMemoryCurrent
        (canonicalMixedScaleInterval cutoff point)) occurrence = 0

/-- Finite gate: with closed Euler exterior and nonzero collar, closing the
currently authenticated mixed product cell is exactly centeredness. -/
theorem canonicalMixedScaleCellClosesAt_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (occurrence : CAPOccurrence)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    CanonicalMixedScaleCellClosesAt cutoff point occurrence ↔
      point.1 = (1 / 2 : ℝ) := by
  unfold CanonicalMixedScaleCellClosesAt
  rw [canonicalMixedScaleInterval_boundaryAt]
  exact primitiveReservoirBoundaryTrace_eq_zero_iff_centered
    hboundary hcollar

/-! ## The AP chain map and its arithmetic-role locality -/

/-- Arithmetic roles carried over the exact AP face complex. -/
abbrev RoleIndexedAPFace := CrossRoleScalePort × AP.Face

/-- Arithmetic roles carried over the exact AP edge complex. -/
abbrev RoleIndexedAPEdge := CrossRoleScalePort × AP.Edge

/-- Apply the published AP face boundary without changing the arithmetic
role.  This is the canonical role-indexed extension of the available
geometric incidence. -/
def roleIndexedAPFaceBoundary
    (state : RoleIndexedAPFace → AP.XiCoeff ℤ) :
    RoleIndexedAPEdge → AP.XiCoeff ℤ :=
  fun output =>
    ∑ face : AP.Face,
      AP.boundary2 output.2 face * state (output.1, face)

/-- Refine AP faces by the occurrence-derived face substitution, again
without changing the arithmetic role. -/
def roleIndexedAPFaceSubstitution
    (state : RoleIndexedAPFace → AP.XiCoeff ℤ) :
    RoleIndexedAPFace → AP.XiCoeff ℤ :=
  fun output =>
    ∑ parent : AP.Face,
      CAPAPFaceSubstitution.faceSubstitution output.2 parent *
        state (output.1, parent)

/-- Refine AP edges by the published edge substitution, without changing
the arithmetic role. -/
def roleIndexedAPEdgeSubstitution
    (state : RoleIndexedAPEdge → AP.XiCoeff ℤ) :
    RoleIndexedAPEdge → AP.XiCoeff ℤ :=
  fun output =>
    ∑ edge : AP.Edge,
      AP.substitution1 output.2 edge * state (output.1, edge)

/-- The occurrence-derived AP substitution is a chain map independently in
every arithmetic role. -/
theorem roleIndexedAPSubstitution_chainMap
    (state : RoleIndexedAPFace → AP.XiCoeff ℤ) :
    roleIndexedAPFaceBoundary
        (roleIndexedAPFaceSubstitution state) =
      roleIndexedAPEdgeSubstitution
        (roleIndexedAPFaceBoundary state) := by
  funext output
  rcases output with ⟨role, edge⟩
  unfold roleIndexedAPFaceBoundary
    roleIndexedAPFaceSubstitution roleIndexedAPEdgeSubstitution
  have hmatrix := CAPAPFaceSubstitution.boundary2_faceSubstitution
  have hentry := congrArg
    (fun matrix : Matrix AP.Edge AP.Face (AP.XiCoeff ℤ) =>
      ∑ parent : AP.Face, matrix edge parent * state (role, parent))
    hmatrix
  simp only [Finset.mul_sum]
  calc
    (∑ face : AP.Face, ∑ parent : AP.Face,
        AP.boundary2 edge face *
          (CAPAPFaceSubstitution.faceSubstitution face parent *
            state (role, parent))) =
        ∑ parent : AP.Face, ∑ face : AP.Face,
          AP.boundary2 edge face *
            (CAPAPFaceSubstitution.faceSubstitution face parent *
              state (role, parent)) := Finset.sum_comm
    _ = ∑ parent : AP.Face, ∑ edge' : AP.Edge,
          AP.substitution1 edge edge' *
            (AP.boundary2 edge' parent * state (role, parent)) := by
        simpa only [Matrix.mul_apply, Finset.sum_mul, mul_assoc] using hentry
    _ = ∑ edge' : AP.Edge, ∑ parent : AP.Face,
          AP.substitution1 edge edge' *
            (AP.boundary2 edge' parent * state (role, parent)) :=
      Finset.sum_comm

/-- The geometric AP boundary is strictly role-local: changing all other
arithmetic roles cannot affect the selected output role. -/
theorem roleIndexedAPFaceBoundary_roleLocal
    (left right : RoleIndexedAPFace → AP.XiCoeff ℤ)
    (role : CrossRoleScalePort)
    (hagrees : ∀ face : AP.Face,
      left (role, face) = right (role, face)) :
    ∀ edge : AP.Edge,
      roleIndexedAPFaceBoundary left (role, edge) =
        roleIndexedAPFaceBoundary right (role, edge) := by
  intro edge
  unfold roleIndexedAPFaceBoundary
  apply Finset.sum_congr rfl
  intro face _
  rw [hagrees face]

/-- The same locality holds for AP face refinement. -/
theorem roleIndexedAPFaceSubstitution_roleLocal
    (left right : RoleIndexedAPFace → AP.XiCoeff ℤ)
    (role : CrossRoleScalePort)
    (hagrees : ∀ face : AP.Face,
      left (role, face) = right (role, face)) :
    ∀ child : AP.Face,
      roleIndexedAPFaceSubstitution left (role, child) =
        roleIndexedAPFaceSubstitution right (role, child) := by
  intro child
  unfold roleIndexedAPFaceSubstitution
  apply Finset.sum_congr rfl
  intro parent _
  rw [hagrees parent]

/-! ## Bundled finite execution result -/

/-- All currently authenticated mixed-complex data can be assembled and its
total boundary is exact.  Nevertheless its canonical closure remains the
already isolated centeredness condition. -/
theorem mixedCrossRoleScaleIncidenceExecution_boundary
    {cutoff : ℕ} {point : SpectralPoint}
    (occurrence : CAPOccurrence)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    mixedTotalBoundaryDefect cutoff (spectralPointComplex point)
        (canonicalMixedScaleInterval cutoff point) = 0 ∧
      (CanonicalMixedScaleCellClosesAt cutoff point occurrence ↔
        point.1 = (1 / 2 : ℝ)) :=
  ⟨mixedTotalBoundaryDefect_zero cutoff
      (spectralPointComplex point)
      (canonicalMixedScaleInterval cutoff point),
    canonicalMixedScaleCellClosesAt_iff_centered
      occurrence hboundary hcollar⟩

end

end NativeEulerCAPMixedCrossRoleScaleIncidenceExecution
end AnalyticEEP
end HatHull
end EEPRH
