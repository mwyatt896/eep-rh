import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedBalancedBoundary
import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedGreenTelescoping

/-!
# Primitive balanced Euler--CAP Green routing

This file freezes the concrete routing candidate used by the next Green
calculation.  The visible block is the authenticated CAP lift of the
parameter-weighted Euler parent.  The detail block is the signed two-child
boundary current constructed from the *derived* nonlinear Fold boundary.

Thus the route is defined for every finite cutoff, spectral parameter, and
CAP depth before any Xi-zero or critical-line hypothesis is available.  The
file proves its exact coarsening, positive energy splitting, Fold-tangent
provenance, and its equivalence with the scalar one-cell Green comparison.

The last equivalence is deliberately exposed: on a nonzero closed finite
Euler state, the one-cell Green law is equivalent to the center-line
equation.  Hence a future proof of that law for the canonical completed zero
mode must come from the primitive Euler/CAP coefficient calculation, not
from the definition of this carrier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPPrimitiveBalancedGreenRouting

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedBalancedBoundary
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPSourceFacingColligation
open NativeSpectralHatCoupling
open NativeXiHatOperator

noncomputable section

/-! ## The fixed primitive route -/

/-- The primitive signed/chiral Euler--CAP route.  This is the concrete
`Q_{s,n}`: an authenticated lift of the requested visible Mellin parent plus
the zero-mean signed occurrence current of the Fold-derived boundary role. -/
def primitiveBalancedGreenRouting
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerOccurrenceHilbert :=
  finiteEulerAuthenticatedBalancedBoundaryCandidate cutoff point depth

/-- Its visible parent block. -/
def primitiveBalancedGreenVisible
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerParentHilbert :=
  finiteEulerAuthenticatedWeightedParentState cutoff point depth

/-- Its genuine orthogonal occurrence-detail block. -/
def primitiveBalancedGreenDetail
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerOccurrenceHilbert :=
  finiteEulerAuthenticatedBalancedBoundarySeed cutoff point depth

/-- The primitive route has the requested visible coarsening for every
parameter, without a zero or half-plane premise. -/
@[simp]
theorem primitiveBalancedGreenRouting_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    authenticatedOccurrenceP
        (primitiveBalancedGreenRouting cutoff point depth) =
      primitiveBalancedGreenVisible cutoff point depth := by
  exact
    finiteEulerAuthenticatedBalancedBoundaryCandidate_coarsening
      cutoff point depth

/-- The primitive detail lies in the kernel of authenticated coarsening. -/
@[simp]
theorem primitiveBalancedGreenDetail_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    authenticatedOccurrenceP
        (primitiveBalancedGreenDetail cutoff point depth) = 0 := by
  exact
    finiteEulerAuthenticatedBalancedBoundarySeed_coarsening
      cutoff point depth

/-- Exact positive visible-plus-detail energy splitting. -/
theorem primitiveBalancedGreenRouting_energy
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖primitiveBalancedGreenRouting cutoff point depth‖ ^ 2 =
      ‖primitiveBalancedGreenVisible cutoff point depth‖ ^ 2 +
        ‖primitiveBalancedGreenDetail cutoff point depth‖ ^ 2 := by
  unfold primitiveBalancedGreenRouting
    primitiveBalancedGreenVisible primitiveBalancedGreenDetail
  rw [finiteEulerAuthenticatedBalancedBoundaryCandidate]
  simpa only [finiteEulerAuthenticatedBalancedBoundarySeed,
      ← norm_authenticatedBalancedBoundarySeed_sq] using
    authenticatedBalancedBoundaryCandidate_energy
      (finiteEulerAuthenticatedWeightedParentState cutoff point depth)
      (finiteEulerAuthenticatedSourceCells cutoff point depth)

/-! ## Fold-tangent provenance -/

/-- The scalar driving the signed occurrence detail is the boundary output
of the canonical multiplicative Fold tangent, not an independently supplied
residual. -/
theorem primitiveBalancedGreen_boundary_eq_foldTangent
    (cutoff : ℕ) (point : SpectralPoint) :
    (multiplicativeEulerBoundaryTangent cutoff
      (spectralPointComplex point)).boundary =
        junctionBoundarySource cutoff (spectralPointComplex point) := by
  exact multiplicativeEulerBoundaryTangent_boundary
    cutoff (spectralPointComplex point)

/-- Consequently a closed Fold boundary kills the primitive signed detail at
every authenticated CAP depth. -/
theorem primitiveBalancedGreenDetail_eq_zero_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    primitiveBalancedGreenDetail cutoff point depth = 0 := by
  exact
    finiteEulerAuthenticatedBalancedBoundarySeed_eq_zero hzero

/-! ## The exact one-cell statement -/

/-- The signed one-cell Green law for the fixed primitive route.  All terms
are independently defined: input parent, parameter-weighted visible parent,
authenticated occurrence detail, and source-facing Fold-tangent flux. -/
def PrimitiveBalancedOneCellGreenLaw
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : Prop :=
  ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 -
      ‖primitiveBalancedGreenVisible cutoff point depth‖ ^ 2 =
    ‖primitiveBalancedGreenDetail cutoff point depth‖ ^ 2 +
      signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- The exact scalar left after moving every independently constructed term
of the primitive Green ledger to the input side. -/
def primitiveBalancedGreenMismatch
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : ℝ :=
  ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 -
    ‖primitiveBalancedGreenVisible cutoff point depth‖ ^ 2 -
    ‖primitiveBalancedGreenDetail cutoff point depth‖ ^ 2 -
    signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- The one-cell Green law is exactly vanishing of the explicit mismatch. -/
theorem primitiveBalancedOneCellGreenLaw_iff_mismatch_zero
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    PrimitiveBalancedOneCellGreenLaw cutoff point depth ↔
      primitiveBalancedGreenMismatch cutoff point depth = 0 := by
  unfold PrimitiveBalancedOneCellGreenLaw
    primitiveBalancedGreenMismatch
  constructor <;> intro h <;> linarith

/-- At a closed Euler boundary the primitive signed detail and source-facing
flux both disappear.  The complete unmatched coefficient is therefore the
scale multiplier defect `(1 - m_s^2)` times the nonnegative parent energy.
This calculation contains no assumed critical-line statement. -/
theorem primitiveBalancedGreenMismatch_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    primitiveBalancedGreenMismatch cutoff point depth =
      (1 - hierarchyMultiplier point ^ 2) *
        ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 := by
  have hdetail :
      primitiveBalancedGreenDetail cutoff point depth = 0 :=
    primitiveBalancedGreenDetail_eq_zero_of_boundary_zero hzero
  have hflux :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
    rw [signedGreenFlux_canonicalEulerSourcePort, hzero]
    simp [traceMode, spectralHatMultiplicationOperator_zero]
  unfold primitiveBalancedGreenMismatch primitiveBalancedGreenVisible
    finiteEulerAuthenticatedWeightedParentState
  rw [hdetail, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    hflux, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point), mul_pow]
  ring

/-- The operator-style one-cell law is exactly the previously isolated
balanced Green energy comparison. -/
theorem primitiveBalancedOneCellGreenLaw_iff_match
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    PrimitiveBalancedOneCellGreenLaw cutoff point depth ↔
      AuthenticatedBalancedBoundaryGreenEnergyMatch
        cutoff point depth := by
  unfold PrimitiveBalancedOneCellGreenLaw
    AuthenticatedBalancedBoundaryGreenEnergyMatch
    primitiveBalancedGreenVisible primitiveBalancedGreenDetail
  rw [finiteEulerAuthenticatedBalancedBoundarySeed,
    norm_authenticatedBalancedBoundarySeed_sq]
  constructor <;> intro h <;> linarith

/-- At a centered closed boundary the primitive route satisfies the complete
one-cell Green law. -/
theorem primitiveBalancedOneCellGreenLaw_of_centered_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    PrimitiveBalancedOneCellGreenLaw cutoff point depth := by
  rw [primitiveBalancedOneCellGreenLaw_iff_match]
  exact balancedBoundaryGreenMatch_of_centered_boundary_zero
    hcenter hzero

/-- Conversely, for a nonzero parent at a closed boundary, the primitive
one-cell Green law forces the center-line equation. -/
theorem centered_of_primitiveBalancedOneCellGreenLaw_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hgreen : PrimitiveBalancedOneCellGreenLaw
      cutoff point depth) :
    point.1 = (1 / 2 : ℝ) := by
  apply centered_of_balancedBoundaryGreenMatch_of_boundary_zero
    hparent hzero
  exact
    (primitiveBalancedOneCellGreenLaw_iff_match
      cutoff point depth).mp hgreen

/-- Exact verification boundary: at a nonzero closed finite Euler state, the
primitive Green law and the center-line equation are equivalent. -/
theorem primitiveBalancedOneCellGreenLaw_iff_centered_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    PrimitiveBalancedOneCellGreenLaw cutoff point depth ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [primitiveBalancedOneCellGreenLaw_iff_match]
  exact balancedBoundaryGreenMatch_iff_centered_of_boundary_zero
    hparent hzero

end

end NativeEulerCAPPrimitiveBalancedGreenRouting
end AnalyticEEP
end HatHull
end EEPRH
