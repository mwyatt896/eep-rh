import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedInterRoleCandidate
import EEPRH.AnalyticEEP.NativeEulerMellinCrossCarrierFactorization

/-!
# A balanced authenticated boundary-controlled CAP occurrence current

The first authenticated source correction placed a role coefficient on one
legal child occurrence.  Its occurrence variance stayed strictly positive at
a centered closed Euler boundary, so it cannot be the final Green current.

This file implements the next forced construction.  A nonlinear Euler
boundary coefficient is routed through a signed pair of actual child slots.
The two signs have zero conditional expectation.  Consequently this current
is a genuine occurrence-detail state, and it vanishes whenever the Euler
boundary closes.  No norm deficit, square root, critical-line predicate, or
RH premise enters the constructor.

This proves the required *vanishing geometry* of a viable correction.  The
remaining arithmetic test is whether the positive energy of this concrete
signed current equals the independently derived source-facing Green residual.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAuthenticatedBalancedBoundary

open scoped BigOperators RealInnerProductSpace
open MetaTile
open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPSourceFacingColligation
open NativeEulerCAPTileFirst
open NativeEulerMellinCrossCarrierFactorization
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane
open NativeXiHatOperator

noncomputable section

/-! ## A signed pair on genuine child slots -/

/-- The elementary zero-mean signed child pattern.  Parents with at least two
children receive `+1` on slot zero and `-1` on slot one.  The one-child `T`
parent has no detail direction and therefore receives zero. -/
def authenticatedBalancedChildSign
    (parent : MetaTile) (slot : ChildSlot parent) : ℝ :=
  if Fintype.card (ChildSlot parent) = 1 then
    0
  else if slot.1 = 0 then
    1
  else if slot.1 = 1 then
    -1
  else
    0

/-- The signed child pattern has zero sum on every published parent. -/
theorem sum_authenticatedBalancedChildSign
    (parent : MetaTile) :
    ∑ slot : ChildSlot parent,
      authenticatedBalancedChildSign parent slot = 0 := by
  cases parent <;>
    norm_num [authenticatedBalancedChildSign,
      ChildSlot, substitutionWord, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ]

/-- Reciprocal-square-root weighting does not disturb the cancellation,
because every child of a fixed parent carries the same weight. -/
theorem sum_weighted_authenticatedBalancedChildSign
    (parent : MetaTile) :
    ∑ slot : ChildSlot parent,
      authenticatedOccurrenceWeight ⟨parent, slot⟩ *
        authenticatedBalancedChildSign parent slot = 0 := by
  simp only [authenticatedOccurrenceWeight]
  have hzero := congrArg
    (fun value : ℝ =>
      √(Fintype.card (ChildSlot parent) : ℝ)⁻¹ * value)
    (sum_authenticatedBalancedChildSign parent)
  simpa only [Finset.mul_sum, mul_zero] using hzero

/-- The positive coefficient embedding is a pointed linear coordinate
realization. -/
@[simp]
theorem xiPhasePositiveEmbedding_zero :
    xiPhasePositiveEmbedding (0 : AP.XiCoeff PhaseScalar) = 0 := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [xiPhasePositiveEmbedding, xiPhaseIntegralCoordinates]

/-- Route the nonlinear boundary role through a signed pair in every visible
Euler role and every genuine CAP parent.  The coefficient comes from the
actual boundary face current, so all five occurrence roles are coupled to the
same Fold-generated boundary rather than supplied independently. -/
def authenticatedBalancedBoundarySeed
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerOccurrenceHilbert :=
  WithLp.toLp 2 fun index =>
    authenticatedBalancedChildSign index.2.1 index.2.2 •
      xiPhasePositiveEmbedding
        (cells boundaryCell
          (CAPAPFaceSubstitution.metaTileFace index.2.1))

/-- The signed boundary seed is invisible to authenticated coarsening. -/
@[simp]
theorem authenticatedOccurrenceP_balancedBoundarySeed
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceP
        (authenticatedBalancedBoundarySeed cells) = 0 := by
  rw [authenticatedOccurrenceP_eq_explicit]
  apply PiLp.ext
  intro index
  change
    (∑ slot : ChildSlot index.2,
      authenticatedOccurrenceWeight ⟨index.2, slot⟩ •
        (authenticatedBalancedChildSign index.2 slot •
          xiPhasePositiveEmbedding
            (cells boundaryCell
              (CAPAPFaceSubstitution.metaTileFace index.2)))) = 0
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  rw [sum_weighted_authenticatedBalancedChildSign]
  simp

/-- Hence the seed is already entirely in the genuine occurrence-detail
channel. -/
@[simp]
theorem authenticatedOccurrenceDetail_balancedBoundarySeed
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceDetail
        (authenticatedBalancedBoundarySeed cells) =
      authenticatedBalancedBoundarySeed cells := by
  unfold authenticatedOccurrenceDetail
    authenticatedOccurrenceVisibleProjection
  rw [ContinuousLinearMap.comp_apply,
    authenticatedOccurrenceP_balancedBoundarySeed]
  simp

/-- If the Fold boundary face is zero, the balanced current is identically
zero.  This is the exact centered-closure behavior missing from the
first-child candidate. -/
theorem authenticatedBalancedBoundarySeed_eq_zero
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar)
    (hboundary : cells boundaryCell = 0) :
    authenticatedBalancedBoundarySeed cells = 0 := by
  apply PiLp.ext
  intro index
  simp [authenticatedBalancedBoundarySeed, hboundary]

/-! ## Exact energy and visible readout -/

/-- The balanced boundary current's positive occurrence energy. -/
def authenticatedBalancedBoundaryEnergy
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) : ℝ :=
  ∑ kind : EulerCAPCellKind, ∑ parent : MetaTile,
    ∑ slot : ChildSlot parent,
      authenticatedBalancedChildSign parent slot ^ 2 *
        ‖xiPhasePositiveEmbedding
          (cells boundaryCell
            (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2

set_option maxHeartbeats 1000000 in
/-- The abstract norm is exactly the finite sum over authenticated signed
occurrences. -/
theorem norm_authenticatedBalancedBoundarySeed_sq
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedBalancedBoundarySeed cells‖ ^ 2 =
      authenticatedBalancedBoundaryEnergy cells := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold authenticatedBalancedBoundaryEnergy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro kind _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro parent _
  apply Finset.sum_congr rfl
  intro slot _
  change
    ‖authenticatedBalancedChildSign parent slot •
        xiPhasePositiveEmbedding
          (cells boundaryCell
            (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  rw [sq_abs]

/-- The balanced energy is nonnegative without any arithmetic admission
premise. -/
theorem authenticatedBalancedBoundaryEnergy_nonnegative
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    0 ≤ authenticatedBalancedBoundaryEnergy cells := by
  rw [← norm_authenticatedBalancedBoundarySeed_sq]
  positivity

/-- Number of signed detail slots used by each parent: the three branching
parents contribute a `(+,-)` pair and the one-child `T` parent contributes
none. -/
def authenticatedBalancedParentMultiplicity : MetaTile → ℝ
  | H => 2
  | T => 0
  | P => 2
  | F => 2

/-- Exact squared-sign count on every authenticated parent. -/
theorem sum_sq_authenticatedBalancedChildSign
    (parent : MetaTile) :
    ∑ slot : ChildSlot parent,
      authenticatedBalancedChildSign parent slot ^ 2 =
        authenticatedBalancedParentMultiplicity parent := by
  cases parent <;>
    norm_num [authenticatedBalancedChildSign,
      authenticatedBalancedParentMultiplicity,
      ChildSlot, substitutionWord, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ]

/-- Closed formula for the balanced energy.  There are five Euler role
copies, and each branching parent contributes exactly two squared signed
occurrences. -/
theorem authenticatedBalancedBoundaryEnergy_eq_parent_sum
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedBalancedBoundaryEnergy cells =
      5 * ∑ parent : MetaTile,
        authenticatedBalancedParentMultiplicity parent *
          ‖xiPhasePositiveEmbedding
            (cells boundaryCell
              (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2 := by
  unfold authenticatedBalancedBoundaryEnergy
  rw [Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro parent _
  rw [← Finset.sum_mul]
  rw [sum_sq_authenticatedBalancedChildSign]

/-- Add the balanced boundary detail to any legal visible occurrence lift. -/
def authenticatedBalancedBoundaryCandidate
    (target : AuthenticatedEulerParentHilbert)
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceW target +
    authenticatedBalancedBoundarySeed cells

/-- Coarsening sees exactly the requested visible target. -/
@[simp]
theorem authenticatedBalancedBoundaryCandidate_coarsening
    (target : AuthenticatedEulerParentHilbert)
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceP
        (authenticatedBalancedBoundaryCandidate target cells) = target := by
  unfold authenticatedBalancedBoundaryCandidate
  rw [map_add, authenticatedOccurrenceP_W,
    authenticatedOccurrenceP_balancedBoundarySeed, add_zero]

/-- The candidate has an exact positive visible-plus-boundary-detail ledger. -/
theorem authenticatedBalancedBoundaryCandidate_energy
    (target : AuthenticatedEulerParentHilbert)
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedBalancedBoundaryCandidate target cells‖ ^ 2 =
      ‖target‖ ^ 2 + authenticatedBalancedBoundaryEnergy cells := by
  unfold authenticatedBalancedBoundaryCandidate
  rw [← norm_authenticatedBalancedBoundarySeed_sq]
  simpa only [authenticatedOccurrenceDetail_balancedBoundarySeed] using
    authenticatedOccurrence_W_add_detail_energy target
      (authenticatedBalancedBoundarySeed cells)

/-! ## The actual finite Euler specialization -/

/-- A zero nonlinear Euler boundary remains zero in both reciprocal channels
at every finite CAP refinement depth. -/
theorem finiteEulerCAPJunctionReciprocalAt_boundary_eq_zero
    {cutoff depth : ℕ} {s : ℂ}
    (hzero : junctionBoundarySource cutoff s = 0) :
    finiteEulerCAPJunctionReciprocalAt cutoff s depth boundaryCell = 0 := by
  induction depth with
  | zero =>
      funext channel
      fin_cases channel <;>
        simp [finiteEulerCAPJunctionReciprocalAt,
          finiteEulerCAPJunctionSource, boundaryCell, hzero]
  | succ depth ih =>
      rw [finiteEulerCAPJunctionReciprocalAt,
        Function.iterate_succ_apply']
      change
        refineReciprocalCAPAmplitude
            (finiteEulerCAPJunctionReciprocalAt
              cutoff s depth boundaryCell) = 0
      rw [ih]
      funext channel
      fin_cases channel <;> simp [refineReciprocalCAPAmplitude]

/-- Therefore the actual boundary face current itself vanishes at every
depth, rather than merely having zero scalar readout. -/
theorem finiteEulerCAPJunctionFaceCellAt_boundary_eq_zero
    {cutoff depth : ℕ} {s : ℂ}
    (hzero : junctionBoundarySource cutoff s = 0) :
    finiteEulerCAPJunctionFaceCellAt cutoff s depth boundaryCell = 0 := by
  change
    closedFaceCurrent
        ((reciprocalToClosedCAPCoordinates
          (finiteEulerCAPJunctionReciprocalAt
            cutoff s depth boundaryCell)) 0)
        ((reciprocalToClosedCAPCoordinates
          (finiteEulerCAPJunctionReciprocalAt
            cutoff s depth boundaryCell)) 1) = 0
  rw [finiteEulerCAPJunctionReciprocalAt_boundary_eq_zero hzero]
  funext face
  fin_cases face <;>
    simp [reciprocalToClosedCAPCoordinates,
      closedFaceCurrent, closedCycleOneOver, closedCycleTwoOver,
      phaseCAPCoefficient, AP.xi]

/-- The genuine finite Fold source produces the balanced signed occurrence
detail. -/
def finiteEulerAuthenticatedBalancedBoundarySeed
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedBalancedBoundarySeed
    (finiteEulerAuthenticatedSourceCells cutoff point depth)

/-- The balanced finite detail is invisible to authenticated coarsening. -/
@[simp]
theorem finiteEulerAuthenticatedBalancedBoundarySeed_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    authenticatedOccurrenceP
        (finiteEulerAuthenticatedBalancedBoundarySeed
          cutoff point depth) = 0 := by
  exact authenticatedOccurrenceP_balancedBoundarySeed _

/-- At a closed Euler boundary the complete balanced signed occurrence
current vanishes at every finite CAP depth. -/
theorem finiteEulerAuthenticatedBalancedBoundarySeed_eq_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    finiteEulerAuthenticatedBalancedBoundarySeed
        cutoff point depth = 0 := by
  apply authenticatedBalancedBoundarySeed_eq_zero
  exact finiteEulerCAPJunctionFaceCellAt_boundary_eq_zero hzero

/-- The finite balanced candidate has the requested weighted visible
Euler--Mellin parent and the signed boundary detail. -/
def finiteEulerAuthenticatedBalancedBoundaryCandidate
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedBalancedBoundaryCandidate
    (finiteEulerAuthenticatedWeightedParentState cutoff point depth)
    (finiteEulerAuthenticatedSourceCells cutoff point depth)

@[simp]
theorem finiteEulerAuthenticatedBalancedBoundaryCandidate_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    authenticatedOccurrenceP
        (finiteEulerAuthenticatedBalancedBoundaryCandidate
          cutoff point depth) =
      finiteEulerAuthenticatedWeightedParentState
        cutoff point depth := by
  exact authenticatedBalancedBoundaryCandidate_coarsening _ _

/-- The remaining Green comparison for the balanced candidate. -/
def AuthenticatedBalancedBoundaryGreenEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : Prop :=
  authenticatedBalancedBoundaryEnergy
      (finiteEulerAuthenticatedSourceCells cutoff point depth) =
    ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 -
      ‖finiteEulerAuthenticatedWeightedParentState cutoff point depth‖ ^ 2 -
      signedGreenFlux (canonicalEulerSourcePort cutoff point)

set_option maxHeartbeats 1000000 in
/-- Unlike the first-child route, the balanced signed route satisfies its
finite Green comparison automatically at a centered closed boundary.  This
is a compatibility theorem, not yet a derivation that every closed boundary
is centered. -/
theorem balancedBoundaryGreenMatch_of_centered_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    AuthenticatedBalancedBoundaryGreenEnergyMatch
      cutoff point depth := by
  have hcells :
      finiteEulerAuthenticatedSourceCells cutoff point depth boundaryCell =
        0 :=
    finiteEulerCAPJunctionFaceCellAt_boundary_eq_zero hzero
  have hseed :
      authenticatedBalancedBoundarySeed
          (finiteEulerAuthenticatedSourceCells cutoff point depth) = 0 :=
    authenticatedBalancedBoundarySeed_eq_zero _ hcells
  have henergy :
      authenticatedBalancedBoundaryEnergy
          (finiteEulerAuthenticatedSourceCells cutoff point depth) = 0 := by
    rw [← norm_authenticatedBalancedBoundarySeed_sq, hseed]
    norm_num
  have hflux :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
    rw [signedGreenFlux_canonicalEulerSourcePort, hzero]
    simp [traceMode, spectralHatMultiplicationOperator_zero]
  have hmultiplier : hierarchyMultiplier point = 1 := by
    simp [hierarchyMultiplier, hcenter]
  unfold AuthenticatedBalancedBoundaryGreenEnergyMatch
  rw [henergy, hflux, sub_zero]
  unfold finiteEulerAuthenticatedWeightedParentState
  rw [hmultiplier, one_smul, sub_self]

set_option maxHeartbeats 1000000 in
/-- Conversely, at a closed boundary and on a nonzero parent state, the
balanced candidate can satisfy the independently defined source-Green ledger
only on the center line.  Thus the remaining magnitude identity is exactly
the RH-strength arithmetic admission statement; it is not hidden in the
signed-pair constructor. -/
theorem centered_of_balancedBoundaryGreenMatch_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hmatch : AuthenticatedBalancedBoundaryGreenEnergyMatch
      cutoff point depth) :
    point.1 = (1 / 2 : ℝ) := by
  have hcells :
      finiteEulerAuthenticatedSourceCells cutoff point depth boundaryCell =
        0 :=
    finiteEulerCAPJunctionFaceCellAt_boundary_eq_zero hzero
  have hseed :
      authenticatedBalancedBoundarySeed
          (finiteEulerAuthenticatedSourceCells cutoff point depth) = 0 :=
    authenticatedBalancedBoundarySeed_eq_zero _ hcells
  have henergy :
      authenticatedBalancedBoundaryEnergy
          (finiteEulerAuthenticatedSourceCells cutoff point depth) = 0 := by
    rw [← norm_authenticatedBalancedBoundarySeed_sq, hseed]
    norm_num
  have hflux :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
    rw [signedGreenFlux_canonicalEulerSourcePort, hzero]
    simp [traceMode, spectralHatMultiplicationOperator_zero]
  unfold AuthenticatedBalancedBoundaryGreenEnergyMatch at hmatch
  rw [henergy, hflux, sub_zero] at hmatch
  unfold finiteEulerAuthenticatedWeightedParentState at hmatch
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point), mul_pow] at hmatch
  have hparentNorm :
      0 < ‖finiteEulerAuthenticatedParentState
        cutoff point depth‖ := norm_pos_iff.mpr hparent
  have hmultiplier : hierarchyMultiplier point = 1 := by
    have hpositive := hierarchyMultiplier_pos point
    have hfactor :
        (1 - hierarchyMultiplier point ^ 2) *
            ‖finiteEulerAuthenticatedParentState
              cutoff point depth‖ ^ 2 = 0 := by
      calc
        _ = ‖finiteEulerAuthenticatedParentState
                cutoff point depth‖ ^ 2 -
              hierarchyMultiplier point ^ 2 *
                ‖finiteEulerAuthenticatedParentState
                  cutoff point depth‖ ^ 2 := by ring
        _ = 0 := hmatch.symm
    have hnormsq :
        ‖finiteEulerAuthenticatedParentState
          cutoff point depth‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt hparentNorm)
    have hsq : 1 - hierarchyMultiplier point ^ 2 = 0 :=
      (mul_eq_zero.mp hfactor).resolve_right hnormsq
    nlinarith
  exact (hierarchyMultiplier_eq_one_iff_centered point).mp hmultiplier

/-- On a nonzero closed finite Euler state, the concrete balanced Green
comparison is equivalent to the center-line equation. -/
theorem balancedBoundaryGreenMatch_iff_centered_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    AuthenticatedBalancedBoundaryGreenEnergyMatch cutoff point depth ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · exact centered_of_balancedBoundaryGreenMatch_of_boundary_zero
      hparent hzero
  · intro hcenter
    exact balancedBoundaryGreenMatch_of_centered_boundary_zero
      hcenter hzero

end

end NativeEulerCAPAuthenticatedBalancedBoundary
end AnalyticEEP
end HatHull
end EEPRH
