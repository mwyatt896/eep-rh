import EEPRH.HatHull.CAPAPOrientedCellularChains
import EEPRH.AnalyticEEP.NativeCanonicalEulerCorrectedBoundaryScaleFlux

/-!
# Role/scale-coloured AP occurrence chains and the corrected Green defect

The integral AP theorem identifies the middle substituted-`H` word as the
uncoloured backtrack `[-X,+X]`.  Consequently it vanishes in the existing
twenty-seven-generator edge chain.  That theorem is correct, but the
uncoloured chain forgets which occurrence is read as the hierarchy-scale
trace and which occurrence is read as the additive boundary-return trace.

This file retains that distinction as a two-valued local coefficient on the
existing integral edge generators:

* the negative `X` occurrence is coloured `boundaryReturn`;
* the positive `X` occurrence is coloured `scale`.

Forgetting the colour recovers the already-proved uncoloured cancellation.
Keeping the colour and pairing the two occurrences with their independently
constructed signed Green ports gives exactly
`correctedBoundaryScaleFluxMismatch`.  No theorem below declares that
quantity to vanish.

The last section records physical occurrence ownership as a separate
certificate interface.  The abstract coloured chain does not construct an
inhabitant of that interface and therefore does not turn formal colouring
into a placed-collar gluing theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

open scoped RealInnerProductSpace
open CAPAPDirectedWords
open CAPAPOrientedCellularChains
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeSpectralHatCoupling

noncomputable section

/-! ## A two-colour local coefficient on the integral AP edge chain -/

/-- The two logically different traces carried by the middle `X` backtrack. -/
inductive RoleScaleSeamRole where
  | scale
  | boundaryReturn
  deriving DecidableEq, Repr

instance : Fintype RoleScaleSeamRole where
  elems := {.scale, .boundaryReturn}
  complete role := by
    cases role <;> simp

/-- An integral AP edge generator retaining its scale/return role. -/
abbrev RoleScaleColouredEdgeGenerator :=
  OrientedEdgeGenerator × RoleScaleSeamRole

/-- The coloured degree-one carrier has two copies of each of the twenty-seven
uncoloured generators. -/
theorem card_roleScaleColouredEdgeGenerator :
    Fintype.card RoleScaleColouredEdgeGenerator = 54 := by
  native_decide

/-- Integral one-chains with the two-valued role/scale local coefficient. -/
abbrev RoleScaleColouredEdgeChain :=
  RoleScaleColouredEdgeGenerator → ℤ

/-- A directed AP letter together with the role of that occurrence. -/
abbrev RoleScaleColouredDirectedEdgeLetter :=
  APDirectedEdgeLetter × RoleScaleSeamRole

/-- One role-coloured directed letter in the integral edge lattice. -/
def roleScaleColouredLetterChain
    (entry : RoleScaleColouredDirectedEdgeLetter)
    (generator : RoleScaleColouredEdgeGenerator) : ℤ :=
  if (directedLetterGenerator entry.1, entry.2) = generator then
    directedLetterCoefficient entry.1
  else
    0

/-- Abelianized integral chain of a role-coloured directed word. -/
def roleScaleColouredWordChain
    (word : List RoleScaleColouredDirectedEdgeLetter) :
    RoleScaleColouredEdgeChain :=
  fun generator =>
    (word.map fun entry =>
      roleScaleColouredLetterChain entry generator).sum

/-- Forget the local coefficient by adding the two colours over each edge. -/
def forgetRoleScaleColour
    (chain : RoleScaleColouredEdgeChain) :
    OrientedEdgeGenerator → ℤ :=
  fun generator =>
    chain (generator, .scale) +
      chain (generator, .boundaryReturn)

/-- The common uncoloured generator of both middle `X` occurrences. -/
def hMiddleXGenerator : OrientedEdgeGenerator :=
  directedLetterGenerator (positiveLetter 2 0)

/--
The middle substituted-`H` backtrack with its two external roles retained.
The traversal sign remains part of the directed letter; the colour records
which independently constructed Green trace is to be read there.
-/
def hMiddleRoleScaleWord :
    List RoleScaleColouredDirectedEdgeLetter :=
  [
    (negativeLetter 2 0, .boundaryReturn),
    (positiveLetter 2 0, .scale)
  ]

/-- The role/scale-coloured middle boundary chain. -/
def hMiddleRoleScaleBoundary : RoleScaleColouredEdgeChain :=
  roleScaleColouredWordChain hMiddleRoleScaleWord

/-- The scale occurrence has coefficient `+1`. -/
@[simp]
theorem hMiddleRoleScaleBoundary_scale :
    hMiddleRoleScaleBoundary (hMiddleXGenerator, .scale) = 1 := by
  rfl

/-- The boundary-return occurrence has coefficient `-1`. -/
@[simp]
theorem hMiddleRoleScaleBoundary_boundaryReturn :
    hMiddleRoleScaleBoundary
        (hMiddleXGenerator, .boundaryReturn) = -1 := by
  rfl

/-- The coloured boundary is genuinely nonzero before its colour is forgotten. -/
theorem hMiddleRoleScaleBoundary_ne_zero :
    hMiddleRoleScaleBoundary ≠ 0 := by
  intro hzero
  have hcoordinate := congrFun hzero (hMiddleXGenerator, .scale)
  simpa using hcoordinate

/-- Forgetting the role/scale colour makes the middle boundary zero. -/
theorem forget_hMiddleRoleScaleBoundary_eq_zero :
    forgetRoleScaleColour hMiddleRoleScaleBoundary = 0 := by
  funext generator
  revert generator
  native_decide

/--
Forgetting the colour recovers exactly the existing integral
`[-X,+X]` chain, not merely another chain which happens to vanish.
-/
theorem forget_hMiddleRoleScaleBoundary_eq_integralBacktrack :
    forgetRoleScaleColour hMiddleRoleScaleBoundary =
      directedWordChain
        [negativeLetter 2 0, positiveLetter 2 0] := by
  calc
    forgetRoleScaleColour hMiddleRoleScaleBoundary = 0 :=
      forget_hMiddleRoleScaleBoundary_eq_zero
    _ = directedWordChain
          [negativeLetter 2 0, positiveLetter 2 0] :=
      substitutedH_middle_backtrack_integralChain.symm

/-! ## The coloured Green local system -/

/--
The Green data attached to the two colours.  This is a local coefficient
system on the middle edge, not a claim that the two ports are geometrically
glued.
-/
structure RoleScaleGreenLocalSystem (H : Type*) where
  scalePort : SignedBoundaryPort H
  boundaryReturnPort : SignedBoundaryPort H

/--
Pair a coloured integral chain with the two signed Green traces at the middle
`X` generator.  Other edge generators are invisible to this local boundary
functional.
-/
def roleScaleGreenPairing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (system : RoleScaleGreenLocalSystem H)
    (chain : RoleScaleColouredEdgeChain) : ℝ :=
  (chain (hMiddleXGenerator, .scale) : ℝ) *
      signedGreenFlux system.scalePort +
    (chain (hMiddleXGenerator, .boundaryReturn) : ℝ) *
      signedGreenFlux system.boundaryReturnPort

/-- The coloured backtrack reads the scale flux minus the return flux. -/
theorem roleScaleGreenPairing_hMiddleRoleScaleBoundary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (system : RoleScaleGreenLocalSystem H) :
    roleScaleGreenPairing system hMiddleRoleScaleBoundary =
      signedGreenFlux system.scalePort -
        signedGreenFlux system.boundaryReturnPort := by
  simp [roleScaleGreenPairing, sub_eq_add_neg]

/--
The Green local coefficient descends to the uncoloured middle edge exactly
when both colours assign the same signed flux.
-/
def RoleScaleGreenLocalSystem.IsUncoloured
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (system : RoleScaleGreenLocalSystem H) : Prop :=
  signedGreenFlux system.scalePort =
    signedGreenFlux system.boundaryReturnPort

/-- Descent to the uncoloured edge is equivalent to killing the coloured
middle boundary.  This is an equivalence, not a proof of either side. -/
theorem roleScaleGreenPairing_eq_zero_iff_isUncoloured
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (system : RoleScaleGreenLocalSystem H) :
    roleScaleGreenPairing system hMiddleRoleScaleBoundary = 0 ↔
      system.IsUncoloured := by
  rw [roleScaleGreenPairing_hMiddleRoleScaleBoundary]
  exact sub_eq_zero

/-! ## The corrected canonical Euler carrier -/

/--
Read both independently constructed same-current ports as the two colours of
the local system.  This definition does not identify or glue the ports.
-/
def correctedCarrierRoleScaleGreenLocalSystem
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    RoleScaleGreenLocalSystem SpectralHatHilbert where
  scalePort := carrierFoldScaleCollarBoundaryPort carrier
  boundaryReturnPort := carrierBoundaryReturnPort carrier

/--
The coloured AP boundary evaluates to the already measured corrected
scale/return Green defect, with no closure premise.
-/
theorem correctedCarrier_colouredGreenBoundary_eq_mismatch
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary =
      correctedBoundaryScaleFluxMismatch carrier := by
  rw [roleScaleGreenPairing_hMiddleRoleScaleBoundary]
  rfl

/-- Exact normal form of the coloured Green boundary. -/
theorem correctedCarrier_colouredGreenBoundary_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
          ‖carrierCollarMode carrier‖ ^ 2 -
        2 * ‖carrierBoundaryReturnMode carrier‖ ^ 2 := by
  rw [correctedCarrier_colouredGreenBoundary_eq_mismatch,
    correctedBoundaryScaleFluxMismatch_eq]

/-- At a native completed-Xi zero only the scale-colour contribution remains. -/
theorem correctedCarrier_colouredGreenBoundary_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
        ‖carrierCollarMode carrier‖ ^ 2 := by
  rw [correctedCarrier_colouredGreenBoundary_eq_mismatch,
    correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero carrier hzero]

/--
For the corrected carrier, descent of the Green local coefficient to the
uncoloured edge is exactly the existing bare flux-closure predicate.  No
inhabitant of that predicate is constructed here.
-/
theorem correctedCarrier_isUncoloured_iff_fluxClosure
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (correctedCarrierRoleScaleGreenLocalSystem carrier).IsUncoloured ↔
      HasCorrectedBoundaryScaleFluxClosure carrier := by
  calc
    (correctedCarrierRoleScaleGreenLocalSystem carrier).IsUncoloured ↔
        roleScaleGreenPairing
            (correctedCarrierRoleScaleGreenLocalSystem carrier)
            hMiddleRoleScaleBoundary = 0 :=
      (roleScaleGreenPairing_eq_zero_iff_isUncoloured
        (correctedCarrierRoleScaleGreenLocalSystem carrier)).symm
    _ ↔ correctedBoundaryScaleFluxMismatch carrier = 0 := by
      rw [correctedCarrier_colouredGreenBoundary_eq_mismatch]
    _ ↔ HasCorrectedBoundaryScaleFluxClosure carrier :=
      (hasCorrectedBoundaryScaleFluxClosure_iff carrier).symm

/-! ## Separate physical occurrence ownership interface -/

universe uOccurrence

/--
External semantic data required to assert that the two formal colours are
owned by actual placed collar occurrences and remain so under refinement.

`AuthenticatedOwns` and `StableUnderRefinement` must come from physical
labelled-collar geometry.  They are intentionally parameters, and no
declaration in this file constructs this certificate from the abstract
twenty-seven-generator chain.
-/
structure HMiddleRoleScaleOccurrenceCertificate
    (Occurrence : Type uOccurrence)
    (AuthenticatedOwns :
      Occurrence → RoleScaleSeamRole → APDirectedEdgeLetter → Prop)
    (OppositePlacedSides : Occurrence → Occurrence → Prop)
    (StableUnderRefinement :
      Occurrence → RoleScaleSeamRole → Prop) where
  scaleOccurrence : Occurrence
  boundaryReturnOccurrence : Occurrence
  scaleOwnsPositiveX :
    AuthenticatedOwns scaleOccurrence .scale (positiveLetter 2 0)
  boundaryReturnOwnsNegativeX :
    AuthenticatedOwns boundaryReturnOccurrence .boundaryReturn
      (negativeLetter 2 0)
  sidesOpposite :
    OppositePlacedSides scaleOccurrence boundaryReturnOccurrence
  scaleStable :
    StableUnderRefinement scaleOccurrence .scale
  boundaryReturnStable :
    StableUnderRefinement boundaryReturnOccurrence .boundaryReturn

end

end NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
