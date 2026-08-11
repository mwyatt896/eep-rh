import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeFiniteDifferential
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock

/-!
# The finite source-aware DtN kill gate on the fused Euler/Hat carrier

This file executes Waves R0--R4 of the audited source-aware DtN plan as far
as the current primitive equations allow.

The first result freezes the already constructed arithmetic--geometry--
topology interface.  It records one fused carrier, its normalized all-depth
arithmetic source, its physical/AP seam, and the child/source Green traces.
No new carrier or spectral premise is introduced.

The second result distinguishes *interior equations* from *retained ports*.
The existing fused differential exposes a nonzero AP/H1 port and, at every
positive cutoff, a nonzero theta-transverse port.  Consequently the whole
five-port differential cannot be used as a homogeneous interior operator.
The only present parameter-independent homogeneous row involving the
parent/child/source hierarchy is

`child + source - parent = 0`.

The image of that row under the child/source boundary map is computed
exactly below.  It is the full boundary product: every pair `(x,y)` occurs,
even if the two physical normal rows are additionally set to zero.  The
anti-diagonal scalar pair `(1,-1)` therefore gives a concrete negative
boundary pairing.  This is the finite R3 kill-gate countermodel.

Thus the canonical current and all same-current identifications are present,
but the primitive rows do not yet construct a positive DtN relation.  A new
authenticated cross-row equation would be required to couple the retained
theta/AP ports to the child/source normal.  No Xi zero, critical-line law,
admission predicate, or RH premise is used in this calculation.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedSourceAwareDtNFiniteGate

open scoped RealInnerProductSpace
open NativeCanonicalEulerFullHodgeFiniteAcceptance
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFiniteDifferential
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCompletedXiEEP
open NativeEulerCAPTileFirst
open NativeSpectralHatCoupling

noncomputable section

/-! ## R0: freeze the exact existing fused interface -/

/-- Child/Dirichlet trace of the source-aware hierarchy in one fused state. -/
def fusedSourceAwareGamma0
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    SpectralHatHilbert :=
  carrierThetaSourceAwareCurrent carrier.tile .child

/-- Theta-source normal trace of the same source-aware hierarchy. -/
def fusedSourceAwareGamma1
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    SpectralHatHilbert :=
  carrierThetaSourceAwareCurrent carrier.tile .source

/--
Premise-free census of the interface used by the finite DtN calculation.
Every field is a theorem about one already constructed fused record.
-/
structure HasFrozenFusedSourceAwareDtNInterface
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) : Prop where
  normalizedAtEveryDepth :
    ∀ depth,
      fusedNormalizedSourceAt carrier depth =
        NativeCanonicalEulerTileCarrier.rootSource carrier.tile
  boundaryAtEveryDepth :
    ∀ depth,
      fusedNormalizedSourceAt carrier depth boundaryCell 0 =
        nativeXiEEP sigma tau
  mellinAtEveryDepth :
    ∀ depth,
      fusedNormalizedSourceAt carrier depth primeCell 1 =
        pairedMellinIntegral sigma tau
  sourceClosed :
    thetaSourceAwareIncidence
        (carrierThetaSourceAwareCurrent carrier.tile) = 0
  topologyRetained :
    fusedPhysicalAPBoundary carrier = hMiddleRoleScaleBoundary ∧
      hMiddleRoleScaleBoundary ≠ 0
  greenReadout :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier.tile)
        (fusedPhysicalAPBoundary carrier) =
      NativeCanonicalEulerCorrectedBoundaryScaleFlux.correctedBoundaryScaleFluxMismatch
        carrier.tile

/-- R0 is already constructible from the existing fused-carrier theorems. -/
theorem frozenFusedSourceAwareDtNInterface
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    HasFrozenFusedSourceAwareDtNInterface carrier where
  normalizedAtEveryDepth := carrier.normalized.decodeRoot
  boundaryAtEveryDepth := fusedNormalizedBoundary_eq_nativeXi carrier
  mellinAtEveryDepth := fusedNormalizedMellin_eq_paired carrier
  sourceClosed := thetaSourceAwareIncidence_carrier_eq_zero carrier.tile
  topologyRetained :=
    ⟨fusedPhysicalAPBoundary_eq_coloured carrier,
      hMiddleRoleScaleBoundary_ne_zero⟩
  greenReadout := fusedPhysicalGreen_eq_correctedMismatch carrier

/-! ## R1: interior equations are not the retained ports -/

/-- Componentwise assertion that all five fused outputs vanish.  This is
*not* the correct interior equation: it is defined only to state the exact
firewall below. -/
def FusedFivePortOutputVanishes
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : Prop :=
  (fusedHodgeFiniteDifferential cutoff).sourceConservation = 0 ∧
    (fusedHodgeFiniteDifferential cutoff).physicalInitial = 0 ∧
    (fusedHodgeFiniteDifferential cutoff).physicalTerminal = 0 ∧
    (fusedHodgeFiniteDifferential cutoff).thetaTransverse = 0 ∧
    (fusedHodgeFiniteDifferential cutoff).topologicalBoundary = 0

/-- The AP/H1 output is a retained nonzero boundary port.  Hence the full
five-port census cannot be treated as the kernel of an interior operator. -/
theorem not_fusedFivePortOutputVanishes
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ¬ FusedFivePortOutputVanishes cutoff := by
  intro h
  exact fusedHodgeFiniteDifferential_topology_ne_zero cutoff h.2.2.2.2

/-- Existing homogeneous source-aware interior equation. -/
def ExistingSourceAwareInteriorSolution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : FullHodgeFiniteCurrent H) : Prop :=
  fullHodgeFiniteDifferential current
      FullHodgeFiniteDirection.sourceConservation = 0

/-- Stronger diagnostic equation obtained by also zeroing both physical
normal rows.  These rows are boundary outputs, not a canonical-current
interior equation; the strengthened form is used only to show that even this
extra requirement does not couple the child/source pair. -/
def ExistingHomogeneousFullHodgeRows
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : FullHodgeFiniteCurrent H) : Prop :=
  ∀ direction : FullHodgeFiniteDirection,
    fullHodgeFiniteDifferential current direction = 0

/-! ## R2: the boundary relation induced by the existing rows -/

/-- Existing child/Dirichlet boundary trace. -/
def existingGamma0
    {H : Type*}
    (current : FullHodgeFiniteCurrent H) : H :=
  current.hierarchy .child

/-- Existing source-normal boundary trace. -/
def existingGamma1
    {H : Type*}
    (current : FullHodgeFiniteCurrent H) : H :=
  current.hierarchy .source

/-- Boundary relation obtained from the only existing homogeneous
source-aware interior row. -/
def ExistingSourceAwareDtNRelation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : Prop :=
  ∃ current : FullHodgeFiniteCurrent H,
    ExistingSourceAwareInteriorSolution current ∧
      existingGamma0 current = x ∧
      existingGamma1 current = y

/-- Diagnostic boundary relation after additionally zeroing the two
independently stored physical normal rows. -/
def ExistingHomogeneousFullHodgeDtNRelation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : Prop :=
  ∃ current : FullHodgeFiniteCurrent H,
    ExistingHomogeneousFullHodgeRows current ∧
      existingGamma0 current = x ∧
      existingGamma1 current = y

/-- A source-closed current with arbitrary child and source traces. -/
def arbitrarySourceClosedCurrent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : FullHodgeFiniteCurrent H where
  hierarchy := fun port =>
    match port with
    | .parent => x + y
    | .child => x
    | .source => y
  dirichlet := fun _ => 0
  normal := fun _ => 0

@[simp]
theorem arbitrarySourceClosedCurrent_parent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    (arbitrarySourceClosedCurrent x y).hierarchy .parent = x + y :=
  rfl

@[simp]
theorem arbitrarySourceClosedCurrent_child
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    existingGamma0 (arbitrarySourceClosedCurrent x y) = x :=
  rfl

@[simp]
theorem arbitrarySourceClosedCurrent_source
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    existingGamma1 (arbitrarySourceClosedCurrent x y) = y :=
  rfl

/-- The arbitrary current solves all three currently available homogeneous
rows. -/
theorem arbitrarySourceClosedCurrent_homogeneousRows
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    ExistingHomogeneousFullHodgeRows
      (arbitrarySourceClosedCurrent x y) := by
  intro direction
  cases direction <;>
    simp [fullHodgeFiniteDifferential, thetaSourceAwareIncidence,
      arbitrarySourceClosedCurrent, physicalRoleScaleBoundaryOperator]

/-- The existing source-aware boundary relation contains every pair. -/
theorem existingSourceAwareDtNRelation_universal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    ExistingSourceAwareDtNRelation x y := by
  refine ⟨arbitrarySourceClosedCurrent x y, ?_, rfl, rfl⟩
  exact arbitrarySourceClosedCurrent_homogeneousRows x y
    FullHodgeFiniteDirection.sourceConservation

/-- Even zeroing both independent physical normal rows leaves the boundary
relation equal to the full product. -/
theorem existingHomogeneousFullHodgeDtNRelation_universal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    ExistingHomogeneousFullHodgeDtNRelation x y := by
  exact ⟨arbitrarySourceClosedCurrent x y,
    arbitrarySourceClosedCurrent_homogeneousRows x y, rfl, rfl⟩

/-! ## R3: finite positivity kill gate -/

/-- Positivity property required of the proposed source-aware DtN relation. -/
def ExistingSourceAwareDtNRelationIsPositive
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ x y : H,
    ExistingSourceAwareDtNRelation x y →
      0 ≤ inner ℝ x y

/-- The scalar anti-diagonal is a legal source-closed boundary pair. -/
theorem scalar_antidiagonal_mem_existingSourceAwareDtNRelation :
    ExistingSourceAwareDtNRelation (1 : ℝ) (-1 : ℝ) :=
  existingSourceAwareDtNRelation_universal 1 (-1)

/-- Exact R3 countermodel: the existing primitive rows do not produce a
positive boundary relation. -/
theorem not_existingSourceAwareDtNRelationIsPositive_real :
    ¬ ExistingSourceAwareDtNRelationIsPositive ℝ := by
  intro hpositive
  have h := hpositive 1 (-1)
    scalar_antidiagonal_mem_existingSourceAwareDtNRelation
  norm_num at h

/-! ## R4: the canonical same-current pair is nevertheless admitted -/

/-- The canonical fused child/source pair satisfies the existing source row
without using a zero or a critical-line premise. -/
theorem canonicalFusedBoundaryPair_mem_existingSourceAwareDtNRelation
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    ExistingSourceAwareDtNRelation
      (fusedSourceAwareGamma0 carrier)
      (fusedSourceAwareGamma1 carrier) := by
  refine ⟨carrierFullHodgeFiniteCurrent carrier.tile, ?_, rfl, rfl⟩
  exact carrierFullHodge_sourceDifferential_eq_zero carrier.tile

/-- At a native-Xi zero, the pairing of the admitted canonical pair is
exactly half the already constructed corrected Fold/return mismatch. -/
theorem canonicalFusedBoundaryPairing_eq_half_correctedMismatch_of_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    2 * inner ℝ
        (fusedSourceAwareGamma0 carrier)
        (fusedSourceAwareGamma1 carrier) =
      NativeCanonicalEulerCorrectedBoundaryScaleFlux.correctedBoundaryScaleFluxMismatch
        carrier.tile := by
  exact thetaSourceAwareBoundaryResponse_carrier_eq_correctedMismatch_of_zero
    carrier.tile hzero

/-! ## Execution verdict -/

/--
Machine-checked finite-gate verdict.  R0 and R4 hold, while the boundary
relation generated by the current R1 equations fails the R3 positivity
gate.  Therefore R5 completion and R6 cannot soundly consume this relation.
-/
structure FusedSourceAwareDtNFiniteGateVerdict : Prop where
  interfaceFrozen :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerFusedHodgeCarrier sigma tau),
      HasFrozenFusedSourceAwareDtNInterface carrier
  fullPortCensusNotInteriorKernel :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau),
      ¬ FusedFivePortOutputVanishes cutoff
  existingRelationUniversal :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (x y : H), ExistingSourceAwareDtNRelation x y
  existingRelationNotPositive :
    ¬ ExistingSourceAwareDtNRelationIsPositive ℝ
  canonicalPairAdmitted :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerFusedHodgeCarrier sigma tau),
      ExistingSourceAwareDtNRelation
        (fusedSourceAwareGamma0 carrier)
        (fusedSourceAwareGamma1 carrier)

theorem fusedSourceAwareDtNFiniteGateVerdict :
    FusedSourceAwareDtNFiniteGateVerdict where
  interfaceFrozen := frozenFusedSourceAwareDtNInterface
  fullPortCensusNotInteriorKernel := not_fusedFivePortOutputVanishes
  existingRelationUniversal := existingSourceAwareDtNRelation_universal
  existingRelationNotPositive :=
    not_existingSourceAwareDtNRelationIsPositive_real
  canonicalPairAdmitted :=
    canonicalFusedBoundaryPair_mem_existingSourceAwareDtNRelation

end

end NativeCanonicalEulerFusedSourceAwareDtNFiniteGate
end AnalyticEEP
end HatHull
end EEPRH
