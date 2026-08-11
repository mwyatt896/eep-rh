import EEPRH.AnalyticEEP.NativeEulerCAPSameCurrentIntertwining
import EEPRH.AnalyticEEP.NativeHatCAPSignedPickConnection

/-!
# The joint arithmetic--Hat conditional connection

The authenticated Euler occurrence carrier already retains the arithmetic
role and the genuine CAP occurrence.  This file executes the finite reuse
test for the proposed joint marked-current construction.

It proves that:

* the existing occurrence coarsening is a contraction;
* its finite nonnegative coupling is the reciprocal child-count coupling;
* the concrete theta router is coarsened exactly by that connection; and
* this connection is role-local: it averages genuine occurrences but does
  not couple distinct arithmetic roles.

Consequently the occurrence part of the proposed joint connection is not a
new missing operator.  What remains is precisely a separately authenticated
positive cross-role coupling between the arithmetic rows.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeJointArithmeticHatConnection

open scoped RealInnerProductSpace
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPMellinIncidenceReadout
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPPrimitiveBalancedGreenRouting
open NativeEulerCAPSameCurrentPositiveGreen
open NativeEulerCAPSameCurrentIntertwining
open NativeEulerCAPTileFirst
open NativeHatCAPSignedPickConnection
open NativeCriticalStripDependency

noncomputable section

/-! ## Existing joint marked carrier -/

/-- Fine arithmetic--Hat marks: arithmetic role together with one genuine
published CAP occurrence. -/
abbrev JointArithmeticHatFineIndex := AuthenticatedEulerOccurrenceIndex

/-- Coarse arithmetic--Hat marks: arithmetic role together with the parent
metatile retained by one legal recovery step. -/
abbrev JointArithmeticHatCoarseIndex := AuthenticatedEulerParentIndex

/-- The existing fine joint carrier. -/
abbrev JointArithmeticHatFineHilbert := AuthenticatedEulerOccurrenceHilbert

/-- The existing coarse joint carrier. -/
abbrev JointArithmeticHatCoarseHilbert := AuthenticatedEulerParentHilbert

/-- The existing incidence-derived conditional connection. -/
def jointArithmeticHatConditionalConnection :
    JointArithmeticHatFineHilbert →L[ℝ] JointArithmeticHatCoarseHilbert :=
  authenticatedOccurrenceP

/-- Pointwise contractivity of the existing conditional connection. -/
theorem norm_jointArithmeticHatConditionalConnection_le
    (state : JointArithmeticHatFineHilbert) :
    ‖jointArithmeticHatConditionalConnection state‖ ≤ ‖state‖ := by
  have henergy := authenticatedOccurrence_energy state
  have hvisible :
      ‖authenticatedOccurrenceVisibleProjection state‖ =
        ‖jointArithmeticHatConditionalConnection state‖ := by
    unfold authenticatedOccurrenceVisibleProjection
      jointArithmeticHatConditionalConnection authenticatedOccurrenceWCLM
    rw [ContinuousLinearMap.comp_apply]
    change
      ‖authenticatedOccurrenceW (authenticatedOccurrenceP state)‖ =
        ‖authenticatedOccurrenceP state‖
    exact authenticatedOccurrenceW.norm_map _
  rw [hvisible] at henergy
  nlinarith [sq_nonneg ‖authenticatedOccurrenceDetail state‖,
    norm_nonneg (jointArithmeticHatConditionalConnection state),
    norm_nonneg state]

/-- Operator-norm contractivity of the existing joint connection. -/
theorem jointArithmeticHatConditionalConnection_norm_le_one :
    ‖jointArithmeticHatConditionalConnection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro state
  simpa using norm_jointArithmeticHatConditionalConnection_le state

/-! ## Finite nonnegative occurrence coupling -/

/-- Reciprocal-child-count coupling between one genuine occurrence and one
parent metatile.  This is the finite Markov coupling underneath the existing
Hilbert conditional expectation. -/
def occurrenceCoupling
    (occurrence : CAPOccurrence) (parent : MetaTile) : ℝ :=
  if occurrence.parent = parent then
    (Fintype.card (ChildSlot parent) : ℝ)⁻¹
  else 0

theorem occurrenceCoupling_nonneg
    (occurrence : CAPOccurrence) (parent : MetaTile) :
    0 ≤ occurrenceCoupling occurrence parent := by
  unfold occurrenceCoupling
  split_ifs <;> positivity

/-- The occurrence coupling has the expected explicit value on a child of its
own parent. -/
@[simp]
theorem occurrenceCoupling_own_parent
    (parent : MetaTile) (slot : ChildSlot parent) :
    occurrenceCoupling ⟨parent, slot⟩ parent =
      (Fintype.card (ChildSlot parent) : ℝ)⁻¹ := by
  simp [occurrenceCoupling, CAPOccurrence.parent]

/-- It vanishes on a different parent. -/
theorem occurrenceCoupling_other_parent
    (occurrence : CAPOccurrence) (parent : MetaTile)
    (hne : occurrence.parent ≠ parent) :
    occurrenceCoupling occurrence parent = 0 := by
  simp [occurrenceCoupling, hne]

/-- Every parent receives total coupling mass one from its genuine children. -/
theorem sum_occurrenceCoupling_parent
    (parent : MetaTile) :
    (∑ occurrence : CAPOccurrence,
      occurrenceCoupling occurrence parent) = 1 := by
  rw [Fintype.sum_sigma]
  simp only [occurrenceCoupling, CAPOccurrence.parent]
  rw [Finset.sum_eq_single parent]
  · simp only [ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hcard : (Fintype.card (ChildSlot parent) : ℝ) ≠ 0 := by
      exact_mod_cast
        (Nat.ne_of_gt (childSlot_card_pos parent))
    field_simp
  · intro other _ hne
    simp [hne]
  · simp

/-- One child occurrence sends exactly its reciprocal parent-child mass to
the unique compatible parent. -/
theorem sum_parent_occurrenceCoupling
    (occurrence : CAPOccurrence) :
    (∑ parent : MetaTile,
      occurrenceCoupling occurrence parent) =
        (Fintype.card (ChildSlot occurrence.parent) : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single occurrence.parent]
  · simp [occurrenceCoupling]
  · intro other _ hne
    simp [occurrenceCoupling, Ne.symm hne]
  · simp

/-- The outgoing mass of one occurrence never exceeds one; the unused mass
is the positive detail/memory capacity retained by the Hilbert dilation. -/
theorem sum_parent_occurrenceCoupling_le_one
    (occurrence : CAPOccurrence) :
    (∑ parent : MetaTile,
      occurrenceCoupling occurrence parent) ≤ 1 := by
  rw [sum_parent_occurrenceCoupling]
  have hcard : (1 : ℝ) ≤ Fintype.card (ChildSlot occurrence.parent) := by
    exact_mod_cast childSlot_card_pos occurrence.parent
  exact inv_le_one_of_one_le₀ hcard

/-! ## Reuse test on the concrete arithmetic router -/

/-- The proposed fine marked current is already the concrete authenticated
theta-router occurrence state. -/
def arithmeticHatFineState
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    JointArithmeticHatFineHilbert :=
  authenticatedThetaCAPRouterOccurrenceState cutoff point level

/-- The corresponding coarse state is obtained by the existing conditional
connection, not by a new spectral definition. -/
def arithmeticHatCoarseState
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    JointArithmeticHatCoarseHilbert :=
  jointArithmeticHatConditionalConnection
    (arithmeticHatFineState cutoff point level)

/-- Reuse succeeds exactly: the proposed coarse state is the already-defined
positive visible theta-router state. -/
theorem arithmeticHatCoarseState_eq_existingVisible
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    arithmeticHatCoarseState cutoff point level =
      authenticatedThetaCAPRouterVisibleState cutoff point level := by
  rfl

/-- The existing same-current positive Pythagorean ledger is therefore the
joint marked-current ledger. -/
theorem arithmeticHatFineState_positiveLedger
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ‖arithmeticHatFineState cutoff point level‖ ^ 2 =
      ‖arithmeticHatCoarseState cutoff point level‖ ^ 2 +
        ‖authenticatedThetaCAPRouterDetailState cutoff point level‖ ^ 2 := by
  exact authenticatedThetaCAPRouter_positiveLedger cutoff point level

/-- The concrete joint state also satisfies the already proved finite
arithmetic/CAP commuting square.  Thus the finite incidence and positive
occurrence pieces of the proposed proof are genuinely complete. -/
theorem arithmeticHatFinitePositiveCommutingPackage
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ‖arithmeticHatFineState cutoff point level‖ ^ 2 =
        ‖constantOccurrenceParentEmbedding
          (fun kind => authenticatedThetaCAPRouterRoleReadout
            cutoff point level kind)‖ ^ 2 +
          ‖authenticatedThetaCAPRouterDetailState
            cutoff point level‖ ^ 2 ∧
      crossRoleScaleBoundaryLinear cutoff (spectralPointComplex point)
          (authenticatedThetaCAPRouterRoleVector cutoff point level) =
        weightedPrimitiveReservoirBoundaryTrace cutoff point level := by
  exact finiteSameCurrentPositiveGreenPackage cutoff point level

/-! ## Exact locality boundary -/

/-- Coarsening at one arithmetic role depends only on fine occurrences of
that same role.  No other arithmetic role contributes. -/
theorem jointConnection_role_local
    (state : JointArithmeticHatFineHilbert)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    jointArithmeticHatConditionalConnection state (kind, parent) =
      ∑ slot : ChildSlot parent,
        authenticatedOccurrenceWeight ⟨parent, slot⟩ •
          state (kind, ⟨parent, slot⟩) := by
  change authenticatedOccurrenceP state (kind, parent) = _
  rw [authenticatedOccurrenceP_eq_explicit]

/-- If one role vanishes on every occurrence, its coarse output vanishes even
when every other role is populated.  Thus the occurrence conditional
expectation cannot by itself implement cross-role arithmetic coupling. -/
theorem jointConnection_role_zero_of_fine_role_zero
    (state : JointArithmeticHatFineHilbert)
    (kind : EulerCAPCellKind)
    (hzero : ∀ occurrence : CAPOccurrence,
      state (kind, occurrence) = 0)
    (parent : MetaTile) :
    jointArithmeticHatConditionalConnection state (kind, parent) = 0 := by
  rw [jointConnection_role_local]
  apply Finset.sum_eq_zero
  intro slot _
  rw [hzero]
  simp

/-- The finite reuse result: the occurrence connection is already positive,
contractive, exact on the concrete router, and strictly role-local. -/
theorem jointArithmeticHatConnection_reuse_boundary
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ‖jointArithmeticHatConditionalConnection‖ ≤ 1 ∧
      arithmeticHatCoarseState cutoff point level =
        authenticatedThetaCAPRouterVisibleState cutoff point level :=
  ⟨jointArithmeticHatConditionalConnection_norm_le_one,
    arithmeticHatCoarseState_eq_existingVisible cutoff point level⟩

/-! ## The cross-role falsification gate -/

/-- The desired finite arithmetic cross-role compatibility is the existing
primitive one-cell Green law.  Giving it a local name makes clear that this
is the extra theorem beyond occurrence conditional expectation. -/
def JointArithmeticHatCrossRoleCompatibility
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : Prop :=
  PrimitiveBalancedOneCellGreenLaw cutoff point depth

/-- At a nonzero closed finite Euler state, the requested cross-role
compatibility is equivalent to the centered spectral equation.  Therefore it
is not supplied by the already proved occurrence coupling and finite
commuting square. -/
theorem jointArithmeticHatCrossRoleCompatibility_iff_centered
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    JointArithmeticHatCrossRoleCompatibility cutoff point depth ↔
      point.1 = (1 / 2 : ℝ) := by
  exact primitiveBalancedOneCellGreenLaw_iff_centered_of_boundary_zero
    hparent hzero

/-- Bundled execution result.  The positive occurrence connection and the
finite arithmetic boundary identity are complete, while the additional
cross-role positive match remains exactly the centered-line gate. -/
theorem jointArithmeticHatFiniteGate_boundary
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    (‖jointArithmeticHatConditionalConnection‖ ≤ 1) ∧
      (JointArithmeticHatCrossRoleCompatibility cutoff point depth ↔
        point.1 = (1 / 2 : ℝ)) :=
  ⟨jointArithmeticHatConditionalConnection_norm_le_one,
    jointArithmeticHatCrossRoleCompatibility_iff_centered hparent hzero⟩

end

end NativeJointArithmeticHatConnection
end AnalyticEEP
end HatHull
end EEPRH
