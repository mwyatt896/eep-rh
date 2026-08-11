import EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity
import EEPRH.HatHull.CAPFWindowAsynchronousContactFinite

/-!
# A finite zero-return carry certificate for stopped CAP codes

The forward stopped automaton by itself has infinitely many algebraic
states.  A state lying on a path to the forbidden zero/F0/F0 terminal state
has substantially more structure: it is simultaneously

* forward reachable from a genuinely unequal first occurrence pair; and
* backward reachable from zero through the reverse exact carry recurrence.

Forward reachability uniformly bounds the physical Minkowski projection.
Backward zero-coreachability uniformly bounds the internal projection.
Their intersection is therefore a finite rank-four lattice carrier.

This file packages the finite proof object needed from an exact enumerator.
It consists of a finite bounded carrier, a finite subset marked "can reach
zero", exact backward closure, and exclusion of every unequal first-edge
state.  A kernel-checked instance proves `FirstPassageFiniteWordCodeInjective`
at every depth.  No instance is asserted here.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageCarryCertificate

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowSynchronousContactFinite
open CAPFWindowAsynchronousContactFinite
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowFirstPassageZeroCollision
open CAPFWindowFirstPassageCodeInjectivity
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact reverse carry recurrence -/

/-- Reverse one contact-descent step.  If `child` is the descended shift,
then the parent shift is `eta * child - dR + dL`. -/
def ascendShift
    (child : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) : CAPCoeff :=
  capInflate child -
    edgeCoefficientTranslation rightEdge +
      edgeCoefficientTranslation leftEdge

/-- Reverse carry is a literal inverse of forward contact descent. -/
@[simp] theorem ascendShift_descendShift
    (parent : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    ascendShift (descendShift parent leftEdge rightEdge)
        leftEdge rightEdge = parent := by
  simp only [ascendShift, descendShift,
    capInflate_capDeflate]
  abel

/-- Internal-coordinate form of the reverse carry. -/
theorem capInternalProjection_ascendShift
    (child : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    capInternalProjection
        (ascendShift child leftEdge rightEdge) =
      etaConjReal • capInternalProjection child -
        edgeInternalTranslation rightEdge +
          edgeInternalTranslation leftEdge := by
  simp only [ascendShift, map_add, map_sub,
    capInternalProjection_inflate,
    capInternalProjection_edgeCoefficientTranslation]

/-!
`ZeroCoreachable shift left right` means that a stopped path can continue
from this typed state to zero/F0/F0.  The constructor is deliberately the
reverse of `FirstPassageDivergentReachable.step`.
-/
inductive ZeroCoreachable :
    CAPCoeff → CAPWindowClass → CAPWindowClass → Prop
  | zero : ZeroCoreachable 0 f0WindowClass f0WindowClass
  | step
      {childShift : CAPCoeff}
      {parentLeft parentRight : CAPWindowClass}
      (leftEdge : IncomingEdge parentLeft)
      (rightEdge : IncomingEdge parentRight)
      (parent_left_ne : parentLeft ≠ f0WindowClass)
      (parent_right_ne : parentRight ≠ f0WindowClass)
      (tail : ZeroCoreachable childShift
        (edgeSource leftEdge.1) (edgeSource rightEdge.1)) :
      ZeroCoreachable
        (ascendShift childShift leftEdge.1 rightEdge.1)
        parentLeft parentRight

/-! ## Uniform internal bound for zero-coreachable carries -/

/-- The backward carry bound is twice the already-proved uniform finite-word
code bound: one code for each side of the paired path. -/
def zeroCoreachableInternalBound : ℝ :=
  2 * finiteWordCodeNormBound

theorem zeroCoreachableInternalBound_nonneg :
    0 ≤ zeroCoreachableInternalBound := by
  exact mul_nonneg (by norm_num) finiteWordCodeNormBound_nonneg

/-- The reverse carry recurrence preserves the uniform internal ball. -/
theorem norm_internalProjection_le_of_zeroCoreachable
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (coreachable : ZeroCoreachable shift left right) :
    ‖capInternalProjection shift‖ ≤
      zeroCoreachableInternalBound := by
  induction coreachable with
  | zero =>
      simpa using zeroCoreachableInternalBound_nonneg
  | @step childShift parentLeft parentRight
      leftEdge rightEdge parent_left_ne parent_right_ne
      tail inductionHypothesis =>
      rw [capInternalProjection_ascendShift]
      have triangleBound :
          ‖etaConjReal • capInternalProjection childShift -
                edgeInternalTranslation rightEdge.1 +
                edgeInternalTranslation leftEdge.1‖ ≤
            etaConjReal * ‖capInternalProjection childShift‖ +
              ‖edgeInternalTranslation rightEdge.1‖ +
                ‖edgeInternalTranslation leftEdge.1‖ := by
        calc
          ‖etaConjReal • capInternalProjection childShift -
                edgeInternalTranslation rightEdge.1 +
                edgeInternalTranslation leftEdge.1‖ ≤
              ‖etaConjReal • capInternalProjection childShift -
                edgeInternalTranslation rightEdge.1‖ +
                ‖edgeInternalTranslation leftEdge.1‖ :=
            norm_add_le _ _
          _ ≤
              (‖etaConjReal • capInternalProjection childShift‖ +
                ‖edgeInternalTranslation rightEdge.1‖) +
                ‖edgeInternalTranslation leftEdge.1‖ :=
            add_le_add
              (norm_sub_le _ _) (le_refl _)
          _ =
              etaConjReal * ‖capInternalProjection childShift‖ +
                ‖edgeInternalTranslation rightEdge.1‖ +
                  ‖edgeInternalTranslation leftEdge.1‖ := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos etaConjReal_pos]
      calc
        ‖etaConjReal • capInternalProjection childShift -
              edgeInternalTranslation rightEdge.1 +
              edgeInternalTranslation leftEdge.1‖ ≤
            etaConjReal * ‖capInternalProjection childShift‖ +
              ‖edgeInternalTranslation rightEdge.1‖ +
                ‖edgeInternalTranslation leftEdge.1‖ :=
          triangleBound
        _ ≤
            etaConjReal * zeroCoreachableInternalBound +
              edgeInternalDigitBound + edgeInternalDigitBound := by
          exact add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left inductionHypothesis
                etaConjReal_pos.le)
              (norm_edgeInternalTranslation_le_digitBound rightEdge.1))
            (norm_edgeInternalTranslation_le_digitBound leftEdge.1)
        _ = zeroCoreachableInternalBound := by
          rw [zeroCoreachableInternalBound]
          have identity := edgeDigit_add_scaled_codeBound
          nlinarith

/-! ## The finite jointly bounded typed carrier -/

/-- A convenient typed rendering of one carry state. -/
def carryState
    (shift : CAPCoeff)
    (left right : CAPWindowClass) : CAPWindowContactState where
  left := left
  right := right
  shift := shift

/-- The explicit two-projection bounds obeyed by every state on a possible
forward-to-zero path. -/
def JointlyBoundedZeroCarryState
    (state : CAPWindowContactState) : Prop :=
  ‖capPhysicalProjection state.shift‖ ≤ synchronousPhysicalBound ∧
    ‖capInternalProjection state.shift‖ ≤ zeroCoreachableInternalBound

/-- Forward reachability and backward zero-coreachability place the typed
state in the finite jointly bounded carrier. -/
theorem jointlyBoundedZeroCarryState_of_reachable_coreachable
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable :
      FirstPassageDivergentReachable shift left right)
    (coreachable : ZeroCoreachable shift left right) :
    JointlyBoundedZeroCarryState (carryState shift left right) := by
  exact
    ⟨norm_physicalProjection_le_of_synchronouslyReachable
        (synchronouslyReachable_of_firstPassage reachable),
      norm_internalProjection_le_of_zeroCoreachable coreachable⟩

/-! ## Finite certificate interface -/

/--
A finite, checkable zero-return carry certificate.

`carrier` is an explicit enumeration of the jointly bounded typed states.
`canReachZero` is a backward-closed subset containing zero.  Exact enumeration
discharges `covers_bounds`; every other field ranges only over the finite
carrier and the finite occurrence-edge table.
-/
structure FirstPassageZeroReturnCarryCertificate where
  carrier : Finset CAPWindowContactState
  canReachZero : Finset CAPWindowContactState
  canReachZero_subset :
    ∀ state : CAPWindowContactState,
      state ∈ canReachZero → state ∈ carrier
  covers_bounds :
    ∀ state : CAPWindowContactState,
      JointlyBoundedZeroCarryState state → state ∈ carrier
  zero_mem :
    carryState 0 f0WindowClass f0WindowClass ∈ canReachZero
  reverse_closed :
    ∀ (parentShift : CAPCoeff)
      (parentLeft parentRight : CAPWindowClass)
      (leftEdge : IncomingEdge parentLeft)
      (rightEdge : IncomingEdge parentRight),
      parentLeft ≠ f0WindowClass →
      parentRight ≠ f0WindowClass →
      carryState parentShift parentLeft parentRight ∈ carrier →
      carryState
          (descendShift parentShift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈
        canReachZero →
      carryState parentShift parentLeft parentRight ∈ canReachZero
  excludes_first :
    ∀ (leftEdge rightEdge : CAPWindowEdge)
      (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge),
      leftEdge ≠ rightEdge →
      carryState (descendShift 0 leftEdge rightEdge)
          (edgeSource leftEdge) (edgeSource rightEdge) ∉ canReachZero

/-! ## Soundness -/

/-- If a forward path ends in a state marked as zero-coreachable, backward
closure propagates that mark to its unequal first-edge state, contradicting
the finite certificate. -/
theorem false_of_reachable_coreachable_mem
    (certificate : FirstPassageZeroReturnCarryCertificate)
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : ZeroCoreachable shift left right)
    (marked : carryState shift left right ∈ certificate.canReachZero) :
    False := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      exact certificate.excludes_first
        leftEdge rightEdge sameTarget different marked
  | @step parentShift parentLeft parentRight parentReachable
      parent_left_ne parent_right_ne leftEdge rightEdge
      inductionHypothesis =>
      have parentCoreachable :
          ZeroCoreachable parentShift parentLeft parentRight := by
        have ascended :
            ZeroCoreachable
              (ascendShift
                (descendShift parentShift leftEdge.1 rightEdge.1)
                leftEdge.1 rightEdge.1)
              parentLeft parentRight :=
          ZeroCoreachable.step leftEdge rightEdge
            parent_left_ne parent_right_ne coreachable
        rw [ascendShift_descendShift] at ascended
        exact ascended
      have parentCarrier :
          carryState parentShift parentLeft parentRight ∈
            certificate.carrier :=
        certificate.covers_bounds _
          (jointlyBoundedZeroCarryState_of_reachable_coreachable
            parentReachable parentCoreachable)
      have parentMarked :
          carryState parentShift parentLeft parentRight ∈
            certificate.canReachZero :=
        certificate.reverse_closed
          parentShift parentLeft parentRight leftEdge rightEdge
          parent_left_ne parent_right_ne parentCarrier marked
      exact inductionHypothesis parentCoreachable parentMarked

/-- A finite zero-return carry certificate excludes the forbidden stopped
zero/F0/F0 state at every depth. -/
theorem firstPassageZeroCollisionFree_of_carryCertificate
    (certificate : FirstPassageZeroReturnCarryCertificate) :
    FirstPassageZeroCollisionFree := by
  intro reachable
  exact false_of_reachable_coreachable_mem certificate
    reachable ZeroCoreachable.zero certificate.zero_mem

/-- Main promotion theorem: one exact finite carry table proves integral
first-passage code injectivity at every depth. -/
theorem firstPassageFiniteWordCodeInjective_of_carryCertificate
    (certificate : FirstPassageZeroReturnCarryCertificate) :
    FirstPassageFiniteWordCodeInjective :=
  firstPassageZeroCollisionFree_iff_finiteWordCodeInjective.mp
    (firstPassageZeroCollisionFree_of_carryCertificate certificate)

/-! ## Coordinate-box specialization

The exact enumerator does not need to list every lattice point satisfying the
two real-norm inequalities.  It works in the following explicit integral
superset.  The asymmetric bounds come from the elementary estimate

`|a + b η₊| ≤ 40`, `|a + b η₋| ≤ 40`  implies
`|b| ≤ 40` and `|a| ≤ 160`,

and identically in the `ξ` polarization.  Keeping the real-to-integral bridge
as a separate proposition makes the proof boundary auditable: analytic bounds
justify entry into this box; exact finite enumeration proves reverse closure
inside it.
-/

/-- Coarse exact rank-four coordinate box used by the carry enumerator. -/
def CarryCoordinateBox (coefficient : CAPCoeff) : Prop :=
  coefficient.re.re.natAbs ≤ 160 ∧
    coefficient.re.im.natAbs ≤ 40 ∧
      coefficient.im.re.natAbs ≤ 160 ∧
        coefficient.im.im.natAbs ≤ 40

/-- The analytic bridge needed by the coordinate-box certificate: every
simultaneously forward-reachable and zero-coreachable carry lies in the
explicit integral box. -/
def JointBoundsInsideCarryCoordinateBox : Prop :=
  ∀ coefficient : CAPCoeff,
    ‖capPhysicalProjection coefficient‖ ≤ synchronousPhysicalBound →
    ‖capInternalProjection coefficient‖ ≤ zeroCoreachableInternalBound →
    CarryCoordinateBox coefficient

/--
The compact certificate exported by the saturated reverse carry graph.

`canReachZero` is exactly the finite set obtained by starting at zero/F0/F0
and repeatedly applying legal reverse carries that remain in the coordinate
box.  `reverse_closed` is the fixed-point check.  `excludes_first` is the
single decisive output: no unequal first-edge state lies in that fixed point.
-/
structure FirstPassageCoordinateBoxCarryCertificate where
  canReachZero : Finset CAPWindowContactState
  zero_mem :
    carryState 0 f0WindowClass f0WindowClass ∈ canReachZero
  reverse_closed :
    ∀ (parentShift : CAPCoeff)
      (parentLeft parentRight : CAPWindowClass)
      (leftEdge : IncomingEdge parentLeft)
      (rightEdge : IncomingEdge parentRight),
      parentLeft ≠ f0WindowClass →
      parentRight ≠ f0WindowClass →
      CarryCoordinateBox parentShift →
      carryState
          (descendShift parentShift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈
        canReachZero →
      carryState parentShift parentLeft parentRight ∈ canReachZero
  excludes_first :
    ∀ (leftEdge rightEdge : CAPWindowEdge)
      (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge),
      leftEdge ≠ rightEdge →
      carryState (descendShift 0 leftEdge rightEdge)
          (edgeSource leftEdge) (edgeSource rightEdge) ∉ canReachZero

/-- Soundness of the coordinate-box fixed-point certificate. -/
theorem false_of_reachable_coreachable_mem_coordinateBox
    (bounds : JointBoundsInsideCarryCoordinateBox)
    (certificate : FirstPassageCoordinateBoxCarryCertificate)
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : ZeroCoreachable shift left right)
    (marked : carryState shift left right ∈ certificate.canReachZero) :
    False := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      exact certificate.excludes_first
        leftEdge rightEdge sameTarget different marked
  | @step parentShift parentLeft parentRight parentReachable
      parent_left_ne parent_right_ne leftEdge rightEdge
      inductionHypothesis =>
      have parentCoreachable :
          ZeroCoreachable parentShift parentLeft parentRight := by
        have ascended :
            ZeroCoreachable
              (ascendShift
                (descendShift parentShift leftEdge.1 rightEdge.1)
                leftEdge.1 rightEdge.1)
              parentLeft parentRight :=
          ZeroCoreachable.step leftEdge rightEdge
            parent_left_ne parent_right_ne coreachable
        rw [ascendShift_descendShift] at ascended
        exact ascended
      have parentBox : CarryCoordinateBox parentShift :=
        bounds parentShift
          (norm_physicalProjection_le_of_synchronouslyReachable
            (synchronouslyReachable_of_firstPassage parentReachable))
          (norm_internalProjection_le_of_zeroCoreachable parentCoreachable)
      have parentMarked :
          carryState parentShift parentLeft parentRight ∈
            certificate.canReachZero :=
        certificate.reverse_closed
          parentShift parentLeft parentRight leftEdge rightEdge
          parent_left_ne parent_right_ne parentBox marked
      exact inductionHypothesis parentCoreachable parentMarked

/-- The explicit coordinate-box certificate proves zero-collision freedom at
all depths. -/
theorem firstPassageZeroCollisionFree_of_coordinateBoxCertificate
    (bounds : JointBoundsInsideCarryCoordinateBox)
    (certificate : FirstPassageCoordinateBoxCarryCertificate) :
    FirstPassageZeroCollisionFree := by
  intro reachable
  exact false_of_reachable_coreachable_mem_coordinateBox
    bounds certificate reachable ZeroCoreachable.zero certificate.zero_mem

/-- Final coordinate-box promotion theorem.  Once the analytic box lemma and
the saturated finite graph are supplied, integral stopped-code injectivity is
an unconditional all-depth corollary. -/
theorem firstPassageFiniteWordCodeInjective_of_coordinateBoxCertificate
    (bounds : JointBoundsInsideCarryCoordinateBox)
    (certificate : FirstPassageCoordinateBoxCarryCertificate) :
    FirstPassageFiniteWordCodeInjective :=
  firstPassageZeroCollisionFree_iff_finiteWordCodeInjective.mp
    (firstPassageZeroCollisionFree_of_coordinateBoxCertificate
      bounds certificate)

end

end EEPRH.HatHull.CAPFWindowFirstPassageCarryCertificate
