import EEPRH.HatHull.CAPHierarchyTransversal
import EEPRH.HatHull.CAPSourceDisplacementTable

/-!
# Exact CAP digits on finite hierarchy addresses

`CAPHierarchyTransversal` remembers a hierarchy letter as a typed
parent/child slot.  `CAPSourceDisplacementTable` is indexed by exactly the
same dependent type.  This file records that identification explicitly and
uses it to attach two source-authenticated data to every hierarchy letter:

* its parent-relative sixfold child orientation; and
* its exact displacement coefficient in `ℤ[ξ,φ]`.

For a finite compatible prefix, these letters are then scanned from coarse
to fine.  Extending the prefix inflates the already accumulated
displacement, adds the new source digit in the accumulated parent
orientation, and updates that orientation by the new relative orientation.
The corresponding direct-space recurrence is proved from the existing
twenty-two-entry realization theorem.

This is a finite hierarchy-address ledger.  It does not construct an
infinite physical hull, a translation re-rooting action, recognizability, or
any analytic consequence.
-/

namespace EEPRH
namespace HatHull
namespace CAPHierarchyDigits

open CAPReturnFourierModule
open CAPControlPointSource
open CAPSourceDisplacementTable
open CAPHierarchyTransversal

noncomputable section

/-! ## One exact source digit for every hierarchy letter -/

/--
The source occurrence underlying a hierarchy letter.  Both sides use the
same dependent parent/slot type; the equivalence makes that indexing
identity explicit.
-/
def hierarchyLetterEquivSourceOccurrence :
    CAPHierarchyLetter ≃ CAPSourceOccurrence where
  toFun letter := letter.step
  invFun occurrence := ⟨occurrence⟩
  left_inv letter := by
    cases letter
    rfl
  right_inv occurrence := rfl

/-- The exact source orientation/coefficient pair carried by one letter. -/
structure HierarchyDigit where
  childOrientation : Fin 6
  coefficient : CAPCoeff
  deriving DecidableEq

/-- Read the exact source-table entry belonging to a hierarchy letter. -/
def hierarchyDigit
    (letter : CAPHierarchyLetter) : HierarchyDigit :=
  { childOrientation :=
      sourceChildOrientation
        letter.step.1 letter.step.2
    coefficient :=
      sourceChildDisplacementCoefficient
        letter.step.1 letter.step.2 }

@[simp] theorem hierarchyDigit_childOrientation
    (letter : CAPHierarchyLetter) :
    (hierarchyDigit letter).childOrientation =
      sourceChildOrientation
        letter.step.1 letter.step.2 :=
  rfl

@[simp] theorem hierarchyDigit_coefficient
    (letter : CAPHierarchyLetter) :
    (hierarchyDigit letter).coefficient =
      sourceChildDisplacementCoefficient
        letter.step.1 letter.step.2 :=
  rfl

/-- The literal physical source displacement belonging to one letter. -/
def hierarchyLetterDisplacement
    (letter : CAPHierarchyLetter) :
    CAPPhysicalPoint :=
  sourceChildDisplacement
    letter.step.1 letter.step.2

/--
Every letter's integral hierarchy digit realizes its exact source
displacement after the common source quarter-turn.
-/
theorem hierarchyDigit_realizes
    (letter : CAPHierarchyLetter) :
    quarterTurnCAPPoint
        (capCoefficientPoint
          (hierarchyDigit letter).coefficient) =
      hierarchyLetterDisplacement letter := by
  exact
    sourceChildDisplacementCoefficient_realizes
      letter.step.1 letter.step.2

/-! ## Compatible finite prefixes -/

/-- The wrapped hierarchy letter at one position of a legal finite prefix. -/
def prefixLetter
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch depth)
    (index : Fin depth) :
    CAPHierarchyLetter :=
  ⟨path.1 index⟩

/-- Adjacent letters in a legal finite prefix have the required typing. -/
theorem prefixLetter_compatible
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch depth)
    (index : Fin depth)
    (hasNext : index.1 + 1 < depth) :
    (prefixLetter path index).step.child =
      (prefixLetter path
        ⟨index.1 + 1, hasNext⟩).step.parent :=
  path.2 index hasNext

/-- Remove the last observation from a nonempty compatible prefix. -/
def prefixInit
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch (depth + 1)) :
    hierarchySystem.LegalPatch depth :=
  hierarchySystem.legalProject (Nat.le_succ depth) path

/-- The final letter of a nonempty compatible prefix. -/
def prefixLastLetter
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch (depth + 1)) :
    CAPHierarchyLetter :=
  prefixLetter path (Fin.last depth)

/-! ## Cumulative orientation and inflated displacement -/

/--
The finite ledger state after reading a hierarchy prefix from coarse to
fine.  `displacement` is expressed in the exact CAP coefficient module with
the root parent placed at the origin and in orientation zero.
-/
structure FiniteHierarchyState where
  orientation : Fin 6
  displacement : CAPCoeff
  deriving DecidableEq

/-- Empty hierarchy address: zero orientation and zero displacement. -/
def initialFiniteHierarchyState : FiniteHierarchyState :=
  { orientation := 0
    displacement := 0 }

/--
Append one hierarchy letter.  The old displacement is first inflated; the
new digit is rotated by the accumulated orientation of its parent.
-/
def FiniteHierarchyState.appendLetter
    (state : FiniteHierarchyState)
    (letter : CAPHierarchyLetter) :
    FiniteHierarchyState :=
  { orientation :=
      addOrientation state.orientation
        (hierarchyDigit letter).childOrientation
    displacement :=
      capInflate state.displacement +
        capXi ^ state.orientation.1 *
          (hierarchyDigit letter).coefficient }

/-- Scan an arbitrary finite typed prefix from coarse to fine. -/
def finiteHierarchyState :
    {depth : ℕ} →
      HierarchyPrefix depth → FiniteHierarchyState
  | 0, _ => initialFiniteHierarchyState
  | depth + 1, path =>
      (finiteHierarchyState
        (fun index => path index.castSucc)).appendLetter
          ⟨path (Fin.last depth)⟩

/-- Scan a compatible finite hierarchy prefix. -/
def compatibleHierarchyState
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch depth) :
    FiniteHierarchyState :=
  finiteHierarchyState path.1

/-- Absolute orientation of the terminal child relative to the root parent. -/
def cumulativeOrientation
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch depth) :
    Fin 6 :=
  (compatibleHierarchyState path).orientation

/--
Exact root-to-terminal displacement after the finite inflation/re-rooting
recurrence.
-/
def rerootedDisplacementCoefficient
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch depth) :
    CAPCoeff :=
  (compatibleHierarchyState path).displacement

@[simp] theorem compatibleHierarchyState_depth_zero
    (path : hierarchySystem.LegalPatch 0) :
    compatibleHierarchyState path =
      initialFiniteHierarchyState :=
  rfl

/-- The finite ledger satisfies the advertised one-letter recurrence. -/
theorem compatibleHierarchyState_succ
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch (depth + 1)) :
    compatibleHierarchyState path =
      (compatibleHierarchyState
        (prefixInit path)).appendLetter
          (prefixLastLetter path) :=
  rfl

@[simp] theorem cumulativeOrientation_depth_zero
    (path : hierarchySystem.LegalPatch 0) :
    cumulativeOrientation path = 0 :=
  rfl

/-- Cumulative orientation is addition of the final relative orientation. -/
theorem cumulativeOrientation_succ
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch (depth + 1)) :
    cumulativeOrientation path =
      addOrientation
        (cumulativeOrientation (prefixInit path))
        (hierarchyDigit
          (prefixLastLetter path)).childOrientation :=
  rfl

@[simp] theorem rerootedDisplacementCoefficient_depth_zero
    (path : hierarchySystem.LegalPatch 0) :
    rerootedDisplacementCoefficient path = 0 :=
  rfl

/--
Exact finite inflated/re-rooted displacement recurrence in `ℤ[ξ,φ]`.
-/
theorem rerootedDisplacementCoefficient_succ
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch (depth + 1)) :
    rerootedDisplacementCoefficient path =
      capInflate
          (rerootedDisplacementCoefficient
            (prefixInit path)) +
        capXi ^
            (cumulativeOrientation
              (prefixInit path)).1 *
          (hierarchyDigit
            (prefixLastLetter path)).coefficient :=
  rfl

/-! ## Direct-space realization of the finite recurrence -/

/-- A quarter-turn commutes with physical CAP inflation. -/
theorem quarterTurnCAPPoint_inflate
    (point : CAPPhysicalPoint) :
    quarterTurnCAPPoint
        (inflatePhysicalPoint point) =
      inflatePhysicalPoint
        (quarterTurnCAPPoint point) := by
  apply CAPPhysicalPoint.ext <;>
    simp [quarterTurnCAPPoint,
      inflatePhysicalPoint]

/-- A quarter-turn commutes with one physical sixty-degree rotation. -/
theorem quarterTurnCAPPoint_rotate60
    (point : CAPPhysicalPoint) :
    quarterTurnCAPPoint
        (capRotate60 point) =
      capRotate60
        (quarterTurnCAPPoint point) := by
  apply CAPPhysicalPoint.ext <;>
    simp [quarterTurnCAPPoint, capRotate60] <;>
    ring

/-- Hence a quarter-turn commutes with every finite sixfold rotation. -/
theorem quarterTurnCAPPoint_rotatePhysicalBy
    (orientation : ℕ)
    (point : CAPPhysicalPoint) :
    quarterTurnCAPPoint
        (rotatePhysicalBy orientation point) =
      rotatePhysicalBy orientation
        (quarterTurnCAPPoint point) := by
  induction orientation with
  | zero => rfl
  | succ orientation inductionHypothesis =>
      rw [rotatePhysicalBy_succ,
        quarterTurnCAPPoint_rotate60,
        inductionHypothesis]
      rfl

/-- Powers of `ξ` realize repeated physical sixty-degree rotation. -/
theorem capCoefficientPoint_xi_pow_mul
    (orientation : ℕ)
    (coefficient : CAPCoeff) :
    capCoefficientPoint
        (capXi ^ orientation * coefficient) =
      rotatePhysicalBy orientation
        (capCoefficientPoint coefficient) := by
  induction orientation with
  | zero =>
      simp
  | succ orientation inductionHypothesis =>
      rw [show
        capXi ^ (orientation + 1) * coefficient =
          capXi *
            (capXi ^ orientation * coefficient) by
              rw [pow_succ]
              ring]
      rw [capCoefficientPoint_xi_mul,
        inductionHypothesis]
      rfl

/-- A source digit rotated into an arbitrary parent orientation. -/
theorem orientedHierarchyDigit_realizes
    (orientation : Fin 6)
    (letter : CAPHierarchyLetter) :
    quarterTurnCAPPoint
        (capCoefficientPoint
          (capXi ^ orientation.1 *
            (hierarchyDigit letter).coefficient)) =
      rotatePhysicalBy orientation.1
        (hierarchyLetterDisplacement letter) := by
  rw [capCoefficientPoint_xi_pow_mul,
    quarterTurnCAPPoint_rotatePhysicalBy,
    hierarchyDigit_realizes]

/-- Direct-space realization of the accumulated finite coefficient. -/
def physicalRerootedDisplacement
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch depth) :
    CAPPhysicalPoint :=
  quarterTurnCAPPoint
    (capCoefficientPoint
      (rerootedDisplacementCoefficient path))

@[simp] theorem physicalRerootedDisplacement_depth_zero
    (path : hierarchySystem.LegalPatch 0) :
    physicalRerootedDisplacement path = 0 := by
  apply CAPPhysicalPoint.ext <;>
    simp [physicalRerootedDisplacement,
      quarterTurnCAPPoint]

/--
The coefficient recurrence is exactly the finite physical recurrence:
inflate the old root-to-terminal displacement and add the new, absolutely
oriented, source-authenticated child displacement.
-/
theorem physicalRerootedDisplacement_succ
    {depth : ℕ}
    (path : hierarchySystem.LegalPatch (depth + 1)) :
    physicalRerootedDisplacement path =
      inflatePhysicalPoint
          (physicalRerootedDisplacement
            (prefixInit path)) +
        rotatePhysicalBy
          (cumulativeOrientation
            (prefixInit path)).1
          (hierarchyLetterDisplacement
            (prefixLastLetter path)) := by
  rw [physicalRerootedDisplacement,
    rerootedDisplacementCoefficient_succ,
    capCoefficientPoint_add,
    quarterTurnCAPPoint_add,
    capCoefficientPoint_inflate,
    quarterTurnCAPPoint_inflate,
    orientedHierarchyDigit_realizes]
  rfl

end

end CAPHierarchyDigits
end HatHull
end EEPRH
