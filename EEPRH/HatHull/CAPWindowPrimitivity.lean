import EEPRH.HatHull.CAPInternalWindowIFS

/-!
# Constructive primitivity of the oriented CAP window graph

The CAP source table has twenty-four oriented window classes: four metatile
types in six orientations.  This file reads explicit paths directly from that
table.  Every class reaches an `H` class in at most one edge, the two-edge move

`H(o) → T(o - 1) → H(o - 1)`

walks once around the six orientations, and every requested target is reached
from a suitable `H` class in at most one final edge.  Consequently every
ordered pair of classes is joined by a source-table path of length at most
twelve.

The affine map attached to every edge is a homeomorphism of the ambient
internal plane.  The exact graph-directed fixed-window equation therefore
propagates nonempty interior along every path.  In particular, nonempty
interior for any one of the twenty-four windows implies it for all of them.

This is a **conditional propagation result**.  It does not prove that a seed
window has nonempty interior.  It also does not assert disjoint interiors,
boundary measure zero, a model-set identification, or any cryptographic
hiding property.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowPrimitivity

open Set
open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open AnalyticEEP.NativeHatFrequencyModule
open TopologicalSpace

noncomputable section

/-! ## Typed paths in the exact oriented source graph -/

/--
A composable path in the oriented source graph.  The source and target
indices are part of the type, so no separate path-validity predicate is
needed.
-/
inductive CAPWindowPath :
    CAPWindowClass → CAPWindowClass → Type
  | nil (windowClass : CAPWindowClass) :
      CAPWindowPath windowClass windowClass
  | cons (edge : CAPWindowEdge)
      {target : CAPWindowClass}
      (tail :
        CAPWindowPath (edgeTarget edge) target) :
      CAPWindowPath (edgeSource edge) target

namespace CAPWindowPath

/-- A one-edge path. -/
def single (edge : CAPWindowEdge) :
    CAPWindowPath (edgeSource edge) (edgeTarget edge) :=
  cons edge (nil (edgeTarget edge))

/-- Concatenation of typed source-table paths. -/
def append
    {source middle target : CAPWindowClass} :
    CAPWindowPath source middle →
      CAPWindowPath middle target →
      CAPWindowPath source target
  | nil _, right => right
  | cons edge tail, right =>
      cons edge (append tail right)

/-- Number of source occurrences traversed by a typed path. -/
def length
    {source target : CAPWindowClass} :
    CAPWindowPath source target → ℕ
  | nil _ => 0
  | cons _ tail => tail.length + 1

@[simp] theorem length_nil
    (windowClass : CAPWindowClass) :
    (nil windowClass).length = 0 :=
  rfl

@[simp] theorem length_cons
    (edge : CAPWindowEdge)
    {target : CAPWindowClass}
    (tail :
      CAPWindowPath (edgeTarget edge) target) :
    (cons edge tail).length = tail.length + 1 :=
  rfl

@[simp] theorem length_single
    (edge : CAPWindowEdge) :
    (single edge).length = 1 := by
  rfl

@[simp] theorem length_append
    {source middle target : CAPWindowClass}
    (left : CAPWindowPath source middle)
    (right : CAPWindowPath middle target) :
    (append left right).length =
      left.length + right.length := by
  induction left with
  | nil =>
      simp [append, length]
  | cons edge tail ih =>
      simp [append, length, ih,
        Nat.add_comm, Nat.add_left_comm]

/-- Change only the propositionally equal target index of a path. -/
def castTarget
    {source leftTarget rightTarget : CAPWindowClass}
    (path : CAPWindowPath source leftTarget)
    (htarget : leftTarget = rightTarget) :
    CAPWindowPath source rightTarget :=
  htarget ▸ path

@[simp] theorem length_castTarget
    {source leftTarget rightTarget : CAPWindowClass}
    (path : CAPWindowPath source leftTarget)
    (htarget : leftTarget = rightTarget) :
    (castTarget path htarget).length = path.length := by
  subst rightTarget
  rfl

theorem length_castTarget_single
    (edge : CAPWindowEdge)
    (target : CAPWindowClass)
    (htarget : edgeTarget edge = target) :
    (castTarget (single edge) htarget).length = 1 := by
  calc
    (castTarget (single edge) htarget).length =
        (single edge).length :=
      length_castTarget (single edge) htarget
    _ = 1 := length_single edge

end CAPWindowPath

/-! ## Six source-table edge families -/

/-- Source slot three of `P`, whose child is `H` in relative orientation zero. -/
def slotP3 : ChildSlot P :=
  ⟨3, by decide⟩

/-- Source slot one of `H`, whose child is `H` in relative orientation zero. -/
def slotH1 : ChildSlot H :=
  ⟨1, by decide⟩

/-- Source slot three of `F`, whose child is `H` in relative orientation zero. -/
def slotF3 : ChildSlot F :=
  ⟨3, by decide⟩

/-- Source slot five of `H`, whose child is `F` in relative orientation zero. -/
def slotH5 : ChildSlot H :=
  ⟨5, by decide⟩

/-- The exact `T(o) → H(o)` occurrence. -/
def edgeTToH (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(T, orientation), slotT0⟩

/-- The exact `P(o) → H(o)` occurrence. -/
def edgePToH (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(P, orientation), slotP3⟩

/-- The exact `F(o) → H(o)` occurrence. -/
def edgeFToH (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(F, orientation), slotF3⟩

/-- The exact `H(o) → T(o-1)` occurrence. -/
def edgeHToT (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(H, orientation), slotH3⟩

/-- The exact orientation-preserving `H(o) → H(o)` occurrence. -/
def edgeHLoop (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(H, orientation), slotH1⟩

/-- The exact `H(o) → P(o)` occurrence. -/
def edgeHToP (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(H, orientation), slotH4⟩

/-- The exact `H(o) → F(o)` occurrence. -/
def edgeHToF (orientation : Fin 6) :
    CAPWindowEdge :=
  ⟨(H, orientation), slotH5⟩

/-- One step backwards in the sixfold orientation clock. -/
def previousOrientation (orientation : Fin 6) : Fin 6 :=
  addOrientation orientation 5

/-- One step forwards in the sixfold orientation clock. -/
def nextOrientation (orientation : Fin 6) : Fin 6 :=
  addOrientation orientation 1

@[simp] theorem edgeSource_edgeTToH
    (orientation : Fin 6) :
    edgeSource (edgeTToH orientation) =
      (T, orientation) :=
  rfl

@[simp] theorem edgeSource_edgePToH
    (orientation : Fin 6) :
    edgeSource (edgePToH orientation) =
      (P, orientation) :=
  rfl

@[simp] theorem edgeSource_edgeFToH
    (orientation : Fin 6) :
    edgeSource (edgeFToH orientation) =
      (F, orientation) :=
  rfl

@[simp] theorem edgeSource_edgeHToT
    (orientation : Fin 6) :
    edgeSource (edgeHToT orientation) =
      (H, orientation) :=
  rfl

@[simp] theorem edgeSource_edgeHLoop
    (orientation : Fin 6) :
    edgeSource (edgeHLoop orientation) =
      (H, orientation) :=
  rfl

@[simp] theorem edgeSource_edgeHToP
    (orientation : Fin 6) :
    edgeSource (edgeHToP orientation) =
      (H, orientation) :=
  rfl

@[simp] theorem edgeSource_edgeHToF
    (orientation : Fin 6) :
    edgeSource (edgeHToF orientation) =
      (H, orientation) :=
  rfl

@[simp] theorem edgeTarget_edgeTToH
    (orientation : Fin 6) :
    edgeTarget (edgeTToH orientation) =
      (H, orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem edgeTarget_edgePToH
    (orientation : Fin 6) :
    edgeTarget (edgePToH orientation) =
      (H, orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem edgeTarget_edgeFToH
    (orientation : Fin 6) :
    edgeTarget (edgeFToH orientation) =
      (H, orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem edgeTarget_edgeHToT
    (orientation : Fin 6) :
    edgeTarget (edgeHToT orientation) =
      (T, previousOrientation orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem edgeTarget_edgeHLoop
    (orientation : Fin 6) :
    edgeTarget (edgeHLoop orientation) =
      (H, orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem edgeTarget_edgeHToP
    (orientation : Fin 6) :
    edgeTarget (edgeHToP orientation) =
      (P, orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem edgeTarget_edgeHToF
    (orientation : Fin 6) :
    edgeTarget (edgeHToF orientation) =
      (F, orientation) := by
  fin_cases orientation <;> decide

@[simp] theorem previousOrientation_nextOrientation
    (orientation : Fin 6) :
    previousOrientation (nextOrientation orientation) =
      orientation := by
  fin_cases orientation <;> decide

/-! ## Constructive paths between all twenty-four classes -/

/-- Every source class reaches the `H` class of the same orientation in at most one edge. -/
def pathToH :
    (source : CAPWindowClass) →
      CAPWindowPath source (H, source.2)
  | (H, orientation) =>
      CAPWindowPath.nil (H, orientation)
  | (T, orientation) =>
      CAPWindowPath.castTarget
        (CAPWindowPath.single
          (edgeTToH orientation))
        (edgeTarget_edgeTToH orientation)
  | (P, orientation) =>
      CAPWindowPath.castTarget
        (CAPWindowPath.single
          (edgePToH orientation))
        (edgeTarget_edgePToH orientation)
  | (F, orientation) =>
      CAPWindowPath.castTarget
        (CAPWindowPath.single
          (edgeFToH orientation))
        (edgeTarget_edgeFToH orientation)

theorem pathToH_length_le_one
    (source : CAPWindowClass) :
    (pathToH source).length ≤ 1 := by
  rcases source with ⟨kind, orientation⟩
  cases kind
  · change 0 ≤ 1
    omega
  · exact
      (CAPWindowPath.length_castTarget_single
        (edgeTToH orientation) (H, orientation)
        (edgeTarget_edgeTToH orientation)).le
  · exact
      (CAPWindowPath.length_castTarget_single
        (edgePToH orientation) (H, orientation)
        (edgeTarget_edgePToH orientation)).le
  · exact
      (CAPWindowPath.length_castTarget_single
        (edgeFToH orientation) (H, orientation)
        (edgeTarget_edgeFToH orientation)).le

/-- One two-edge decrement of the `H` orientation. -/
def hDecrementPath (orientation : Fin 6) :
    CAPWindowPath
      (H, orientation)
      (H, previousOrientation orientation) :=
  CAPWindowPath.append
    (CAPWindowPath.castTarget
      (CAPWindowPath.single
        (edgeHToT orientation))
      (edgeTarget_edgeHToT orientation))
    (CAPWindowPath.castTarget
      (CAPWindowPath.single
        (edgeTToH
          (previousOrientation orientation)))
      (edgeTarget_edgeTToH
        (previousOrientation orientation)))

@[simp] theorem hDecrementPath_length
    (orientation : Fin 6) :
    (hDecrementPath orientation).length = 2 := by
  let leftPath :=
    CAPWindowPath.castTarget
      (CAPWindowPath.single
        (edgeHToT orientation))
      (edgeTarget_edgeHToT orientation)
  let rightPath :=
    CAPWindowPath.castTarget
      (CAPWindowPath.single
        (edgeTToH
          (previousOrientation orientation)))
      (edgeTarget_edgeTToH
        (previousOrientation orientation))
  change
    (CAPWindowPath.append leftPath rightPath).length =
      2
  calc
    (CAPWindowPath.append leftPath rightPath).length =
        leftPath.length + rightPath.length :=
      CAPWindowPath.length_append leftPath rightPath
    _ = 1 + 1 := by
      rw [show leftPath.length = 1 from
          CAPWindowPath.length_castTarget_single
            (edgeHToT orientation)
            (T, previousOrientation orientation)
            (edgeTarget_edgeHToT orientation),
        show rightPath.length = 1 from
          CAPWindowPath.length_castTarget_single
            (edgeTToH
              (previousOrientation orientation))
            (H, previousOrientation orientation)
            (edgeTarget_edgeTToH
              (previousOrientation orientation))]
    _ = 2 := rfl

/-- Apply the `H → T → H` orientation decrement `steps` times. -/
def rotateBack : ℕ → Fin 6 → Fin 6
  | 0, orientation => orientation
  | steps + 1, orientation =>
      rotateBack steps
        (previousOrientation orientation)

/-- The typed path implementing `rotateBack`. -/
def hRotateBackPath :
    (steps : ℕ) →
      (orientation : Fin 6) →
      CAPWindowPath
        (H, orientation)
        (H, rotateBack steps orientation)
  | 0, orientation =>
      CAPWindowPath.nil (H, orientation)
  | steps + 1, orientation =>
      CAPWindowPath.append
        (hDecrementPath orientation)
        (hRotateBackPath steps
          (previousOrientation orientation))

@[simp] theorem hRotateBackPath_length
    (steps : ℕ)
    (orientation : Fin 6) :
    (hRotateBackPath steps orientation).length =
      2 * steps := by
  induction steps generalizing orientation with
  | zero =>
      rfl
  | succ steps ih =>
      calc
        (hRotateBackPath (steps + 1)
            orientation).length =
            (hDecrementPath orientation).length +
              (hRotateBackPath steps
                (previousOrientation orientation)).length :=
          CAPWindowPath.length_append
            (hDecrementPath orientation)
            (hRotateBackPath steps
              (previousOrientation orientation))
        _ = 2 + 2 * steps := by
          rw [hDecrementPath_length, ih]
        _ = 2 * (steps + 1) := by omega

/-- Number of backwards clock steps from `source` to `target`. -/
def backwardSteps
    (source target : Fin 6) : ℕ :=
  (source.1 + 6 - target.1) % 6

theorem backwardSteps_lt_six
    (source target : Fin 6) :
    backwardSteps source target < 6 := by
  exact Nat.mod_lt _ (by decide)

theorem rotateBack_backwardSteps
    (source target : Fin 6) :
    rotateBack (backwardSteps source target)
      source = target := by
  fin_cases source <;>
    fin_cases target <;>
    decide

/-- A source-table path between any two oriented `H` classes. -/
def hBetweenPath
    (source target : Fin 6) :
    CAPWindowPath (H, source) (H, target) :=
  CAPWindowPath.castTarget
    (hRotateBackPath
      (backwardSteps source target) source)
    (congrArg (fun orientation => (H, orientation))
      (rotateBack_backwardSteps source target))

theorem hBetweenPath_length_le_ten
    (source target : Fin 6) :
    (hBetweenPath source target).length ≤ 10 := by
  rw [hBetweenPath,
    CAPWindowPath.length_castTarget,
    hRotateBackPath_length]
  have hsteps :=
    backwardSteps_lt_six source target
  omega

/-- The `H` orientation from which the requested target is reached directly. -/
def targetParentOrientation :
    CAPWindowClass → Fin 6
  | (H, orientation) => orientation
  | (T, orientation) => nextOrientation orientation
  | (P, orientation) => orientation
  | (F, orientation) => orientation

/-- Every target class is reached from its chosen parent `H` class in at most one edge. -/
def pathFromH :
    (target : CAPWindowClass) →
      CAPWindowPath
        (H, targetParentOrientation target)
        target
  | (H, orientation) =>
      CAPWindowPath.nil (H, orientation)
  | (T, orientation) =>
      CAPWindowPath.castTarget
        (CAPWindowPath.single
          (edgeHToT
            (nextOrientation orientation)))
        (by
          rw [edgeTarget_edgeHToT,
            previousOrientation_nextOrientation])
  | (P, orientation) =>
      CAPWindowPath.castTarget
        (CAPWindowPath.single
          (edgeHToP orientation))
        (edgeTarget_edgeHToP orientation)
  | (F, orientation) =>
      CAPWindowPath.castTarget
        (CAPWindowPath.single
          (edgeHToF orientation))
        (edgeTarget_edgeHToF orientation)

theorem pathFromH_length_le_one
    (target : CAPWindowClass) :
    (pathFromH target).length ≤ 1 := by
  rcases target with ⟨kind, orientation⟩
  cases kind
  · change 0 ≤ 1
    omega
  · exact
      (CAPWindowPath.length_castTarget_single
        (edgeHToT (nextOrientation orientation))
        (T, orientation)
        (by
          rw [edgeTarget_edgeHToT,
            previousOrientation_nextOrientation])).le
  · exact
      (CAPWindowPath.length_castTarget_single
        (edgeHToP orientation) (P, orientation)
        (edgeTarget_edgeHToP orientation)).le
  · exact
      (CAPWindowPath.length_castTarget_single
        (edgeHToF orientation) (F, orientation)
        (edgeTarget_edgeHToF orientation)).le

/--
The canonical path between two arbitrary oriented CAP window classes:
enter `H`, walk around the sixfold clock, then leave `H`.
-/
def canonicalWindowPath
    (source target : CAPWindowClass) :
    CAPWindowPath source target :=
  CAPWindowPath.append
    (pathToH source)
    (CAPWindowPath.append
      (hBetweenPath source.2
        (targetParentOrientation target))
      (pathFromH target))

/-- Uniform constructive diameter bound for the twenty-four-state graph. -/
theorem canonicalWindowPath_length_le_twelve
    (source target : CAPWindowClass) :
    (canonicalWindowPath source target).length ≤ 12 := by
  rw [canonicalWindowPath,
    CAPWindowPath.length_append,
    CAPWindowPath.length_append]
  have hleft := pathToH_length_le_one source
  have hmiddle :=
    hBetweenPath_length_le_ten
      source.2 (targetParentOrientation target)
  have hright := pathFromH_length_le_one target
  omega

/-- The exact oriented CAP window graph is strongly connected. -/
theorem capWindowGraph_stronglyConnected
    (source target : CAPWindowClass) :
    Nonempty (CAPWindowPath source target) :=
  ⟨canonicalWindowPath source target⟩

/-- Strong connectivity with an explicit path-length certificate. -/
theorem exists_windowPath_length_le_twelve
    (source target : CAPWindowClass) :
    ∃ path : CAPWindowPath source target,
      path.length ≤ 12 :=
  ⟨canonicalWindowPath source target,
    canonicalWindowPath_length_le_twelve
      source target⟩

/-! ## A common-length graph-primitivity certificate -/

/-- One exact orientation-preserving `H` loop, viewed as a typed path. -/
def hLoopOnce (orientation : Fin 6) :
    CAPWindowPath (H, orientation) (H, orientation) :=
  CAPWindowPath.castTarget
    (CAPWindowPath.single
      (edgeHLoop orientation))
    (edgeTarget_edgeHLoop orientation)

@[simp] theorem hLoopOnce_length
    (orientation : Fin 6) :
    (hLoopOnce orientation).length = 1 :=
  CAPWindowPath.length_castTarget_single
    (edgeHLoop orientation) (H, orientation)
    (edgeTarget_edgeHLoop orientation)

/-- Repeat the genuine `H(o) → H(o)` source occurrence an arbitrary number of times. -/
def hLoopPath :
    (steps : ℕ) →
      (orientation : Fin 6) →
      CAPWindowPath (H, orientation) (H, orientation)
  | 0, orientation =>
      CAPWindowPath.nil (H, orientation)
  | steps + 1, orientation =>
      CAPWindowPath.append
        (hLoopOnce orientation)
        (hLoopPath steps orientation)

@[simp] theorem hLoopPath_length
    (steps : ℕ)
    (orientation : Fin 6) :
    (hLoopPath steps orientation).length = steps := by
  induction steps with
  | zero =>
      rfl
  | succ steps ih =>
      calc
        (hLoopPath (steps + 1) orientation).length =
            (hLoopOnce orientation).length +
              (hLoopPath steps orientation).length :=
          CAPWindowPath.length_append
            (hLoopOnce orientation)
            (hLoopPath steps orientation)
        _ = 1 + steps := by
          rw [hLoopOnce_length, ih]
        _ = steps + 1 := by omega

/-- Number of exact `H` self-loops needed to pad the canonical path to length twelve. -/
def canonicalPaddingLength
    (source target : CAPWindowClass) : ℕ :=
  12 - (canonicalWindowPath source target).length

/--
The canonical route padded at its final `H` class by genuine source-table
self-loops.  This is not an abstract waiting edge.
-/
def primitiveWindowPath
    (source target : CAPWindowClass) :
    CAPWindowPath source target :=
  CAPWindowPath.append
    (pathToH source)
    (CAPWindowPath.append
      (hBetweenPath source.2
        (targetParentOrientation target))
      (CAPWindowPath.append
        (hLoopPath
          (canonicalPaddingLength source target)
          (targetParentOrientation target))
        (pathFromH target)))

/-- Every ordered pair is joined by a path of the same exact length `12`. -/
theorem primitiveWindowPath_length
    (source target : CAPWindowClass) :
    (primitiveWindowPath source target).length = 12 := by
  rw [primitiveWindowPath,
    CAPWindowPath.length_append,
    CAPWindowPath.length_append,
    CAPWindowPath.length_append,
    hLoopPath_length]
  have hcanonical :
      (canonicalWindowPath source target).length =
        (pathToH source).length +
          ((hBetweenPath source.2
              (targetParentOrientation target)).length +
            (pathFromH target).length) := by
    rw [canonicalWindowPath,
      CAPWindowPath.length_append,
      CAPWindowPath.length_append]
  have hbound :=
    canonicalWindowPath_length_le_twelve
      source target
  rw [canonicalPaddingLength, hcanonical]
  omega

/--
Explicit primitivity certificate for the oriented source graph: exponent
`12` has a path between every ordered pair of the twenty-four classes.
-/
theorem capWindowGraph_primitiveAt_twelve
    (source target : CAPWindowClass) :
    ∃ path : CAPWindowPath source target,
      path.length = 12 :=
  ⟨primitiveWindowPath source target,
    primitiveWindowPath_length source target⟩

/-! ## Affine homeomorphisms and propagation of interior -/

/-- Every edge affine map is an ambient-plane homeomorphism. -/
def edgeAffineHomeomorph
    (edge : CAPWindowEdge) :
    CAPProjectionPlane ≃ₜ CAPProjectionPlane :=
  (Homeomorph.smulOfNeZero
    etaConjReal
    (ne_of_gt etaConjReal_pos)).trans
  (Homeomorph.addRight
    (edgeInternalTranslation edge))

@[simp] theorem edgeAffineHomeomorph_apply
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane) :
    edgeAffineHomeomorph edge point =
      edgeAffine edge point :=
  rfl

theorem isHomeomorph_edgeAffine
    (edge : CAPWindowEdge) :
    IsHomeomorph (edgeAffine edge) := by
  have hfunctions :
      edgeAffine edge =
        (edgeAffineHomeomorph edge :
          CAPProjectionPlane →
            CAPProjectionPlane) := by
    funext point
    exact (edgeAffineHomeomorph_apply edge point).symm
  rw [hfunctions]
  exact (edgeAffineHomeomorph edge).isHomeomorph

theorem isOpenMap_edgeAffine
    (edge : CAPWindowEdge) :
    IsOpenMap (edgeAffine edge) :=
  (isHomeomorph_edgeAffine edge).isOpenMap

/-- The exact fixed-window equation carries each source window into its edge target. -/
theorem edgeAffine_mem_capInternalWindows
    (edge : CAPWindowEdge)
    {point : CAPProjectionPlane}
    (hpoint :
      point ∈
        capInternalWindows (edgeSource edge)) :
    edgeAffine edge point ∈
      capInternalWindows (edgeTarget edge) := by
  rw [mem_capInternalWindows_iff]
  exact
    ⟨⟨edge, rfl⟩, point, hpoint, rfl⟩

/-- The image of a whole source window lies in its edge target window. -/
theorem edgeAffine_image_subset
    (edge : CAPWindowEdge) :
    edgeAffine edge ''
        (capInternalWindows (edgeSource edge) :
          Set CAPProjectionPlane) ⊆
      (capInternalWindows (edgeTarget edge) :
        Set CAPProjectionPlane) := by
  rintro point ⟨sourcePoint, hsource, rfl⟩
  exact edgeAffine_mem_capInternalWindows
    edge hsource

/--
Nonempty interior propagates through one exact source occurrence.  Openness
comes from the nonzero affine contraction; inclusion comes from the fixed
graph-directed window equation.
-/
theorem interior_nonempty_of_edge
    (edge : CAPWindowEdge)
    (hsource :
      (interior
        (capInternalWindows (edgeSource edge) :
          Set CAPProjectionPlane)).Nonempty) :
    (interior
      (capInternalWindows (edgeTarget edge) :
        Set CAPProjectionPlane)).Nonempty := by
  obtain ⟨point, hpoint⟩ := hsource
  refine ⟨edgeAffine edge point, ?_⟩
  have himageInterior :
      edgeAffine edge ''
          interior
            (capInternalWindows (edgeSource edge) :
              Set CAPProjectionPlane) ⊆
        interior
          (edgeAffine edge ''
            (capInternalWindows (edgeSource edge) :
              Set CAPProjectionPlane)) :=
    (isOpenMap_edgeAffine edge).image_interior_subset _
  have htargetInterior :
      interior
          (edgeAffine edge ''
            (capInternalWindows (edgeSource edge) :
              Set CAPProjectionPlane)) ⊆
        interior
          (capInternalWindows (edgeTarget edge) :
            Set CAPProjectionPlane) :=
    interior_mono (edgeAffine_image_subset edge)
  exact htargetInterior
    (himageInterior ⟨point, hpoint, rfl⟩)

/-- Nonempty interior propagates through every typed source-table path. -/
theorem CAPWindowPath.interior_nonempty
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target)
    (hsource :
      (interior
        (capInternalWindows source :
          Set CAPProjectionPlane)).Nonempty) :
    (interior
      (capInternalWindows target :
        Set CAPProjectionPlane)).Nonempty := by
  induction path with
  | nil =>
      exact hsource
  | cons edge tail ih =>
      exact ih
        (interior_nonempty_of_edge edge hsource)

/--
If one oriented CAP window has nonempty interior, then all twenty-four do.
No seed-interior assertion is made here.
-/
theorem all_capInternalWindows_interior_nonempty_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    ∀ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty := by
  intro target
  exact
    (canonicalWindowPath seed target).interior_nonempty
      hseed

/--
Existence of any seed interior is equivalent, through source-table
primitivity, to nonempty interior of every oriented window.
-/
theorem all_capInternalWindows_interior_nonempty_of_exists
    (hseed :
      ∃ seed : CAPWindowClass,
        (interior
          (capInternalWindows seed :
            Set CAPProjectionPlane)).Nonempty) :
    ∀ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty := by
  obtain ⟨seed, hseed⟩ := hseed
  exact
    all_capInternalWindows_interior_nonempty_of_seed
      seed hseed

end
end CAPWindowPrimitivity
end HatHull
end EEPRH
