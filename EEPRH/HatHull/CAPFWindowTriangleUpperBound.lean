import EEPRH.HatHull.CAPFWindowTriangleVertices
import EEPRH.HatHull.CAPAncestryPhaseCocycle
import EEPRH.HatHull.CAPWindowFiniteCoding

/-!
# A sharp three-support upper certificate for the oriented `F⁰` CAP window

The six-direction certificate in `CAPRegularHexagonUpperBound` is designed
to recover the outer regular hexagon after taking the union of all
twenty-four CAP colours.  On the single `F⁰` component it is deliberately
not sharp: its six half-planes cut out a hexagon.

The three source-derived points `L,R,T` of
`CAPFWindowTriangleVertices` determine three different support directions,
one normal to each side of their equilateral triangle.  This file solves
the discounted Bellman inequalities in exactly those directions for all
twenty-four oriented components.  The result is a finite symbolic
certificate, over `ℚ(η₋,√3)`, whose `F⁰` entry is precisely the three
side bounds of `conv{L,R,T}`.

No raster sample, floating-point comparison, polygon guess, window
convexity, or positive-measure assumption is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowTriangleUpperBound

open scoped Topology
open Set
open Filter
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPAncestryPhaseCocycle
open CAPFWindowTriangleVertices
open CAPWindowFiniteCoding
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/--
Rotation covariance of the exact edge translation, restated locally so that
this sharp certificate is independent of the coarser six-support module.
-/
theorem edgeInternalTranslation_eq_rotated_reference_f0
    (kind : MetaTile)
    (orientation : Fin 6)
    (slot : ChildSlot kind) :
    edgeInternalTranslation
        ⟨(kind, orientation), slot⟩ =
      internalStarRotation orientation
        (capInternalProjection
          (sourceChildDisplacementCoefficient
            kind slot)) := by
  exact
    CAPAncestryPhaseCocycle.capInternalProjection_capXi_pow_mul
      orientation.1
      (sourceChildDisplacementCoefficient
        kind slot)

/-! ## The three exact side-normal functionals -/

/-- Oriented determinant on the internal Euclidean plane. -/
def internalDet
    (left right : CAPProjectionPlane) : ℝ :=
  left.1 * right.2 - left.2 * right.1

/-- Edge vector from the left source vertex to the right source vertex. -/
def f0LeftToRight : CAPProjectionPlane :=
  rightVertex - leftVertex

/-- Edge vector from the left source vertex to the top source vertex. -/
def f0LeftToTop : CAPProjectionPlane :=
  topVertex - leftVertex

/-- Reduced quadratic-field coordinates of the first triangle edge. -/
theorem f0LeftToRight_eq :
    f0LeftToRight =
      ((3 : ℝ) / 2 - 3 * etaConjReal / 2,
        Real.sqrt 3 *
          ((1 : ℝ) / 2 - 3 * etaConjReal / 2)) := by
  ext <;>
    simp [f0LeftToRight, rightVertex, leftVertex,
      rightVertexCoefficient, leftVertexCoefficient,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, capMk] <;>
    ring

/-- Reduced quadratic-field coordinates of the second triangle edge. -/
theorem f0LeftToTop_eq :
    f0LeftToTop =
      (3 * etaConjReal / 2,
        Real.sqrt 3 *
          (1 - 3 * etaConjReal / 2)) := by
  ext <;>
    simp [f0LeftToTop, topVertex, leftVertex,
      topVertexCoefficient, leftVertexCoefficient,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, capMk] <;>
    ring

/--
Three linear support functionals cutting out the source triangle.

* direction `0` is the nonnegativity inequality for the right barycentric
  coordinate;
* direction `1` is the nonnegativity inequality for the top barycentric
  coordinate;
* direction `2` is the inequality that their sum is at most one.
-/
def f0TriangleSupport
    (direction : Fin 3)
    (point : CAPProjectionPlane) : ℝ :=
  ![-internalDet point f0LeftToTop,
    -internalDet f0LeftToRight point,
    internalDet point f0LeftToTop +
      internalDet f0LeftToRight point] direction

theorem f0TriangleSupport_zero
    (direction : Fin 3) :
    f0TriangleSupport direction 0 = 0 := by
  fin_cases direction <;>
    simp [f0TriangleSupport, internalDet]

theorem f0TriangleSupport_add
    (direction : Fin 3)
    (left right : CAPProjectionPlane) :
    f0TriangleSupport direction (left + right) =
      f0TriangleSupport direction left +
        f0TriangleSupport direction right := by
  fin_cases direction <;>
    simp [f0TriangleSupport, internalDet,
      f0LeftToRight, f0LeftToTop] <;>
    ring

theorem f0TriangleSupport_smul
    (direction : Fin 3)
    (scalar : ℝ)
    (point : CAPProjectionPlane) :
    f0TriangleSupport direction (scalar • point) =
      scalar * f0TriangleSupport direction point := by
  fin_cases direction <;>
    simp [f0TriangleSupport, internalDet,
      f0LeftToRight, f0LeftToTop] <;>
    ring

theorem continuous_f0TriangleSupport
    (direction : Fin 3) :
    Continuous (f0TriangleSupport direction) := by
  unfold f0TriangleSupport
  fin_cases direction <;>
    unfold internalDet f0LeftToRight f0LeftToTop <;>
    fun_prop

/-! ## Rotation reduction and exact reference Bellman values -/

/--
An exact coordinate `a+bη₋` used in the finite Bellman table.
-/
def etaConjLinear (a b : ℤ) : ℝ :=
  (a : ℝ) + (b : ℝ) * etaConjReal

/--
The six reference-orientation support functionals obtained from the three
source-triangle side normals and their sixty-degree rotations.

The even entries are the three original functionals.  The odd entries are
the same three functionals after one exact internal-star rotation.
-/
def f0FullTriangleSupport
    (direction : Fin 6)
    (point : CAPProjectionPlane) : ℝ :=
  ![
    f0TriangleSupport 0 point,
    f0TriangleSupport 0 (internalStarRotate60 point),
    f0TriangleSupport 1 point,
    f0TriangleSupport 1 (internalStarRotate60 point),
    f0TriangleSupport 2 point,
    f0TriangleSupport 2 (internalStarRotate60 point)
  ] direction

/--
The reference direction corresponding to a global source-triangle normal in
an oriented component.  The factor two records that the three triangle
normals occupy the even positions in the six-direction reference ledger.
-/
def f0TriangleReferenceDirection
    (orientation : Fin 6)
    (direction : Fin 3) : Fin 6 :=
  ⟨(2 * direction.1 + orientation.1) % 6,
    Nat.mod_lt _ (by decide)⟩

/-- Add a relative child orientation to a six-direction reference. -/
def f0TriangleReferenceShift
    (relativeOrientation direction : Fin 6) : Fin 6 :=
  ⟨(direction.1 + relativeOrientation.1) % 6,
    Nat.mod_lt _ (by decide)⟩

theorem f0TriangleReferenceDirection_addOrientation
    (left right : Fin 6)
    (direction : Fin 3) :
    f0TriangleReferenceDirection
        (addOrientation left right) direction =
      f0TriangleReferenceShift right
        (f0TriangleReferenceDirection left direction) := by
  fin_cases left <;>
    fin_cases right <;>
    fin_cases direction <;> rfl

/--
Exact covariance of the three source-triangle normals under all six
internal-star rotations.  This is the reduction from the twenty-four
oriented component ledger to four reference kinds.
-/
theorem f0TriangleSupport_internalStarRotation
    (orientation : Fin 6)
    (direction : Fin 3)
    (point : CAPProjectionPlane) :
    f0TriangleSupport direction
        (internalStarRotation orientation point) =
      f0FullTriangleSupport
        (f0TriangleReferenceDirection orientation direction)
        point := by
  rcases point with ⟨x, y⟩
  have hsqrt :
      Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hsqrt3 :
      Real.sqrt 3 ^ 3 =
        3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 =
          Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsqrt]
  have hetaSquare :
      etaConjReal ^ 2 =
        3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  have hsqrt4 :
      Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 =
          (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsqrt]; norm_num
  have hsqrt5 :
      Real.sqrt 3 ^ 5 =
        9 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 5 =
          Real.sqrt 3 ^ 4 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [hsqrt4]
  have hsqrt6 :
      Real.sqrt 3 ^ 6 = 27 := by
    calc
      Real.sqrt 3 ^ 6 =
          (Real.sqrt 3 ^ 2) ^ 3 := by ring
      _ = 27 := by rw [hsqrt]; norm_num
  fin_cases orientation <;>
    fin_cases direction <;>
    simp [f0TriangleSupport,
      f0FullTriangleSupport,
      f0TriangleReferenceDirection,
      internalDet, f0LeftToRight_eq, f0LeftToTop_eq,
      internalStarRotation,
      internalStarRotateBy,
      internalStarRotate60,
      Function.iterate_succ_apply',
      contractingCoordinate] <;>
    ring_nf at * <;>
    simp only [hsqrt, hsqrt3, hsqrt4,
      hsqrt5, hsqrt6] at * <;>
    ring

/--
The sharp support ledger in a reference orientation.  Its six entries are
the exact rotation-reduced form of the former `24 × 3` table.
-/
def f0TriangleReferenceSupportValue
    (kind : MetaTile)
    (direction : Fin 6) : ℝ :=
  match kind with
  | H =>
      ![etaConjLinear 0 0,
        etaConjLinear 3 (-6),
        etaConjLinear 3 (-6),
        etaConjLinear 6 (-15),
        etaConjLinear 0 0,
        etaConjLinear 0 0] direction
  | T =>
      ![etaConjLinear 6 (-15),
        etaConjLinear 3 (-9),
        etaConjLinear 12 (-33),
        etaConjLinear 0 0,
        etaConjLinear 3 (-6),
        etaConjLinear 3 (-6)] direction
  | P =>
      ![etaConjLinear 3 (-6),
        etaConjLinear 6 (-15),
        etaConjLinear 0 0,
        etaConjLinear 0 0,
        etaConjLinear 0 0,
        etaConjLinear (-3) 9] direction
  | F =>
      ![etaConjLinear 3 (-6),
        etaConjLinear 3 (-6),
        etaConjLinear 0 0,
        etaConjLinear (-6) 15,
        etaConjLinear (-6) 15,
        etaConjLinear (-3) 9] direction

/-- Euclidean support bound, including the common positive `√3` factor. -/
def f0TriangleComponentSupportBound
    (component : CAPWindowClass)
    (direction : Fin 3) : ℝ :=
  Real.sqrt 3 *
    f0TriangleReferenceSupportValue component.1
      (f0TriangleReferenceDirection component.2 direction)

/-- The three-half-plane component upper region. -/
def f0TriangleComponentUpperRegion
    (component : CAPWindowClass) :
    Set CAPProjectionPlane :=
  {point |
    ∀ direction : Fin 3,
      f0TriangleSupport direction point ≤
        f0TriangleComponentSupportBound component direction}

/-!
The following finite theorem is the exact heart of the certificate.  It
checks the `22 × 6 = 132` reference edge/direction cases against the
authenticated integral occurrence table.  Rotation covariance supplies all
oriented cases.
-/
set_option maxHeartbeats 2500000 in
theorem reference_edge_f0TriangleSupport_Bellman
    (kind : MetaTile)
    (slot : ChildSlot kind)
    (direction : Fin 6) :
    f0FullTriangleSupport direction
          (capInternalProjection
            (sourceChildDisplacementCoefficient
              kind slot)) +
        etaConjReal *
          (Real.sqrt 3 *
            f0TriangleReferenceSupportValue
              kind direction) ≤
      Real.sqrt 3 *
        f0TriangleReferenceSupportValue
          (childType kind slot)
          (f0TriangleReferenceShift
            (sourceChildOrientation kind slot)
            direction) := by
  have hsqrt :
      Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hsqrt3 :
      Real.sqrt 3 ^ 3 =
        3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 =
          Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsqrt]
  have hetaSquare :
      etaConjReal ^ 2 =
        3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  cases kind <;>
    fin_cases slot <;>
    fin_cases direction <;>
    dsimp [f0FullTriangleSupport,
      f0TriangleSupport,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceShift,
      etaConjLinear,
      internalDet,
      internalStarRotate60,
      childType, substitutionWord,
      sourceChildOrientation,
      sourceChildDisplacementCoefficient,
      capQCoefficient, capMk] <;>
    simp only [f0LeftToRight_eq,
      f0LeftToTop_eq] <;>
    norm_num [
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate] <;>
    ring_nf at * <;>
    simp only [hsqrt, hsqrt3, hetaSquare] at * <;>
    (try simp only [etaConjReal_relation] at *) <;>
    (try ring_nf at *) <;>
    nlinarith [etaConjReal_relation,
      etaConjReal_pos,
      etaConjReal_lt_one,
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem edge_f0TriangleSupport_Bellman
    (edge : CAPWindowEdge)
    (direction : Fin 3) :
    f0TriangleSupport direction
          (edgeInternalTranslation edge) +
        etaConjReal *
          f0TriangleComponentSupportBound
            (edgeSource edge) direction ≤
      f0TriangleComponentSupportBound
        (edgeTarget edge) direction := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  rw [edgeInternalTranslation_eq_rotated_reference_f0,
    f0TriangleSupport_internalStarRotation]
  change
    f0FullTriangleSupport
          (f0TriangleReferenceDirection
            orientation direction)
          (capInternalProjection
            (sourceChildDisplacementCoefficient
              kind slot)) +
        etaConjReal *
          (Real.sqrt 3 *
            f0TriangleReferenceSupportValue
              kind
              (f0TriangleReferenceDirection
                orientation direction)) ≤
      Real.sqrt 3 *
        f0TriangleReferenceSupportValue
          (childType kind slot)
          (f0TriangleReferenceDirection
            (addOrientation orientation
              (sourceChildOrientation kind slot))
            direction)
  rw [f0TriangleReferenceDirection_addOrientation]
  exact
    reference_edge_f0TriangleSupport_Bellman
      kind slot
      (f0TriangleReferenceDirection orientation direction)

/-! ## Edge invariance and infinite-address telescoping -/

theorem edgeAffine_mem_f0TriangleComponentUpperRegion
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane)
    (membership :
      point ∈
        f0TriangleComponentUpperRegion
          (edgeSource edge)) :
    edgeAffine edge point ∈
      f0TriangleComponentUpperRegion
        (edgeTarget edge) := by
  intro direction
  rw [edgeAffine, f0TriangleSupport_add,
    f0TriangleSupport_smul]
  calc
    etaConjReal *
          f0TriangleSupport direction point +
        f0TriangleSupport direction
          (edgeInternalTranslation edge) ≤
      etaConjReal *
          f0TriangleComponentSupportBound
            (edgeSource edge) direction +
        f0TriangleSupport direction
          (edgeInternalTranslation edge) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (membership direction)
          etaConjReal_pos.le)
        le_rfl
    _ =
      f0TriangleSupport direction
          (edgeInternalTranslation edge) +
        etaConjReal *
          f0TriangleComponentSupportBound
            (edgeSource edge) direction := by
      ring
    _ ≤
      f0TriangleComponentSupportBound
        (edgeTarget edge) direction :=
      edge_f0TriangleSupport_Bellman edge direction

/--
Every authenticated finite backward word maps the upper region of its
terminal component into the upper region of its initial component.
-/
theorem windowWordAffine_mem_f0TriangleComponentUpperRegion
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (point : CAPProjectionPlane)
    (membership :
      point ∈
        f0TriangleComponentUpperRegion terminal) :
    windowWordAffine word point ∈
      f0TriangleComponentUpperRegion initial := by
  induction word with
  | nil component =>
      simpa [windowWordAffine] using membership
  | @cons depth initial next terminal edge
      target_eq source_eq tail
      inductionHypothesis =>
      change
        edgeAffine edge
            (windowWordAffine tail point) ∈
          f0TriangleComponentUpperRegion initial
      have tailMembership :
          windowWordAffine tail point ∈
            f0TriangleComponentUpperRegion
              (edgeSource edge) := by
        rw [source_eq]
        exact inductionHypothesis membership
      have imageMembership :=
        edgeAffine_mem_f0TriangleComponentUpperRegion
          edge (windowWordAffine tail point)
          tailMembership
      simpa only [target_eq] using imageMembership

theorem f0TriangleReferenceSupportValue_lower
    (kind : MetaTile)
    (direction : Fin 6) :
    (-30 : ℝ) ≤
      f0TriangleReferenceSupportValue kind direction := by
  cases kind <;>
    fin_cases direction <;>
    dsimp [f0TriangleReferenceSupportValue,
      etaConjLinear] <;>
    norm_num at * <;>
    nlinarith [etaConjReal_pos,
      etaConjReal_lt_one]

theorem f0TriangleComponentSupportBound_lower
    (component : CAPWindowClass)
    (direction : Fin 3) :
    -(30 * Real.sqrt 3) ≤
      f0TriangleComponentSupportBound component direction := by
  rw [f0TriangleComponentSupportBound]
  have hsqrtNonneg :
      0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hmul :=
    mul_le_mul_of_nonneg_left
      (f0TriangleReferenceSupportValue_lower
        component.1
        (f0TriangleReferenceDirection
          component.2 direction))
      hsqrtNonneg
  nlinarith

theorem windowAddressPartialSum_f0TriangleSupport_with_residual :
    ∀ (depth : ℕ)
      (address : CAPWindowBackwardAddress)
      (direction : Fin 3),
      f0TriangleSupport direction
          (windowAddressPartialSum depth address) +
          etaConjReal ^ depth *
            f0TriangleComponentSupportBound
              (edgeTarget (address.1 depth)) direction ≤
        f0TriangleComponentSupportBound
          (edgeTarget (address.1 0)) direction := by
  intro depth
  induction depth with
  | zero =>
      intro address direction
      simp [windowAddressPartialSum,
        f0TriangleSupport_zero]
  | succ depth inductionHypothesis =>
      intro address direction
      rw [windowAddressPartialSum_succ_front,
        f0TriangleSupport_add,
        f0TriangleSupport_smul]
      have shiftedBound :=
        inductionHypothesis
          (windowAddressShift address) direction
      have scaledShiftedBound :=
        mul_le_mul_of_nonneg_left
          shiftedBound etaConjReal_pos.le
      have bellman :=
        edge_f0TriangleSupport_Bellman
          (address.1 0) direction
      calc
        (f0TriangleSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              f0TriangleSupport direction
                (windowAddressPartialSum depth
                  (windowAddressShift address))) +
            etaConjReal ^ (depth + 1) *
              f0TriangleComponentSupportBound
                (edgeTarget
                  (address.1 (depth + 1)))
                direction =
          f0TriangleSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              (f0TriangleSupport direction
                  (windowAddressPartialSum depth
                    (windowAddressShift address)) +
                etaConjReal ^ depth *
                  f0TriangleComponentSupportBound
                    (edgeTarget
                      ((windowAddressShift address).1
                        depth))
                    direction) := by
              rw [windowAddressShift_apply, pow_succ']
              ring
        _ ≤
          f0TriangleSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              f0TriangleComponentSupportBound
                (edgeTarget
                  ((windowAddressShift address).1 0))
                direction := by
              exact add_le_add le_rfl
                scaledShiftedBound
        _ =
          f0TriangleSupport direction
              (edgeInternalTranslation
                (address.1 0)) +
            etaConjReal *
              f0TriangleComponentSupportBound
                (edgeSource (address.1 0))
                direction := by
              rw [windowAddressShift_apply,
                ← address.2 0]
        _ ≤
          f0TriangleComponentSupportBound
            (edgeTarget (address.1 0)) direction :=
              bellman

theorem windowAddressPartialSum_f0TriangleSupport_le
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (direction : Fin 3) :
    f0TriangleSupport direction
        (windowAddressPartialSum depth address) ≤
      f0TriangleComponentSupportBound
          (edgeTarget (address.1 0)) direction +
        etaConjReal ^ depth *
          (30 * Real.sqrt 3) := by
  have telescoped :=
    windowAddressPartialSum_f0TriangleSupport_with_residual
      depth address direction
  have terminalLower :=
    f0TriangleComponentSupportBound_lower
      (edgeTarget (address.1 depth)) direction
  have scaledTerminalLower :=
    mul_le_mul_of_nonneg_left terminalLower
      (pow_nonneg etaConjReal_pos.le depth)
  nlinarith

theorem windowAddressPhase_f0TriangleSupport_le
    (address : CAPWindowBackwardAddress)
    (direction : Fin 3) :
    f0TriangleSupport direction
        (windowAddressPhase address) ≤
      f0TriangleComponentSupportBound
        (edgeTarget (address.1 0)) direction := by
  have supportContinuous :
      Tendsto
        (f0TriangleSupport direction)
        (𝓝 (windowAddressPhase address))
        (𝓝
          (f0TriangleSupport direction
            (windowAddressPhase address))) :=
    (continuous_f0TriangleSupport direction).continuousAt
  have supportLimit :
      Tendsto
        (f0TriangleSupport direction ∘
          fun depth =>
            windowAddressPartialSum depth address)
        atTop
        (𝓝
          (f0TriangleSupport direction
            (windowAddressPhase address))) :=
    supportContinuous.comp
      (tendsto_windowAddressPartialSum address)
  have residualLimit :
      Tendsto
        (fun depth =>
          f0TriangleComponentSupportBound
              (edgeTarget (address.1 0)) direction +
            etaConjReal ^ depth *
              (30 * Real.sqrt 3))
        atTop
        (𝓝
          (f0TriangleComponentSupportBound
            (edgeTarget (address.1 0)) direction)) := by
    simpa using
      (tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one
          etaConjReal_pos.le etaConjReal_lt_one).mul_const
            (30 * Real.sqrt 3)))
  exact
    le_of_tendsto_of_tendsto'
      supportLimit residualLimit
      (fun depth => by
        simpa only [Function.comp_apply] using
          windowAddressPartialSum_f0TriangleSupport_le
            depth address direction)

/-! ## The sharp `F⁰` upper inclusion -/

theorem capInternalWindows_subset_f0TriangleComponentUpperRegion
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) ⊆
      f0TriangleComponentUpperRegion target := by
  intro point membership direction
  obtain ⟨address, targetEquation, phaseEquation⟩ :=
    exists_windowAddressPhase_eq_of_mem
      target point membership
  rw [← phaseEquation, ← targetEquation]
  exact
    windowAddressPhase_f0TriangleSupport_le
      address direction

/-- The three exact `F⁰` bounds in their reduced quadratic form. -/
theorem f0TriangleComponentSupportBound_F0
    (direction : Fin 3) :
    f0TriangleComponentSupportBound (F, 0) direction =
      ![
        Real.sqrt 3 * etaConjLinear 3 (-6),
        0,
        Real.sqrt 3 * etaConjLinear (-6) 15
      ] direction := by
  fin_cases direction <;>
    simp [f0TriangleComponentSupportBound,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceDirection,
      etaConjLinear]

/-- Reduced quadratic-field coordinates of the left source vertex. -/
theorem leftVertex_eq :
    leftVertex =
      ((-3 : ℝ) / 2,
        Real.sqrt 3 *
          ((1 : ℝ) / 2 - etaConjReal)) := by
  ext <;>
    simp [leftVertex, leftVertexCoefficient,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, capMk] <;>
    ring

/-- Reduced quadratic-field coordinates of the right source vertex. -/
theorem rightVertex_eq :
    rightVertex =
      (-(3 * etaConjReal) / 2,
        Real.sqrt 3 *
          (1 - 5 * etaConjReal / 2)) := by
  ext <;>
    simp [rightVertex, rightVertexCoefficient,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, capMk] <;>
    ring

/-- Reduced quadratic-field coordinates of the top source vertex. -/
theorem topVertex_eq :
    topVertex =
      ((-3 : ℝ) / 2 + 3 * etaConjReal / 2,
        Real.sqrt 3 *
          (3 / 2 - 5 * etaConjReal / 2)) := by
  ext <;>
    simp [topVertex, topVertexCoefficient,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, capMk] <;>
    ring

/-- Each sharp `F⁰` support bound is attained at the displayed source
vertex opposite the corresponding barycentric coordinate. -/
theorem f0TriangleComponentSupportBound_F0_eq_vertexSupport
    (direction : Fin 3) :
    f0TriangleComponentSupportBound (F, 0) direction =
      f0TriangleSupport direction
        (![leftVertex, leftVertex, rightVertex] direction) := by
  have hsqrt :
      Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hetaSquare :
      etaConjReal ^ 2 =
        3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  fin_cases direction <;>
    simp [f0TriangleComponentSupportBound_F0,
      f0TriangleSupport, etaConjLinear,
      internalDet, f0LeftToRight_eq, f0LeftToTop_eq,
      leftVertex_eq, rightVertex_eq] <;>
    ring_nf at * <;>
    simp only [hsqrt, hetaSquare] at * <;>
    ring

/-! ## Identification of the three half-spaces with the exact triangle -/

/-- The three exact source vertices, packaged as an affine basis of the
internal plane. -/
def f0SourceAffineBasis :
    AffineBasis (Fin 3) ℝ CAPProjectionPlane where
  toFun := f0SourceVertexFamily
  ind' := f0SourceVertexFamily_affineIndependent
  tot' := f0SourceVertexFamily_affineSpan_eq_top

@[simp] theorem f0SourceAffineBasis_apply
    (index : Fin 3) :
    f0SourceAffineBasis index =
      f0SourceVertexFamily index :=
  rfl

/-- The oriented source-triangle determinant is strictly positive. -/
theorem f0VertexDeterminant_pos :
    0 < f0VertexDeterminant := by
  rw [f0VertexDeterminant_eq]
  exact mul_pos
    (Real.sqrt_pos.2 (by norm_num))
    (by nlinarith [one_third_lt_etaConjReal])

/-- Match a barycentric coordinate with the opposite side functional. -/
def f0BarycentricDirection
    (index : Fin 3) : Fin 3 :=
  ![2, 0, 1] index

/-- The side functional, viewed as an honest linear map. -/
def f0TriangleSupportLinear
    (direction : Fin 3) :
    CAPProjectionPlane →ₗ[ℝ] ℝ where
  toFun := f0TriangleSupport direction
  map_add' := f0TriangleSupport_add direction
  map_smul' := f0TriangleSupport_smul direction

@[simp] theorem f0TriangleSupportLinear_apply
    (direction : Fin 3)
    (point : CAPProjectionPlane) :
    f0TriangleSupportLinear direction point =
      f0TriangleSupport direction point :=
  rfl

/--
The candidate barycentric coordinate obtained by taking signed distance from
the opposite side and dividing by the common oriented area determinant.
-/
def f0BarycentricCandidate
    (index : Fin 3) :
    CAPProjectionPlane →ᵃ[ℝ] ℝ where
  toFun := fun point =>
    (f0TriangleComponentSupportBound
          (F, 0) (f0BarycentricDirection index) -
        f0TriangleSupport
          (f0BarycentricDirection index) point) /
      f0VertexDeterminant
  linear :=
    (-f0VertexDeterminant⁻¹) •
      f0TriangleSupportLinear
        (f0BarycentricDirection index)
  map_vadd' := by
    intro point vector
    change
      (f0TriangleComponentSupportBound
            (F, 0) (f0BarycentricDirection index) -
          f0TriangleSupport
            (f0BarycentricDirection index)
            (vector + point)) /
          f0VertexDeterminant =
        ((-f0VertexDeterminant⁻¹) *
            f0TriangleSupport
              (f0BarycentricDirection index)
              vector) +
          (f0TriangleComponentSupportBound
                (F, 0) (f0BarycentricDirection index) -
              f0TriangleSupport
                (f0BarycentricDirection index)
                point) /
            f0VertexDeterminant
    rw [f0TriangleSupport_add]
    field_simp [f0VertexDeterminant_ne_zero]
    ring

@[simp] theorem f0BarycentricCandidate_apply
    (index : Fin 3)
    (point : CAPProjectionPlane) :
    f0BarycentricCandidate index point =
      (f0TriangleComponentSupportBound
            (F, 0) (f0BarycentricDirection index) -
          f0TriangleSupport
            (f0BarycentricDirection index) point) /
        f0VertexDeterminant :=
  rfl

/--
The side-distance formula is exactly the corresponding affine-basis
coordinate, not merely a proportional support function.
-/
theorem f0SourceAffineBasis_coord_eq_candidate
    (index : Fin 3) :
    f0SourceAffineBasis.coord index =
      f0BarycentricCandidate index := by
  apply AffineMap.ext_on
    f0SourceVertexFamily_affineSpan_eq_top
  intro point membership
  rcases membership with ⟨vertexIndex, rfl⟩
  fin_cases index <;>
    fin_cases vertexIndex <;>
    simp only [← f0SourceAffineBasis_apply] <;>
    rw [f0SourceAffineBasis.coord_apply] <;>
    rw [f0SourceAffineBasis_apply] <;>
    simp only [f0BarycentricCandidate_apply] <;>
    rw [f0TriangleComponentSupportBound_F0_eq_vertexSupport] <;>
    simp [f0SourceVertexFamily,
      f0BarycentricDirection,
      f0TriangleSupport, internalDet,
      f0LeftToRight, f0LeftToTop,
      f0VertexDeterminant] <;>
    apply (eq_div_iff
      f0VertexDeterminant_ne_zero).2 <;>
    unfold f0VertexDeterminant <;>
    ring

theorem f0SourceAffineBasis_coord_eq
    (index : Fin 3)
    (point : CAPProjectionPlane) :
    f0SourceAffineBasis.coord index point =
      (f0TriangleComponentSupportBound
            (F, 0) (f0BarycentricDirection index) -
          f0TriangleSupport
            (f0BarycentricDirection index) point) /
        f0VertexDeterminant := by
  rw [f0SourceAffineBasis_coord_eq_candidate]
  rfl

/--
The three exact Bellman half-spaces for `F⁰` are precisely the convex hull of
the source-derived vertices.
-/
theorem f0TriangleComponentUpperRegion_F0_eq_convexHull :
    f0TriangleComponentUpperRegion (F, 0) =
      convexHull ℝ f0SourceTriangle := by
  rw [← f0SourceVertexFamily_range]
  change
    f0TriangleComponentUpperRegion (F, 0) =
      convexHull ℝ (Set.range f0SourceAffineBasis)
  rw [f0SourceAffineBasis.convexHull_eq_nonneg_coord]
  ext point
  constructor
  · intro membership index
    rw [f0SourceAffineBasis_coord_eq]
    exact div_nonneg
      (sub_nonneg.mpr
        (membership (f0BarycentricDirection index)))
      f0VertexDeterminant_pos.le
  · intro membership direction
    have coordinateNonnegative :=
      membership
        (![1, 2, 0] direction : Fin 3)
    rw [f0SourceAffineBasis_coord_eq] at coordinateNonnegative
    have directionIdentity :
        f0BarycentricDirection
            (![1, 2, 0] direction : Fin 3) =
          direction := by
      fin_cases direction <;> rfl
    rw [directionIdentity] at coordinateNonnegative
    have numeratorNonnegative :
        0 ≤
          f0TriangleComponentSupportBound
              (F, 0) direction -
            f0TriangleSupport direction point := by
      calc
        0 ≤
            ((f0TriangleComponentSupportBound
                  (F, 0) direction -
                f0TriangleSupport direction point) /
              f0VertexDeterminant) *
              f0VertexDeterminant :=
          mul_nonneg coordinateNonnegative
            f0VertexDeterminant_pos.le
        _ =
            f0TriangleComponentSupportBound
                (F, 0) direction -
              f0TriangleSupport direction point := by
          exact div_mul_cancel₀ _
            f0VertexDeterminant_ne_zero
    exact sub_nonneg.mp numeratorNonnegative

/--
The canonical `F⁰` window is contained in the exact filled source triangle.
-/
theorem capInternalWindows_F0_subset_sourceTriangleConvexHull :
    (capInternalWindows (F, 0) :
        Set CAPProjectionPlane) ⊆
      convexHull ℝ f0SourceTriangle := by
  rw [← f0TriangleComponentUpperRegion_F0_eq_convexHull]
  exact
    capInternalWindows_subset_f0TriangleComponentUpperRegion
      (F, 0)

/--
Although the remaining reverse *set* inclusion is the filled-triangle
problem, the convex geometry is already completely determined: the canonical
`F⁰` window and the source triangle have exactly the same convex hull.

The forward direction is the sharp Bellman certificate above.  The reverse
direction uses the three independently coded source vertices, each of which
is already proved to lie in the canonical attractor.
-/
theorem convexHull_capInternalWindows_F0_eq_sourceTriangle :
    convexHull ℝ
        (capInternalWindows (F, 0) :
          Set CAPProjectionPlane) =
      convexHull ℝ f0SourceTriangle := by
  apply Set.Subset.antisymm
  · exact
      convexHull_min
        capInternalWindows_F0_subset_sourceTriangleConvexHull
        (convex_convexHull ℝ f0SourceTriangle)
  · exact
      convexHull_mono f0SourceTriangle_subset_window

/--
Every canonical `F⁰` internal-window point satisfies the three exact side
inequalities of the source-derived triangle.
-/
theorem capInternalWindows_F0_subset_triangleHalfspaces :
    (capInternalWindows (F, 0) :
        Set CAPProjectionPlane) ⊆
      f0TriangleComponentUpperRegion (F, 0) :=
  capInternalWindows_subset_f0TriangleComponentUpperRegion (F, 0)

end

end CAPFWindowTriangleUpperBound
end HatHull
end EEPRH
