import EEPRH.HatHull.CAPFWindowReturnAttractorUniqueness
import EEPRH.HatHull.CAPFWindowTriangleReturnCover
import EEPRH.HatHull.CAPFWindowFirstReturnTopology
import EEPRH.HatHull.CAPWindowFiniteCoefficientCoding

/-!
# Exact barycentric audit of the `F⁰` first-return triangle attractor

This file studies the remaining candidate identity

`closedHutchinson firstReturnAffine sourceT = sourceT`

directly in the affine basis of the exact source triangle.  The first finite
test is the apparent depth-one/depth-three overlap singled out by the literal
CAP source table.
-/

namespace EEPRH.HatHull.CAPFWindowFirstReturnTriangleFixedPoint

open Set
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowFiniteCoefficientCoding
open CAPWindowContactScaffold
open CAPAncestryPhaseCocycle
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowReturnAttractorUniqueness
open CAPFWindowTriangleReturnCover
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

def f1Slot0Edge : CAPWindowEdge :=
  ⟨(F, 1), ⟨0, by decide⟩⟩

def h5Slot7Edge : CAPWindowEdge :=
  ⟨(H, 5), ⟨7, by decide⟩⟩

def f0Slot1Edge : CAPWindowEdge :=
  ⟨(F, 0), ⟨1, by decide⟩⟩

@[simp] theorem f1Slot0Edge_source :
    edgeSource f1Slot0Edge = (F, 1) :=
  rfl

@[simp] theorem f1Slot0Edge_target :
    edgeTarget f1Slot0Edge = (F, 0) := by
  decide

@[simp] theorem h5Slot7Edge_source :
    edgeSource h5Slot7Edge = (H, 5) :=
  rfl

@[simp] theorem h5Slot7Edge_target :
    edgeTarget h5Slot7Edge = (F, 1) := by
  decide

@[simp] theorem f0Slot1Edge_source :
    edgeSource f0Slot1Edge = (F, 0) :=
  rfl

@[simp] theorem f0Slot1Edge_target :
    edgeTarget f0Slot1Edge = (H, 5) := by
  decide

def f0Slot1FirstPassage :
    CAPF0FirstPassageWord 1 (H, 5) :=
  .finish f0Slot1Edge
    f0Slot1Edge_target f0Slot1Edge_source

def h5Slot7FirstPassage :
    CAPF0FirstPassageWord 2 (F, 1) :=
  .step (next := (H, 5)) h5Slot7Edge
    h5Slot7Edge_target h5Slot7Edge_source
    (by decide) f0Slot1FirstPassage

/--
The literal depth-three first return

`F¹ slot 0 ; H⁵ slot 7 ; F⁰ slot 1`

in the head-to-tail order used by `windowWordAffine`.
-/
def depthThreeF1H5Passage :
    CAPF0FirstPassageWord 3 (F, 0) :=
  .step (next := (F, 1)) f1Slot0Edge
    f1Slot0Edge_target f1Slot0Edge_source
    (by decide) h5Slot7FirstPassage

def depthThreeF1H5Return : CAPF0FirstReturnWord :=
  ⟨3, depthThreeF1H5Passage⟩

theorem depthThreeF1H5Return_coefficientCode :
    windowWordCoefficient
        (firstReturnFiniteWord depthThreeF1H5Return) =
      capMk (-3) 6 12 (-33) := by
  decide

theorem depthThreeF1H5Return_windowWordCode :
    windowWordCode
        (firstReturnFiniteWord depthThreeF1H5Return) =
      capInternalProjection
        (capMk (-3) 6 12 (-33)) := by
  rw [← capInternalProjection_windowWordCoefficient,
    depthThreeF1H5Return_coefficientCode]

private theorem etaConjReal_pow_two :
    etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
  nlinarith [etaConjReal_relation]

private theorem etaConjReal_pow_three :
    etaConjReal ^ 3 = 8 * etaConjReal - 3 := by
  have h2 :
      etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  calc
    etaConjReal ^ 3 =
        etaConjReal * etaConjReal ^ 2 := by ring
    _ = etaConjReal * (3 * etaConjReal - 1) := by rw [h2]
    _ = 8 * etaConjReal - 3 := by nlinarith [h2]

private theorem etaConjReal_pow_four :
    etaConjReal ^ 4 = 21 * etaConjReal - 8 := by
  calc
    etaConjReal ^ 4 =
        etaConjReal * etaConjReal ^ 3 := by ring
    _ = etaConjReal * (8 * etaConjReal - 3) := by
      rw [etaConjReal_pow_three]
    _ = 21 * etaConjReal - 8 := by
      nlinarith [etaConjReal_pow_two]

private theorem etaConjReal_pow_five :
    etaConjReal ^ 5 = 55 * etaConjReal - 21 := by
  calc
    etaConjReal ^ 5 =
        etaConjReal * etaConjReal ^ 4 := by ring
    _ = etaConjReal * (21 * etaConjReal - 8) := by
      rw [etaConjReal_pow_four]
    _ = 55 * etaConjReal - 21 := by
      nlinarith [etaConjReal_pow_two]

/--
Exact lower barycentric vector of the authenticated depth-three word.

In particular, this corrects the provisional `/11` vector: that vector is
not the image of this typed return in the head-to-tail composition order.
-/
theorem depthThreeF1H5Return_lower
    (index : Fin 3) :
    firstReturnBarycentricLower
        index depthThreeF1H5Return =
      ![3 - 7 * etaConjReal,
        -1 + 3 * etaConjReal,
        2 - 4 * etaConjReal] index := by
  fin_cases index <;>
    rw [firstReturnBarycentricLower,
      depthThreeF1H5Return_windowWordCode,
      div_eq_iff f0VertexDeterminant_ne_zero,
      f0VertexDeterminant_eq] <;>
    simp [depthThreeF1H5Return,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      leftVertex,
      rightVertex,
      topVertex,
      leftVertexCoefficient,
      rightVertexCoefficient,
      topVertexCoefficient,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency] <;>
    ring_nf <;>
    (try rw [etaConjReal_pow_five]) <;>
    ring_nf <;>
    (try rw [etaConjReal_pow_four]) <;>
    ring_nf <;>
    (try rw [etaConjReal_pow_three]) <;>
    ring_nf <;>
    rw [etaConjReal_pow_two] <;>
    ring_nf <;>
    rw [etaConjReal_pow_two] <;>
    ring

/-- The immediate `F⁰` self-return, used to audit the alleged overlap. -/
def depthOneF0LoopPassage :
    CAPF0FirstPassageWord 1 (F, 0) :=
  .finish f0LoopEdge
    f0LoopEdge_target f0LoopEdge_source

def depthOneF0LoopReturn : CAPF0FirstReturnWord :=
  ⟨1, depthOneF0LoopPassage⟩

theorem depthOneF0LoopReturn_coefficientCode :
    windowWordCoefficient
        (firstReturnFiniteWord depthOneF0LoopReturn) =
      capMk (-1) 2 2 (-7) := by
  decide

theorem depthOneF0LoopReturn_windowWordCode :
    windowWordCode
        (firstReturnFiniteWord depthOneF0LoopReturn) =
      capInternalProjection
        (capMk (-1) 2 2 (-7)) := by
  rw [← capInternalProjection_windowWordCoefficient,
    depthOneF0LoopReturn_coefficientCode]

/-- Exact lower barycentric vector of the immediate loop. -/
theorem depthOneF0LoopReturn_lower
    (index : Fin 3) :
    firstReturnBarycentricLower
        index depthOneF0LoopReturn =
      ![0, 0, 1 - etaConjReal] index := by
  fin_cases index <;>
    rw [firstReturnBarycentricLower,
      depthOneF0LoopReturn_windowWordCode,
      div_eq_iff f0VertexDeterminant_ne_zero,
      f0VertexDeterminant_eq] <;>
    simp [depthOneF0LoopReturn,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      leftVertex,
      rightVertex,
      topVertex,
      leftVertexCoefficient,
      rightVertexCoefficient,
      topVertexCoefficient,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency] <;>
    ring_nf <;>
    (try rw [etaConjReal_pow_three]) <;>
    ring_nf <;>
    rw [etaConjReal_pow_two] <;>
    ring_nf <;>
    rw [etaConjReal_pow_two] <;>
    ring

/--
The alleged depth-one/depth-three overlap is impossible.  The corrected
vectors satisfy the sharp max-barrier inequality, so even the closed
triangles are separated by a positive barycentric gap.
-/
theorem depthOne_depthThree_interiors_disjoint :
    Disjoint
      (interior
        (firstReturnTriangle depthOneF0LoopReturn))
      (interior
        (firstReturnTriangle depthThreeF1H5Return)) := by
  apply
    firstReturnTriangle_interiors_disjoint_of_sum_max_lower
  simp only [Fin.sum_univ_succ]
  norm_num
  rw [depthOneF0LoopReturn_lower,
    depthOneF0LoopReturn_lower,
    depthOneF0LoopReturn_lower,
    depthThreeF1H5Return_lower,
    depthThreeF1H5Return_lower,
    depthThreeF1H5Return_lower]
  change
    1 ≤
      max 0 (3 - 7 * etaConjReal) +
        (max 0 (-1 + 3 * etaConjReal) +
          max (1 - etaConjReal)
            (2 - 4 * etaConjReal))
  have hthreeMinusSevenEta :
      0 < 3 - 7 * etaConjReal := by
    nlinarith [etaConjReal_relation,
      etaConjReal_pos, etaConjReal_lt_one]
  have hthreeEtaMinusOne :
      0 < -1 + 3 * etaConjReal := by
    nlinarith [one_third_lt_etaConjReal]
  have hthird :
      2 - 4 * etaConjReal < 1 - etaConjReal := by
    nlinarith [one_third_lt_etaConjReal]
  rw [max_eq_right hthreeMinusSevenEta.le,
    max_eq_right hthreeEtaMinusOne.le,
    max_eq_left hthird.le]
  nlinarith [etaConjReal_relation,
    etaConjReal_pos, etaConjReal_lt_one]

/-! ## Exact remaining fixed-point interface -/

/--
The scalar packing statement left after passing completely to the affine
basis of the source triangle.

It contains no topology, measure, attractor, or planar-set language: every
distinct pair of authenticated first-return words must have coordinatewise
lower barriers whose maxima have total mass at least one.
-/
def FirstReturnBarycentricPacking : Prop :=
  ∀ left right : CAPF0FirstReturnWord,
    left ≠ right →
      1 ≤
        ∑ index : Fin 3,
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right)

/-- The scalar packing statement gives the full all-depth interior
separation theorem. -/
theorem firstReturnInteriorSeparation_of_barycentricPacking
    (hpacking : FirstReturnBarycentricPacking) :
    FirstReturnInteriorSeparation := by
  intro left right hne
  exact
    firstReturnTriangle_interiors_disjoint_of_sum_max_lower
      left right (hpacking left right hne)

/--
The remaining scalar packing inequality is sufficient for the literal
source-triangle fixed-point identity.
-/
theorem firstReturnHutchinson_sourceT_fixed_of_barycentricPacking
    (hpacking : FirstReturnBarycentricPacking) :
    firstReturnHutchinson sourceT = sourceT := by
  change
    closure
        (⋃ word : CAPF0FirstReturnWord,
          firstReturnTriangle word) =
      sourceT
  exact
    denseFirstReturnTriangleCover_of_measure
      (firstReturnInteriorSeparation_of_barycentricPacking
        hpacking)

/--
Consequently, the scalar packing inequality identifies the source triangle
with the actual `F⁰` CAP window by compact-attractor uniqueness.
-/
theorem sourceT_eq_f0_of_barycentricPacking
    (hpacking : FirstReturnBarycentricPacking) :
    sourceT =
      (capInternalWindows f0WindowClass :
        Set CAPProjectionPlane) := by
  apply compact_firstReturn_fixedPoint_eq_f0
  · exact sourceT_compact
  · exact sourceT_nonempty
  · exact
      firstReturnHutchinson_sourceT_fixed_of_barycentricPacking
        hpacking

end

end EEPRH.HatHull.CAPFWindowFirstReturnTriangleFixedPoint
