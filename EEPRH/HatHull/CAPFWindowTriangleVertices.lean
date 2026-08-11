import EEPRH.HatHull.CAPWindowSeedInteriorCertificate
import EEPRH.HatHull.CAPWindowContactScaffold
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Three exact source-derived vertices in the oriented `F⁰` CAP window

The published CAP window picture says that the six oriented `F` windows are
regular triangles.  A raster picture is not a proof of that assertion.
This file instead extracts three exact points directly from eventually
constant backward source-table addresses:

* the fixed `H⁰ → H⁰` address, followed by `H⁰ → F⁰`;
* the fixed `H⁴ → H⁴` address, followed by
  `H⁴ → F⁴ → F⁰`; and
* the fixed `F⁰ → F⁰` address.

Their CAP coefficients are respectively

`capMk (-1) (-1) (-1) 2`,
`capMk 1 (-4) (-2) 5`, and
`capMk 0 (-1) (-3) 5`.

The file proves symbolically that all three star projections belong to the
canonical `F⁰` internal window.  It does not infer convexity from the three
vertices and therefore does not yet prove that the triangle between them is
contained in the window.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowTriangleVertices

open Set
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowPrimitivity
open CAPWindowContactScaffold
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## A generic exact fixed point of one affine edge -/

/-- The unique fixed point of the scalar affine map carried by an edge. -/
def edgeFixedPoint
    (edge : CAPWindowEdge) : CAPProjectionPlane :=
  (1 - etaConjReal)⁻¹ •
    edgeInternalTranslation edge

theorem one_sub_etaConjReal_ne_zero :
    (1 - etaConjReal) ≠ 0 :=
  sub_ne_zero.mpr (ne_of_gt etaConjReal_lt_one)

/-- The displayed point is fixed by its affine edge map. -/
theorem edgeAffine_edgeFixedPoint
    (edge : CAPWindowEdge) :
    edgeAffine edge (edgeFixedPoint edge) =
      edgeFixedPoint edge := by
  rw [edgeAffine, edgeFixedPoint]
  rw [smul_smul]
  calc
    (etaConjReal * (1 - etaConjReal)⁻¹) •
          edgeInternalTranslation edge +
        edgeInternalTranslation edge =
      (etaConjReal * (1 - etaConjReal)⁻¹) •
          edgeInternalTranslation edge +
        (1 : ℝ) • edgeInternalTranslation edge := by
          rw [one_smul]
    _ =
      (etaConjReal * (1 - etaConjReal)⁻¹ + 1) •
        edgeInternalTranslation edge := by
          rw [add_smul]
    _ =
      (1 - etaConjReal)⁻¹ •
        edgeInternalTranslation edge := by
          congr 1
          field_simp [one_sub_etaConjReal_ne_zero]
          ring

/-- A nonzero scalar contraction has only one affine fixed point. -/
theorem eq_edgeFixedPoint_of_fixed
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane)
    (hpoint :
      edgeAffine edge point = point) :
    point = edgeFixedPoint edge := by
  have hscale :
      (1 - etaConjReal) • point =
        edgeInternalTranslation edge := by
    rw [sub_smul, one_smul]
    rw [sub_eq_iff_eq_add]
    rw [edgeAffine] at hpoint
    simpa [add_comm] using hpoint.symm
  have hrecover :
      (1 - etaConjReal)⁻¹ •
          ((1 - etaConjReal) • point) =
        point := by
    rw [← mul_smul]
    simp [one_sub_etaConjReal_ne_zero]
  rw [← hrecover, hscale]
  rfl

/-- The constant backward address supplied by one source-table self-loop. -/
def constantLoopAddress
    (edge : CAPWindowEdge)
    (hloop : edgeSource edge = edgeTarget edge) :
    CAPWindowBackwardAddress :=
  ⟨fun _ => edge, by
    intro depth
    exact hloop⟩

@[simp] theorem windowAddressShift_constantLoopAddress
    (edge : CAPWindowEdge)
    (hloop : edgeSource edge = edgeTarget edge) :
    windowAddressShift
        (constantLoopAddress edge hloop) =
      constantLoopAddress edge hloop := by
  apply Subtype.ext
  rfl

/--
The constant backward edge code is exactly the elementary affine fixed
point.
-/
theorem windowAddressPhase_constantLoopAddress
    (edge : CAPWindowEdge)
    (hloop : edgeSource edge = edgeTarget edge) :
    windowAddressPhase
        (constantLoopAddress edge hloop) =
      edgeFixedPoint edge := by
  apply eq_edgeFixedPoint_of_fixed edge
  have hcocycle :=
    windowAddressPhase_cocycle
      (constantLoopAddress edge hloop)
  rw [windowAddressShift_constantLoopAddress] at hcocycle
  exact hcocycle.symm

/-- The fixed point of a typed self-loop lies in its target window. -/
theorem edgeFixedPoint_mem_of_loop
    (edge : CAPWindowEdge)
    (hloop : edgeSource edge = edgeTarget edge) :
    edgeFixedPoint edge ∈
      capInternalWindows (edgeTarget edge) := by
  rw [← windowAddressPhase_constantLoopAddress edge hloop]
  exact
    windowAddressPhase_mem_capInternalWindows
      (constantLoopAddress edge hloop)

/-! ## The three exact eventual-periodic addresses -/

def hSlot0 : ChildSlot H :=
  ⟨0, by decide⟩

def hSlot5 : ChildSlot H :=
  ⟨5, by decide⟩

def fSlot4 : ChildSlot F :=
  ⟨4, by decide⟩

def fSlot5 : ChildSlot F :=
  ⟨5, by decide⟩

def h0LoopEdge : CAPWindowEdge :=
  ⟨(H, 0), hSlot0⟩

def h4LoopEdge : CAPWindowEdge :=
  ⟨(H, 4), hSlot0⟩

def f0LoopEdge : CAPWindowEdge :=
  ⟨(F, 0), fSlot4⟩

def h0ToF0Edge : CAPWindowEdge :=
  ⟨(H, 0), hSlot5⟩

def h4ToF4Edge : CAPWindowEdge :=
  ⟨(H, 4), hSlot5⟩

def f4ToF0Edge : CAPWindowEdge :=
  ⟨(F, 4), fSlot5⟩

@[simp] theorem h0LoopEdge_source :
    edgeSource h0LoopEdge = (H, 0) := rfl

@[simp] theorem h0LoopEdge_target :
    edgeTarget h0LoopEdge = (H, 0) := by
  decide

@[simp] theorem h4LoopEdge_source :
    edgeSource h4LoopEdge = (H, 4) := rfl

@[simp] theorem h4LoopEdge_target :
    edgeTarget h4LoopEdge = (H, 4) := by
  decide

@[simp] theorem f0LoopEdge_source :
    edgeSource f0LoopEdge = (F, 0) := rfl

@[simp] theorem f0LoopEdge_target :
    edgeTarget f0LoopEdge = (F, 0) := by
  decide

@[simp] theorem h0ToF0Edge_source :
    edgeSource h0ToF0Edge = (H, 0) := rfl

@[simp] theorem h0ToF0Edge_target :
    edgeTarget h0ToF0Edge = (F, 0) := by
  decide

@[simp] theorem h4ToF4Edge_source :
    edgeSource h4ToF4Edge = (H, 4) := rfl

@[simp] theorem h4ToF4Edge_target :
    edgeTarget h4ToF4Edge = (F, 4) := by
  decide

@[simp] theorem f4ToF0Edge_source :
    edgeSource f4ToF0Edge = (F, 4) := rfl

@[simp] theorem f4ToF0Edge_target :
    edgeTarget f4ToF0Edge = (F, 0) := by
  decide

/-! ## Exact integral coefficient representatives -/

def h0CoreCoefficient : CAPCoeff :=
  capMk (-2) 1 1 1

def h4CoreCoefficient : CAPCoeff :=
  capMk 1 1 1 (-2)

def leftVertexCoefficient : CAPCoeff :=
  capMk (-1) (-1) (-1) 2

def rightVertexCoefficient : CAPCoeff :=
  capMk 1 (-4) (-2) 5

def topVertexCoefficient : CAPCoeff :=
  capMk 0 (-1) (-3) 5

def leftVertex : CAPProjectionPlane :=
  capInternalProjection leftVertexCoefficient

def rightVertex : CAPProjectionPlane :=
  capInternalProjection rightVertexCoefficient

def topVertex : CAPProjectionPlane :=
  capInternalProjection topVertexCoefficient

/-! ## Source-table coefficient identities -/

theorem h0CoreCoefficient_fixed :
    capInflate h0CoreCoefficient +
        edgeCoefficientTranslation h0LoopEdge =
      h0CoreCoefficient := by
  decide

theorem h4CoreCoefficient_fixed :
    capInflate h4CoreCoefficient +
        edgeCoefficientTranslation h4LoopEdge =
      h4CoreCoefficient := by
  decide

theorem topVertexCoefficient_fixed :
    capInflate topVertexCoefficient +
        edgeCoefficientTranslation f0LoopEdge =
      topVertexCoefficient := by
  decide

theorem h0CoreCoefficient_exit :
    capInflate h0CoreCoefficient +
        edgeCoefficientTranslation h0ToF0Edge =
      leftVertexCoefficient := by
  decide

theorem h4CoreCoefficient_first_exit :
    capInflate h4CoreCoefficient +
        edgeCoefficientTranslation h4ToF4Edge =
      capMk (-1) 2 2 (-1) := by
  decide

theorem h4CoreCoefficient_second_exit :
    capInflate (capMk (-1) 2 2 (-1)) +
        edgeCoefficientTranslation f4ToF0Edge =
      rightVertexCoefficient := by
  decide

/-! ## Exact membership of all three vertices -/

theorem capInternalProjection_h0CoreCoefficient :
    capInternalProjection h0CoreCoefficient =
      edgeFixedPoint h0LoopEdge := by
  apply eq_edgeFixedPoint_of_fixed
  rw [edgeAffine]
  change
    etaConjReal • capInternalProjection h0CoreCoefficient +
        capInternalProjection
          (edgeCoefficientTranslation h0LoopEdge) =
      capInternalProjection h0CoreCoefficient
  rw [← capInternalProjection_inflate, ← map_add,
    h0CoreCoefficient_fixed]

theorem capInternalProjection_h4CoreCoefficient :
    capInternalProjection h4CoreCoefficient =
      edgeFixedPoint h4LoopEdge := by
  apply eq_edgeFixedPoint_of_fixed
  rw [edgeAffine]
  change
    etaConjReal • capInternalProjection h4CoreCoefficient +
        capInternalProjection
          (edgeCoefficientTranslation h4LoopEdge) =
      capInternalProjection h4CoreCoefficient
  rw [← capInternalProjection_inflate, ← map_add,
    h4CoreCoefficient_fixed]

theorem topVertex_eq_edgeFixedPoint :
    topVertex = edgeFixedPoint f0LoopEdge := by
  apply eq_edgeFixedPoint_of_fixed
  rw [edgeAffine, topVertex]
  change
    etaConjReal • capInternalProjection topVertexCoefficient +
        capInternalProjection
          (edgeCoefficientTranslation f0LoopEdge) =
      capInternalProjection topVertexCoefficient
  rw [← capInternalProjection_inflate, ← map_add,
    topVertexCoefficient_fixed]

theorem leftVertex_mem :
    leftVertex ∈ capInternalWindows (F, 0) := by
  have hcore :
      capInternalProjection h0CoreCoefficient ∈
        capInternalWindows (H, 0) := by
    rw [capInternalProjection_h0CoreCoefficient]
    simpa using
      edgeFixedPoint_mem_of_loop h0LoopEdge
        (by simp)
  have hexit :=
    edgeAffine_mem_capInternalWindows
      h0ToF0Edge hcore
  have hvertex :
      edgeAffine h0ToF0Edge
          (capInternalProjection h0CoreCoefficient) =
        leftVertex := by
    rw [edgeAffine, leftVertex]
    change
      etaConjReal • capInternalProjection h0CoreCoefficient +
          capInternalProjection
            (edgeCoefficientTranslation h0ToF0Edge) =
        capInternalProjection leftVertexCoefficient
    rw [← capInternalProjection_inflate, ← map_add,
      h0CoreCoefficient_exit]
  rw [hvertex] at hexit
  exact hexit

theorem rightVertex_mem :
    rightVertex ∈ capInternalWindows (F, 0) := by
  have hcore :
      capInternalProjection h4CoreCoefficient ∈
        capInternalWindows (H, 4) := by
    rw [capInternalProjection_h4CoreCoefficient]
    simpa using
      edgeFixedPoint_mem_of_loop h4LoopEdge
        (by simp)
  have hfirst :=
    edgeAffine_mem_capInternalWindows
      h4ToF4Edge hcore
  have hsecond :=
    edgeAffine_mem_capInternalWindows
      f4ToF0Edge hfirst
  have hfirstVertex :
      edgeAffine h4ToF4Edge
          (capInternalProjection h4CoreCoefficient) =
        capInternalProjection (capMk (-1) 2 2 (-1)) := by
    rw [edgeAffine]
    change
      etaConjReal • capInternalProjection h4CoreCoefficient +
          capInternalProjection
            (edgeCoefficientTranslation h4ToF4Edge) =
        capInternalProjection (capMk (-1) 2 2 (-1))
    rw [← capInternalProjection_inflate, ← map_add,
      h4CoreCoefficient_first_exit]
  have hsecondVertex :
      edgeAffine f4ToF0Edge
          (capInternalProjection (capMk (-1) 2 2 (-1))) =
        rightVertex := by
    rw [edgeAffine, rightVertex]
    change
      etaConjReal •
            capInternalProjection (capMk (-1) 2 2 (-1)) +
          capInternalProjection
            (edgeCoefficientTranslation f4ToF0Edge) =
        capInternalProjection rightVertexCoefficient
    rw [← capInternalProjection_inflate, ← map_add,
      h4CoreCoefficient_second_exit]
  rw [hfirstVertex] at hfirst
  rw [hfirstVertex, hsecondVertex] at hsecond
  exact hsecond

theorem topVertex_mem :
    topVertex ∈ capInternalWindows (F, 0) := by
  rw [topVertex_eq_edgeFixedPoint]
  simpa using
    edgeFixedPoint_mem_of_loop f0LoopEdge
      (by simp)

/-! ## Exact nondegeneracy -/

/-- Twice the oriented Euclidean area of the three source-derived points. -/
def f0VertexDeterminant : ℝ :=
  (rightVertex.1 - leftVertex.1) *
      (topVertex.2 - leftVertex.2) -
    (rightVertex.2 - leftVertex.2) *
      (topVertex.1 - leftVertex.1)

/-- Exact algebraic value of the oriented area determinant. -/
theorem f0VertexDeterminant_eq :
    f0VertexDeterminant =
      Real.sqrt 3 * (-3 + 9 * etaConjReal) := by
  simp only [f0VertexDeterminant, leftVertex, rightVertex, topVertex,
    leftVertexCoefficient, rightVertexCoefficient, topVertexCoefficient,
    capInternalProjection_apply]
  simp [CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate, capMk]
  have hsq :
      etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  ring_nf
  rw [hsq]
  ring

/-- The contracting Hat root is strictly larger than `1/3`. -/
theorem one_third_lt_etaConjReal :
    (1 / 3 : ℝ) < etaConjReal := by
  have hsqrtSquare :
      (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtNonnegative :
      0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

/-- The three exact `F⁰` points are noncollinear. -/
theorem f0VertexDeterminant_ne_zero :
    f0VertexDeterminant ≠ 0 := by
  rw [f0VertexDeterminant_eq]
  have hsqrtPositive : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  have hfactor : 0 < -3 + 9 * etaConjReal := by
    nlinarith [one_third_lt_etaConjReal]
  exact ne_of_gt (mul_pos hsqrtPositive hfactor)

/-! ## The exact source triangle -/

/-- The three source-derived points, regarded as an unordered triangle. -/
def f0SourceTriangle : Set CAPProjectionPlane :=
  {leftVertex, rightVertex, topVertex}

/-- The three source-derived points do not lie on one affine line. -/
theorem f0SourceTriangle_not_collinear :
    ¬ Collinear ℝ f0SourceTriangle := by
  intro hcollinear
  rw [collinear_iff_of_mem
    (show leftVertex ∈ f0SourceTriangle by
      simp [f0SourceTriangle])] at hcollinear
  rcases hcollinear with ⟨vector, hvector⟩
  obtain ⟨rightScale, hright⟩ :=
    hvector rightVertex (by simp [f0SourceTriangle])
  obtain ⟨topScale, htop⟩ :=
    hvector topVertex (by simp [f0SourceTriangle])
  apply f0VertexDeterminant_ne_zero
  rw [f0VertexDeterminant, hright, htop]
  rcases vector with ⟨x, y⟩
  simp
  ring

/-- The exact ordered family underlying the source triangle. -/
def f0SourceVertexFamily : Fin 3 → CAPProjectionPlane :=
  ![leftVertex, rightVertex, topVertex]

theorem f0SourceVertexFamily_range :
    Set.range f0SourceVertexFamily = f0SourceTriangle := by
  ext point
  simp [f0SourceVertexFamily, f0SourceTriangle]
  tauto

/-- The exact source-derived vertex family is affinely independent. -/
theorem f0SourceVertexFamily_affineIndependent :
    AffineIndependent ℝ f0SourceVertexFamily := by
  rw [affineIndependent_iff_not_collinear]
  simpa [f0SourceVertexFamily_range] using
    f0SourceTriangle_not_collinear

/-- The exact source-derived triangle spans the full internal plane. -/
theorem f0SourceVertexFamily_affineSpan_eq_top :
    affineSpan ℝ (Set.range f0SourceVertexFamily) = ⊤ := by
  rw [AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
    f0SourceVertexFamily_affineIndependent]
  norm_num [CAPProjectionPlane]

/--
The convex hull of the three exact source-derived vertices has nonempty
Euclidean interior.

This is a theorem about the exact triangle, not yet an inclusion of that
triangle in the canonical `F⁰` window.
-/
theorem f0SourceTriangle_convexHull_interior_nonempty :
    (interior (convexHull ℝ f0SourceTriangle)).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  rw [← f0SourceVertexFamily_range]
  exact f0SourceVertexFamily_affineSpan_eq_top

theorem f0SourceTriangle_subset_window :
    f0SourceTriangle ⊆
      (capInternalWindows (F, 0) :
        Set CAPProjectionPlane) := by
  intro point hpoint
  simp only [f0SourceTriangle, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hpoint
  rcases hpoint with hpoint | hpoint | hpoint
  · simpa [hpoint] using leftVertex_mem
  · simpa [hpoint] using rightVertex_mem
  · simpa [hpoint] using topVertex_mem

/--
The one still-missing lower-inclusion datum needed to turn the three exact
vertices into a seed-interior proof.

This structure does not assume a ball, convexity, or a raster-derived polygon
ledger.  It asks only for the mathematically decisive statement that the
filled exact source triangle lies in the canonical `F⁰` window.
-/
structure CAPF0SourceTriangleFillCertificate : Prop where
  convexHull_subset :
    convexHull ℝ f0SourceTriangle ⊆
      (capInternalWindows (F, 0) :
        Set CAPProjectionPlane)

/-- A filled source triangle proves nonempty interior of the `F⁰` window. -/
theorem CAPF0SourceTriangleFillCertificate.f0_interior_nonempty
    (certificate : CAPF0SourceTriangleFillCertificate) :
    (interior
      (capInternalWindows (F, 0) :
        Set CAPProjectionPlane)).Nonempty :=
  f0SourceTriangle_convexHull_interior_nonempty.mono
    (interior_mono certificate.convexHull_subset)

/--
A filled source triangle propagates nonempty interior to every one of the
twenty-four oriented CAP windows.
-/
theorem CAPF0SourceTriangleFillCertificate.all_components_interior_nonempty
    (certificate : CAPF0SourceTriangleFillCertificate) :
    ∀ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty :=
  all_capInternalWindows_interior_nonempty_of_seed
    (F, 0) certificate.f0_interior_nonempty

/--
Convexity of the canonical `F⁰` window would instantiate the exact triangle
fill certificate immediately.

Convexity is deliberately an input here: it is not inferred from the three
vertices or from the published raster picture.
-/
theorem f0SourceTriangleFillCertificate_of_convex
    (hconvex :
      Convex ℝ
        (capInternalWindows (F, 0) :
          Set CAPProjectionPlane)) :
    CAPF0SourceTriangleFillCertificate :=
  ⟨convexHull_min f0SourceTriangle_subset_window hconvex⟩

end

end CAPFWindowTriangleVertices
end HatHull
end EEPRH
