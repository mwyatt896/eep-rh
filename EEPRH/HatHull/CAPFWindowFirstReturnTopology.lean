import EEPRH.HatHull.CAPFWindowFirstReturn
import EEPRH.HatHull.CAPWindowPrimitivity

/-!
# Topology of genuine `F⁰` first-return maps

Every authenticated finite CAP word is a composition of invertible affine
edge maps.  Consequently each genuine first-return map is a homeomorphism of
the full internal plane, and the interior of its source-triangle image is
exactly the image of the source-triangle interior.

These statements are independent of any triangle-fill, separation, measure,
or model-set premise.
-/

namespace EEPRH.HatHull.CAPFWindowFirstReturnTopology

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowPrimitivity
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturn
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Every authenticated finite CAP word is a homeomorphism of the internal
plane. -/
theorem isHomeomorph_windowWordAffine
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal) :
    IsHomeomorph (windowWordAffine word) := by
  induction word with
  | nil component =>
      simpa [windowWordAffine] using
        (Homeomorph.refl CAPProjectionPlane).isHomeomorph
  | cons edge target_eq source_eq tail inductionHypothesis =>
      simpa [windowWordAffine, Function.comp_def] using
        (isHomeomorph_edgeAffine edge).comp inductionHypothesis

/-- Every genuine first-return affine action is a homeomorphism. -/
theorem isHomeomorph_firstReturnAffine
    (word : CAPF0FirstReturnWord) :
    IsHomeomorph (firstReturnAffine word) := by
  exact
    isHomeomorph_windowWordAffine
      (firstReturnFiniteWord word)

/-- The interior of a genuine first-return triangle is exactly the affine
image of the source-triangle interior. -/
theorem interior_firstReturnTriangle
    (word : CAPF0FirstReturnWord) :
    interior (firstReturnTriangle word) =
      firstReturnAffine word ''
        interior (convexHull ℝ f0SourceTriangle) := by
  exact
    ((isHomeomorph_firstReturnAffine word).image_interior
      (convexHull ℝ f0SourceTriangle)).symm

/-! ## Exact barycentric form -/

/-- Lower barycentric coordinate contributed by the translation and scale of
a genuine first-return word. -/
def firstReturnBarycentricLower
    (index : Fin 3)
    (word : CAPF0FirstReturnWord) : ℝ :=
  ((1 - etaConjReal ^ word.1) *
        f0TriangleComponentSupportBound
          (F, 0) (f0BarycentricDirection index) -
      f0TriangleSupport
        (f0BarycentricDirection index)
        (windowWordCode (firstReturnFiniteWord word))) /
    f0VertexDeterminant

/-- A first-return homothety acts diagonally on source-triangle barycentric
coordinates. -/
theorem f0SourceAffineBasis_coord_firstReturnAffine
    (index : Fin 3)
    (word : CAPF0FirstReturnWord)
    (point : CAPProjectionPlane) :
    f0SourceAffineBasis.coord index
        (firstReturnAffine word point) =
      etaConjReal ^ word.1 *
          f0SourceAffineBasis.coord index point +
        firstReturnBarycentricLower index word := by
  rw [firstReturnAffine_eq_code,
    f0SourceAffineBasis_coord_eq,
    f0SourceAffineBasis_coord_eq]
  simp only [f0TriangleSupport_add,
    f0TriangleSupport_smul]
  unfold firstReturnBarycentricLower
  field_simp [f0VertexDeterminant_ne_zero]
  ring

/-- The three lower barycentric coordinates sum to the missing mass
`1 - η₋^depth`. -/
theorem sum_firstReturnBarycentricLower
    (word : CAPF0FirstReturnWord) :
    ∑ index : Fin 3,
        firstReturnBarycentricLower index word =
      1 - etaConjReal ^ word.1 := by
  have himage :=
    f0SourceAffineBasis.sum_coord_apply_eq_one
      (firstReturnAffine word leftVertex)
  have hsource :=
    f0SourceAffineBasis.sum_coord_apply_eq_one leftVertex
  have hcoordinate :
      ∀ index : Fin 3,
        firstReturnBarycentricLower index word =
          f0SourceAffineBasis.coord index
              (firstReturnAffine word leftVertex) -
            etaConjReal ^ word.1 *
              f0SourceAffineBasis.coord index leftVertex := by
    intro index
    rw [
      f0SourceAffineBasis_coord_firstReturnAffine
        index word leftVertex]
    ring
  simp_rw [hcoordinate]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [himage, hsource]
  ring

/-- Source-triangle interior points have strictly positive barycentric
coordinates. -/
theorem f0SourceAffineBasis_coord_pos_of_mem_interior
    {point : CAPProjectionPlane}
    (membership :
      point ∈ interior (convexHull ℝ f0SourceTriangle))
    (index : Fin 3) :
    0 < f0SourceAffineBasis.coord index point := by
  have hrange :
      Set.range f0SourceAffineBasis =
        f0SourceTriangle := by
    change Set.range f0SourceVertexFamily =
      f0SourceTriangle
    exact f0SourceVertexFamily_range
  rw [← hrange,
    f0SourceAffineBasis.interior_convexHull]
    at membership
  exact membership index

/-- Every interior point of a first-return triangle lies strictly above all
three lower barycentric coordinates of that return word. -/
theorem firstReturnBarycentricLower_lt_coord_of_mem_interior
    (word : CAPF0FirstReturnWord)
    {point : CAPProjectionPlane}
    (membership :
      point ∈ interior (firstReturnTriangle word))
    (index : Fin 3) :
    firstReturnBarycentricLower index word <
      f0SourceAffineBasis.coord index point := by
  rw [interior_firstReturnTriangle] at membership
  rcases membership with
    ⟨sourcePoint, sourceMembership, rfl⟩
  rw [f0SourceAffineBasis_coord_firstReturnAffine]
  have hsource :=
    f0SourceAffineBasis_coord_pos_of_mem_interior
      sourceMembership index
  have hscale :
      0 < etaConjReal ^ word.1 :=
    pow_pos etaConjReal_pos word.1
  nlinarith

/--
Generic barycentric separation criterion for two genuine first-return
triangles.  If three coordinatewise upper barriers dominate both lower
vectors and their sum is at least one, the two open triangle interiors
cannot meet.

Using `max (lower left) (lower right)` supplies the sharp parallel-simplex
criterion without introducing any numerical geometry.
-/
theorem firstReturnTriangle_interiors_disjoint_of_barriers
    (left right : CAPF0FirstReturnWord)
    (barrier : Fin 3 → ℝ)
    (hbarrier :
      ∀ index : Fin 3,
        barrier index ≤
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right))
    (hsum : 1 ≤ ∑ index : Fin 3, barrier index) :
    Disjoint
      (interior (firstReturnTriangle left))
      (interior (firstReturnTriangle right)) := by
  rw [Set.disjoint_left]
  intro point hleftPoint hrightPoint
  have hcoordinate :
      ∀ index : Fin 3,
        barrier index <
          f0SourceAffineBasis.coord index point := by
    intro index
    have leftStrict :=
      firstReturnBarycentricLower_lt_coord_of_mem_interior
        left hleftPoint index
    have rightStrict :=
      firstReturnBarycentricLower_lt_coord_of_mem_interior
        right hrightPoint index
    exact lt_of_le_of_lt
      (hbarrier index)
      (max_lt leftStrict rightStrict)
  have hsumStrict :
      (∑ index : Fin 3, barrier index) <
        ∑ index : Fin 3,
          f0SourceAffineBasis.coord index point :=
    Finset.sum_lt_sum
      (fun index _ => (hcoordinate index).le)
      ⟨0, Finset.mem_univ 0, hcoordinate 0⟩
  rw [f0SourceAffineBasis.sum_coord_apply_eq_one]
    at hsumStrict
  linarith

/-- Sharp max-barrier specialization of the generic separation criterion. -/
theorem firstReturnTriangle_interiors_disjoint_of_sum_max_lower
    (left right : CAPF0FirstReturnWord)
    (hsum :
      1 ≤
        ∑ index : Fin 3,
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right)) :
    Disjoint
      (interior (firstReturnTriangle left))
      (interior (firstReturnTriangle right)) := by
  apply
    firstReturnTriangle_interiors_disjoint_of_barriers
      left right
      (fun index =>
        max
          (firstReturnBarycentricLower index left)
          (firstReturnBarycentricLower index right))
  · intro index
    exact le_rfl
  · exact hsum

end

end EEPRH.HatHull.CAPFWindowFirstReturnTopology
