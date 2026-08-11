import EEPRH.HatHull.CAPFixedHSourcePhase
import EEPRH.HatHull.CAPDenseOrbitTorusFactor
import Mathlib.Topology.Maps.Basic

/-!
# A physical-hull scaffold with an explicit continuous origin

The compact CAP outward-ancestry transversal is totally disconnected.  It therefore
cannot by itself carry a nontrivial continuous action of the connected
physical plane.  The mathematically correct intermediate object is a
suspension-style carrier:

* a legal outward supertile-ancestry address records the nested
  combinatorics; and
* an explicit point of `ℝ²` records the continuous origin inside that
  hierarchy.

This file constructs that carrier and its genuine continuous `ℝ²` action.
The continuous star coordinate from `CAPAncestryInternalPhase` then gives a
continuous equivariant coordinate in the compact CAP Minkowski torus.

The second half gives an abstract local-pattern orbit-closure construction.
Starting from any compact metric local-pattern space with a continuous plane
action, the closure of one translation orbit is a compact metric hull with a
dense orbit and a genuine continuous action.

Finally, a quotient-chart interface states the exact additional condition
needed to identify the suspension carrier with such a physical hull.  If the
intrinsic phase is constant on the chart fibres, it descends continuously and
equivariantly to the hull.  This uses a quotient-map theorem, not an assumed
uniform-continuity extension.

Nothing here asserts that the published CAP patches cover the plane, that the
hierarchy is recognizable, that a model-set window has been identified, or
that the intrinsic phase is constant on the as-yet-unconstructed CAP seam
relation.  Those are deliberately visible geometric obligations.
-/

namespace EEPRH
namespace HatHull
namespace CAPPhysicalHullScaffold

open CAPTopologicalSpectrum
open CAPAncestryTransversal
open CAPAncestryInternalPhase
open CAPFixedHSourcePhase
open CAPCutAndProjectDensity
open CAPMinkowskiTorus
open CAPMinkowskiTopologicalLattice
open CAPMinkowskiDualRealization
open CAPMinkowskiShiftDensity
open CAPDenseOrbitTorusFactor
open Topology

noncomputable section

/-! ## The suspension-style carrier -/

/--
A rooted outward supertile ancestry together with an explicit continuous
physical origin.

This is not yet quotiented by boundary-crossing or re-rooting relations.
-/
abbrev CAPPhysicalOriginCarrier :=
  CAPAncestryAddress × TranslationPlane

/-- Physical translation changes the origin and leaves the chosen chart
address fixed.  Re-rooting is expected to appear only after quotienting
overlapping charts. -/
def originTranslate
    (translation : TranslationPlane)
    (state : CAPPhysicalOriginCarrier) :
    CAPPhysicalOriginCarrier :=
  (state.1, translation + state.2)

@[simp] theorem originTranslate_zero
    (state : CAPPhysicalOriginCarrier) :
    originTranslate 0 state = state := by
  rcases state with ⟨address, origin⟩
  simp [originTranslate]

theorem originTranslate_add
    (left right : TranslationPlane)
    (state : CAPPhysicalOriginCarrier) :
    originTranslate (left + right) state =
      originTranslate left (originTranslate right state) := by
  rcases state with ⟨address, origin⟩
  simp [originTranslate, add_assoc]

/-- The origin-carrier action is jointly continuous. -/
theorem continuous_originTranslate :
    Continuous
      (fun input :
        TranslationPlane × CAPPhysicalOriginCarrier =>
        originTranslate input.1 input.2) := by
  change Continuous
    (fun input :
      TranslationPlane ×
        (CAPAncestryAddress × TranslationPlane) =>
      (input.2.1, input.1 + input.2.2))
  exact
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.add
        (continuous_snd.comp continuous_snd))

/-- The address projection is intentionally fixed inside one suspension
chart. -/
@[simp] theorem originTranslate_address
    (translation : TranslationPlane)
    (state : CAPPhysicalOriginCarrier) :
    (originTranslate translation state).1 = state.1 :=
  rfl

/-- The continuous coordinate records the literal translated origin. -/
@[simp] theorem originTranslate_origin
    (translation : TranslationPlane)
    (state : CAPPhysicalOriginCarrier) :
    (originTranslate translation state).2 =
      translation + state.2 :=
  rfl

/-! ## The intrinsic internal phase as a torus coordinate -/

/-- Include the internal plane as the last two Minkowski coordinates. -/
def internalPlaneInclusion :
    CAPProjectionPlane →+
      CAPMinkowskiSpace where
  toFun point := ![0, 0, point.1, point.2]
  map_zero' := by
    ext index
    fin_cases index <;> simp
  map_add' left right := by
    ext index
    fin_cases index <;> simp

theorem internalPlaneInclusion_continuous :
    Continuous internalPlaneInclusion := by
  change Continuous
    (fun point : CAPProjectionPlane =>
      ![0, 0, point.1, point.2])
  fun_prop

/-- The convergent outward-ancestry star coordinate, inserted in the compact
Minkowski torus. -/
def ancestryInternalTorusPhase
    (address : CAPAncestryAddress) :
    CAPMinkowskiTopologicalTorus :=
  capMinkowskiTopologicalTorusMk
    (internalPlaneInclusion
      (ancestryInternalPhase address))

theorem continuous_ancestryInternalTorusPhase :
    Continuous ancestryInternalTorusPhase := by
  exact
    capMinkowskiTopologicalTorusMk_continuous.comp
      (internalPlaneInclusion_continuous.comp
        continuous_ancestryInternalPhase)

/--
The natural joint phase of an address chart and its physical origin.

The physical component is literal translation; the internal component is
the independently proved convergent outward-ancestry phase.
-/
def originTorusCoordinate
    (state : CAPPhysicalOriginCarrier) :
    CAPMinkowskiTopologicalTorus :=
  canonicalCAPMinkowskiTorusShift state.2 +
    ancestryInternalTorusPhase state.1

theorem continuous_originTorusCoordinate :
    Continuous originTorusCoordinate := by
  exact
    (canonicalCAPMinkowskiTorusShift_continuous.comp
      continuous_snd).add
        (continuous_ancestryInternalTorusPhase.comp
          continuous_fst)

/-- The intrinsic phase coordinate is exactly equivariant on the explicit
origin carrier. -/
theorem originTorusCoordinate_equivariant
    (translation : TranslationPlane)
    (state : CAPPhysicalOriginCarrier) :
    originTorusCoordinate
        (originTranslate translation state) =
      canonicalCAPMinkowskiTorusShift translation +
        originTorusCoordinate state := by
  simp [originTorusCoordinate, originTranslate,
    map_add, add_assoc]

/--
The phase map has dense range already on one fixed hierarchy chart.

Density is weaker than surjectivity because this carrier is not compact.
-/
theorem originTorusCoordinate_denseRange :
    DenseRange originTorusCoordinate := by
  have hfixed :
      DenseRange
        (fun translation : TranslationPlane =>
          canonicalCAPMinkowskiTorusShift translation +
            ancestryInternalTorusPhase
              fixedHAncestry) :=
    canonicalCAPMinkowskiTorusShift_add_denseRange
      (ancestryInternalTorusPhase fixedHAncestry)
  apply hfixed.mono
  rintro point ⟨translation, rfl⟩
  exact
    ⟨(fixedHAncestry, translation), rfl⟩

/-! ## Abstract local-pattern orbit closures -/

/--
A compact metric local-pattern space with a continuous physical plane action
and one distinguished pattern.

This structure does not say that its patterns are CAP tilings.  It is the
minimal ambient interface from which an honest compact orbit closure can be
constructed.
-/
structure CAPLocalPatternAction
    (Pattern : Type*)
    [PseudoMetricSpace Pattern]
    [CompactSpace Pattern] where
  translate : TranslationPlane → Pattern → Pattern
  translate_zero :
    ∀ pattern, translate 0 pattern = pattern
  translate_add :
    ∀ left right pattern,
      translate (left + right) pattern =
        translate left (translate right pattern)
  continuous_translate :
    Continuous
      (fun input : TranslationPlane × Pattern =>
        translate input.1 input.2)
  seed : Pattern

namespace CAPLocalPatternAction

variable
    {Pattern : Type*}
    [PseudoMetricSpace Pattern]
    [CompactSpace Pattern]
    (system : CAPLocalPatternAction Pattern)

/-- Translation orbit of the distinguished local pattern. -/
def orbitMap : TranslationPlane → Pattern :=
  fun translation =>
    system.translate translation system.seed

/-- The closed local-pattern orbit generated by the seed. -/
def orbitClosure : Set Pattern :=
  closure (Set.range system.orbitMap)

/-- The physical hull scaffold is the orbit closure as a subtype. -/
abbrev Hull :=
  system.orbitClosure

instance hullCompactSpace :
    CompactSpace system.Hull :=
  isClosed_closure.isClosedEmbedding_subtypeVal.compactSpace

instance hullNonempty :
    Nonempty system.Hull :=
  ⟨⟨system.seed, subset_closure ⟨0, by
      simp [orbitMap, system.translate_zero]⟩⟩⟩

theorem continuous_translate_fixed
    (translation : TranslationPlane) :
    Continuous
      (fun pattern : Pattern =>
        system.translate translation pattern) := by
  exact
    system.continuous_translate.comp
      (continuous_const.prodMk continuous_id)

/-- Every physical translation preserves the orbit closure. -/
theorem translate_mem_orbitClosure
    (translation : TranslationPlane)
    {pattern : Pattern}
    (hpattern : pattern ∈ system.orbitClosure) :
    system.translate translation pattern ∈
      system.orbitClosure := by
  exact
    map_mem_closure
      (system.continuous_translate_fixed translation)
      hpattern
      (by
        rintro orbitPoint ⟨source, rfl⟩
        exact
          ⟨translation + source,
            system.translate_add
              translation source system.seed⟩)

/-- Restriction of physical translation to the orbit closure. -/
def hullTranslate
    (translation : TranslationPlane)
    (point : system.Hull) :
    system.Hull :=
  ⟨system.translate translation point.1,
    system.translate_mem_orbitClosure
      translation point.2⟩

@[simp] theorem hullTranslate_zero
    (point : system.Hull) :
    system.hullTranslate 0 point = point := by
  apply Subtype.ext
  exact system.translate_zero point.1

theorem hullTranslate_add
    (left right : TranslationPlane)
    (point : system.Hull) :
    system.hullTranslate (left + right) point =
      system.hullTranslate left
        (system.hullTranslate right point) := by
  apply Subtype.ext
  exact system.translate_add left right point.1

theorem continuous_hullTranslate :
    Continuous
      (fun input :
        TranslationPlane × system.Hull =>
        system.hullTranslate input.1 input.2) := by
  apply Continuous.subtype_mk
  exact
    system.continuous_translate.comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))

/-- The seed as a point of its own orbit closure. -/
def hullBase : system.Hull :=
  ⟨system.seed, subset_closure
    ⟨0, by simp [orbitMap, system.translate_zero]⟩⟩

/-- Literal translation as a point of the orbit-closure subtype. -/
def hullOrbitMap
    (translation : TranslationPlane) :
    system.Hull :=
  system.hullTranslate translation system.hullBase

/-- The generating orbit is dense in the orbit-closure subtype. -/
theorem hullOrbitMap_denseRange :
    DenseRange system.hullOrbitMap := by
  change Dense (Set.range system.hullOrbitMap)
  rw [Subtype.dense_iff]
  have himage :
      ((fun value : system.Hull => value.1) ''
          Set.range system.hullOrbitMap) =
        Set.range system.orbitMap := by
    ext pattern
    constructor
    · rintro ⟨point, ⟨translation, rfl⟩, rfl⟩
      exact ⟨translation, rfl⟩
    · rintro ⟨translation, rfl⟩
      exact
        ⟨system.hullOrbitMap translation,
          ⟨translation, rfl⟩, rfl⟩
  rw [himage]
  exact Set.Subset.rfl

/-- The abstract local-pattern orbit closure supplies the standard compact
dense-orbit system used by the existing torus-factor extension layer. -/
def toCAPCompactOrbitSystem :
    CAPCompactOrbitSystem system.Hull where
  translate := system.hullTranslate
  translate_zero := system.hullTranslate_zero
  translate_add := system.hullTranslate_add
  continuous_translate := system.continuous_hullTranslate
  base := system.hullBase
  orbit_dense := system.hullOrbitMap_denseRange

end CAPLocalPatternAction

/-! ## The exact quotient/descent obligation -/

/--
A suspension chart onto a proposed physical hull.

The quotient-map field says that the topology of the hull is genuinely
generated by the address-plus-origin charts.  The equivariance field says
that changing the explicit origin implements physical translation.

Constructing this chart for CAP requires the missing plane realization,
chart-overlap, and seam results; none is supplied here.
-/
structure CAPQuotientOriginChart
    (Hull : Type*)
    [TopologicalSpace Hull]
    (translate : TranslationPlane → Hull → Hull) where
  chart : CAPPhysicalOriginCarrier → Hull
  quotient_chart :
    IsQuotientMap chart
  chart_equivariant :
    ∀ translation state,
      chart (originTranslate translation state) =
        translate translation (chart state)

namespace CAPQuotientOriginChart

variable
    {Hull : Type*}
    [TopologicalSpace Hull]
    {translate : TranslationPlane → Hull → Hull}
    (chartData :
      CAPQuotientOriginChart Hull translate)

/--
The precise seam condition for the intrinsic CAP phase: two suspension
coordinates representing the same physical hull point must carry the same
Minkowski-torus phase.
-/
def PhaseConstantOnFibres : Prop :=
  ∀ left right,
    chartData.chart left = chartData.chart right →
      originTorusCoordinate left =
        originTorusCoordinate right

/-- Descend the intrinsic phase through a quotient suspension chart. -/
def descendedTorusCoordinate
    (_phaseFibres :
      chartData.PhaseConstantOnFibres) :
    Hull → CAPMinkowskiTopologicalTorus :=
  fun point =>
    originTorusCoordinate
      (Classical.choose
        (chartData.quotient_chart.surjective point))

theorem descendedTorusCoordinate_chart
    (phaseFibres :
      chartData.PhaseConstantOnFibres)
    (state : CAPPhysicalOriginCarrier) :
    chartData.descendedTorusCoordinate
        phaseFibres (chartData.chart state) =
      originTorusCoordinate state := by
  apply phaseFibres
  exact
    Classical.choose_spec
      (chartData.quotient_chart.surjective
        (chartData.chart state))

/--
Continuity of the descended phase follows from the quotient topology and the
already-proved continuity of the intrinsic address-plus-origin phase.
-/
theorem continuous_descendedTorusCoordinate
    (phaseFibres :
      chartData.PhaseConstantOnFibres) :
    Continuous
      (chartData.descendedTorusCoordinate
        phaseFibres) := by
  apply
    chartData.quotient_chart.continuous_iff.mpr
  have hequality :
      chartData.descendedTorusCoordinate phaseFibres ∘
          chartData.chart =
        originTorusCoordinate := by
    funext state
    exact
      chartData.descendedTorusCoordinate_chart
        phaseFibres state
  rw [hequality]
  exact continuous_originTorusCoordinate

/--
Equivariance of the descended phase follows from chart equivariance and the
origin-carrier identity; it is not a separate geometric premise.
-/
theorem descendedTorusCoordinate_equivariant
    (phaseFibres :
      chartData.PhaseConstantOnFibres)
    (translation : TranslationPlane)
    (point : Hull) :
    chartData.descendedTorusCoordinate phaseFibres
        (translate translation point) =
      canonicalCAPMinkowskiTorusShift translation +
        chartData.descendedTorusCoordinate phaseFibres point := by
  obtain ⟨state, rfl⟩ :=
    chartData.quotient_chart.surjective point
  rw [← chartData.chart_equivariant]
  rw [chartData.descendedTorusCoordinate_chart,
    chartData.descendedTorusCoordinate_chart,
    originTorusCoordinate_equivariant]

end CAPQuotientOriginChart

/-!
The remaining concrete CAP theorem is now sharply isolated:

1. construct a compact local-pattern carrier and its CAP seed;
2. construct a quotient origin chart onto its orbit closure; and
3. prove `PhaseConstantOnFibres` for the actual CAP chart seams.

The continuous action, continuity of the intrinsic phase, and factor
equivariance then require no further assumptions.
-/

end

end CAPPhysicalHullScaffold
end HatHull
end EEPRH
