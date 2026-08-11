import EEPRH.HatHull.CAPAncestryPhaseCocycle
import EEPRH.HatHull.CAPPhysicalHullScaffold

/-!
# Descent from generated CAP chart seams

`CAPAncestryPhaseCocycle` proves the exact one-step affine law obeyed by the
canonical outward-ancestry phase.  `CAPPhysicalHullScaffold` proves that a
phase which is constant on the fibres of a quotient origin chart descends
continuously and equivariantly.

This file supplies the generic relation-theoretic bridge between those two
layers:

* start with any proposed relation of elementary chart seams on the explicit
  address-plus-origin carrier;
* close it under reflexivity, symmetry, and transitivity;
* prove generator-level phase invariance propagates through the entire
  equivalence closure;
* form the corresponding topological quotient;
* descend the phase continuously and equivariantly through that quotient; and
* reduce phase descent through an independently constructed physical chart to
  one named exhaustiveness premise saying that the proposed seams generate
  every chart fibre.

The exact ancestry cocycle is available to authenticate individual proposed
generators, but no relation in this file is asserted to be the complete CAP
geometric seam relation.  In particular, this file proves no plane coverage,
border forcing, recognizability, model-set window, or physical-hull
identification theorem.
-/

namespace EEPRH
namespace HatHull
namespace CAPGeneratedSeamDescent

open CAPAncestryPhaseCocycle
open CAPPhysicalHullScaffold
open CAPPhysicalHullScaffold.CAPQuotientOriginChart
open CAPTopologicalSpectrum
open CAPMinkowskiTorus
open CAPMinkowskiShiftDensity
open CAPMinkowskiTopologicalLattice
open CAPMinkowskiDualRealization
open CAPDenseOrbitTorusFactor
open Topology

noncomputable section

/-! ## Elementary seams and their equivalence closure -/

/--
A proposed collection of elementary chart seams on the explicit CAP
address-plus-origin carrier.

This is intentionally only a relation.  It does not assert that its elements
are genuine CAP overlaps or that it generates every overlap of a future
physical-hull chart.
-/
abbrev CAPSeamGenerator :=
  CAPPhysicalOriginCarrier →
    CAPPhysicalOriginCarrier → Prop

/-- Reflexive, symmetric, transitive closure of proposed elementary seams. -/
def GeneratedSeamEquivalent
    (generator : CAPSeamGenerator) :
    CAPPhysicalOriginCarrier →
      CAPPhysicalOriginCarrier → Prop :=
  Relation.EqvGen generator

theorem generator_le_generatedSeam
    (generator : CAPSeamGenerator)
    {left right : CAPPhysicalOriginCarrier}
    (hseam : generator left right) :
    GeneratedSeamEquivalent generator left right :=
  Relation.EqvGen.rel left right hseam

theorem generatedSeam_refl
    (generator : CAPSeamGenerator)
    (state : CAPPhysicalOriginCarrier) :
    GeneratedSeamEquivalent generator state state :=
  Relation.EqvGen.refl state

theorem generatedSeam_symm
    (generator : CAPSeamGenerator)
    {left right : CAPPhysicalOriginCarrier}
    (hseam :
      GeneratedSeamEquivalent generator left right) :
    GeneratedSeamEquivalent generator right left :=
  Relation.EqvGen.symm left right hseam

theorem generatedSeam_trans
    (generator : CAPSeamGenerator)
    {left middle right : CAPPhysicalOriginCarrier}
    (hleft :
      GeneratedSeamEquivalent generator left middle)
    (hright :
      GeneratedSeamEquivalent generator middle right) :
    GeneratedSeamEquivalent generator left right :=
  Relation.EqvGen.trans left middle right hleft hright

/-! ## Generator-level invariance propagates globally -/

/-- Every proposed elementary seam carries the same intrinsic torus phase. -/
def GeneratorPreservesOriginTorusCoordinate
    (generator : CAPSeamGenerator) : Prop :=
  ∀ ⦃left right⦄,
    generator left right →
      originTorusCoordinate left =
        originTorusCoordinate right

/--
Phase invariance on elementary generators propagates through the entire
generated equivalence relation.
-/
theorem generatedSeam_preserves_originTorusCoordinate
    {generator : CAPSeamGenerator}
    (hgenerator :
      GeneratorPreservesOriginTorusCoordinate generator)
    {left right : CAPPhysicalOriginCarrier}
    (hseam :
      GeneratedSeamEquivalent generator left right) :
    originTorusCoordinate left =
      originTorusCoordinate right := by
  induction hseam with
  | rel left right hrelation =>
      exact hgenerator hrelation
  | refl state =>
      rfl
  | symm left right _ inductionHypothesis =>
      exact inductionHypothesis.symm
  | trans left middle right _ _
      leftInduction rightInduction =>
      exact leftInduction.trans rightInduction

/-! ## Translation-stable generated seam quotients -/

/--
Elementary seams remain elementary seams after changing the physical origin
by the same translation in both charts.
-/
def GeneratorStableUnderOriginTranslation
    (generator : CAPSeamGenerator) : Prop :=
  ∀ translation left right,
    generator left right →
      generator
        (originTranslate translation left)
        (originTranslate translation right)

/-- Translation stability also propagates through generated seam chains. -/
theorem generatedSeam_stable_under_originTranslation
    {generator : CAPSeamGenerator}
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (translation : TranslationPlane)
    {left right : CAPPhysicalOriginCarrier}
    (hseam :
      GeneratedSeamEquivalent generator left right) :
    GeneratedSeamEquivalent generator
      (originTranslate translation left)
      (originTranslate translation right) := by
  induction hseam with
  | rel left right hrelation =>
      exact
        Relation.EqvGen.rel _ _
          (hstable translation left right hrelation)
  | refl state =>
      exact Relation.EqvGen.refl _
  | symm left right _ inductionHypothesis =>
      exact
        Relation.EqvGen.symm _ _
          inductionHypothesis
  | trans left middle right _ _
      leftInduction rightInduction =>
      exact
        Relation.EqvGen.trans _ _ _
          leftInduction rightInduction

/-- The setoid generated by the elementary seam relation. -/
def generatedSeamSetoid
    (generator : CAPSeamGenerator) :
    Setoid CAPPhysicalOriginCarrier :=
  Relation.EqvGen.setoid generator

/-- The formal quotient by all finite zigzags of elementary seams. -/
abbrev GeneratedSeamQuotient
    (generator : CAPSeamGenerator) :=
  Quotient (generatedSeamSetoid generator)

/-- Canonical chart into the quotient generated by the proposed seams. -/
def generatedSeamChart
    (generator : CAPSeamGenerator) :
    CAPPhysicalOriginCarrier →
      GeneratedSeamQuotient generator :=
  @Quotient.mk'
    CAPPhysicalOriginCarrier
    (generatedSeamSetoid generator)

theorem generatedSeamChart_eq_iff
    (generator : CAPSeamGenerator)
    {left right : CAPPhysicalOriginCarrier} :
    generatedSeamChart generator left =
        generatedSeamChart generator right ↔
      GeneratedSeamEquivalent generator left right :=
  Quotient.eq

/--
Physical translation on the generated quotient.  It is well-defined exactly
because all elementary seams are stable under a common origin translation.
-/
def generatedSeamTranslate
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (translation : TranslationPlane) :
    GeneratedSeamQuotient generator →
      GeneratedSeamQuotient generator :=
  Quotient.lift
    (fun state =>
      generatedSeamChart generator
        (originTranslate translation state))
    (by
      intro left right hseam
      exact Quotient.sound
        (generatedSeam_stable_under_originTranslation
          hstable translation hseam))

@[simp] theorem generatedSeamTranslate_chart
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (translation : TranslationPlane)
    (state : CAPPhysicalOriginCarrier) :
    generatedSeamTranslate generator hstable
        translation
        (generatedSeamChart generator state) =
      generatedSeamChart generator
        (originTranslate translation state) :=
  rfl

@[simp] theorem generatedSeamTranslate_zero
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (point : GeneratedSeamQuotient generator) :
    generatedSeamTranslate generator hstable 0 point =
      point := by
  induction point using Quotient.inductionOn with
  | _ state =>
      simp only [generatedSeamTranslate,
        generatedSeamChart, originTranslate_zero]
      exact
        Quotient.sound
          (generatedSeam_refl generator state)

theorem generatedSeamTranslate_add
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (left right : TranslationPlane)
    (point : GeneratedSeamQuotient generator) :
    generatedSeamTranslate generator hstable
        (left + right) point =
      generatedSeamTranslate generator hstable left
        (generatedSeamTranslate generator hstable
          right point) := by
  induction point using Quotient.inductionOn with
  | _ state =>
      change
        generatedSeamChart generator
            (originTranslate (left + right) state) =
          generatedSeamChart generator
            (originTranslate left
              (originTranslate right state))
      rw [originTranslate_add]

/--
The canonical quotient chart generated by proposed seams.

This quotient is formal: identifying it with the actual CAP physical hull
still requires a separate exhaustiveness theorem for genuine geometric chart
fibres.
-/
def generatedSeamQuotientChart
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator) :
    CAPQuotientOriginChart
      (GeneratedSeamQuotient generator)
      (generatedSeamTranslate generator hstable) where
  chart := generatedSeamChart generator
  quotient_chart := by
    simpa [generatedSeamChart] using
      (isQuotientMap_quotient_mk'
        (X := CAPPhysicalOriginCarrier)
        (s := generatedSeamSetoid generator))
  chart_equivariant := by
    intro translation state
    exact
      (generatedSeamTranslate_chart
        generator hstable translation state).symm

/-! ## Descent through the formal generated quotient -/

/--
Generator-level phase invariance is sufficient for phase constancy on every
fibre of the formal generated-seam quotient.
-/
theorem generatedSeamQuotient_phaseConstantOnFibres
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator) :
    CAPQuotientOriginChart.PhaseConstantOnFibres
      (generatedSeamQuotientChart generator hstable) := by
  intro left right hequality
  exact
    generatedSeam_preserves_originTorusCoordinate
      hphase
      ((generatedSeamChart_eq_iff generator).mp
        hequality)

/-- The intrinsic CAP phase on the quotient generated by elementary seams. -/
def generatedSeamDescendedTorusCoordinate
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator) :
    GeneratedSeamQuotient generator →
      CAPMinkowskiTopologicalTorus :=
  CAPQuotientOriginChart.descendedTorusCoordinate
    (generatedSeamQuotientChart generator hstable)
      (generatedSeamQuotient_phaseConstantOnFibres
        generator hstable hphase)

theorem generatedSeamDescendedTorusCoordinate_chart
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator)
    (state : CAPPhysicalOriginCarrier) :
    generatedSeamDescendedTorusCoordinate
        generator hstable hphase
        (generatedSeamChart generator state) =
      originTorusCoordinate state :=
  CAPQuotientOriginChart.descendedTorusCoordinate_chart
      (generatedSeamQuotientChart generator hstable)
      (generatedSeamQuotient_phaseConstantOnFibres
        generator hstable hphase) state

theorem continuous_generatedSeamDescendedTorusCoordinate
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator) :
    Continuous
      (generatedSeamDescendedTorusCoordinate
        generator hstable hphase) :=
  CAPQuotientOriginChart.continuous_descendedTorusCoordinate
      (generatedSeamQuotientChart generator hstable)
      (generatedSeamQuotient_phaseConstantOnFibres
        generator hstable hphase)

theorem generatedSeamDescendedTorusCoordinate_equivariant
    (generator : CAPSeamGenerator)
    (hstable :
      GeneratorStableUnderOriginTranslation generator)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator)
    (translation : TranslationPlane)
    (point : GeneratedSeamQuotient generator) :
    generatedSeamDescendedTorusCoordinate
        generator hstable hphase
        (generatedSeamTranslate generator hstable
          translation point) =
      canonicalCAPMinkowskiTorusShift translation +
        generatedSeamDescendedTorusCoordinate
          generator hstable hphase point :=
  CAPQuotientOriginChart.descendedTorusCoordinate_equivariant
      (generatedSeamQuotientChart generator hstable)
      (generatedSeamQuotient_phaseConstantOnFibres
        generator hstable hphase)
      translation point

/-! ## Reduction for an independently constructed physical chart -/

/--
The named CAP-specific exhaustiveness obligation.

It says that whenever two suspension coordinates describe the same point of
an independently constructed physical hull, they can be connected by a finite
zigzag of the proposed elementary seam generators.

No concrete generator is proved exhaustive in this file.
-/
def SeamGeneratorsExhaustChartFibres
    {Hull : Type*}
    [TopologicalSpace Hull]
    {translate : TranslationPlane → Hull → Hull}
    (generator : CAPSeamGenerator)
    (chartData :
      CAPQuotientOriginChart Hull translate) : Prop :=
  ∀ ⦃left right⦄,
    chartData.chart left = chartData.chart right →
      GeneratedSeamEquivalent generator left right

/--
Generic reduction: generator-level phase invariance plus exhaustion of the
physical chart fibres proves `PhaseConstantOnFibres`.
-/
theorem phaseConstantOnFibres_of_generatedSeams
    {Hull : Type*}
    [TopologicalSpace Hull]
    {translate : TranslationPlane → Hull → Hull}
    (generator : CAPSeamGenerator)
    (chartData :
      CAPQuotientOriginChart Hull translate)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator)
    (hexhaustive :
      SeamGeneratorsExhaustChartFibres
        generator chartData) :
    chartData.PhaseConstantOnFibres := by
  intro left right hequality
  exact
    generatedSeam_preserves_originTorusCoordinate
      hphase (hexhaustive hequality)

/--
Once the named exhaustiveness premise is proved, the existing quotient-chart
theorem gives a continuous phase on the independently constructed hull.
-/
theorem continuous_descendedTorusCoordinate_of_generatedSeams
    {Hull : Type*}
    [TopologicalSpace Hull]
    {translate : TranslationPlane → Hull → Hull}
    (generator : CAPSeamGenerator)
    (chartData :
      CAPQuotientOriginChart Hull translate)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator)
    (hexhaustive :
      SeamGeneratorsExhaustChartFibres
        generator chartData) :
    Continuous
      (chartData.descendedTorusCoordinate
        (phaseConstantOnFibres_of_generatedSeams
          generator chartData hphase hexhaustive)) :=
  chartData.continuous_descendedTorusCoordinate
    (phaseConstantOnFibres_of_generatedSeams
      generator chartData hphase hexhaustive)

/--
Equivariance through the independently constructed hull also follows with no
additional seam premise.
-/
theorem descendedTorusCoordinate_equivariant_of_generatedSeams
    {Hull : Type*}
    [TopologicalSpace Hull]
    {translate : TranslationPlane → Hull → Hull}
    (generator : CAPSeamGenerator)
    (chartData :
      CAPQuotientOriginChart Hull translate)
    (hphase :
      GeneratorPreservesOriginTorusCoordinate generator)
    (hexhaustive :
      SeamGeneratorsExhaustChartFibres
        generator chartData)
    (translation : TranslationPlane)
    (point : Hull) :
    chartData.descendedTorusCoordinate
        (phaseConstantOnFibres_of_generatedSeams
          generator chartData hphase hexhaustive)
        (translate translation point) =
      canonicalCAPMinkowskiTorusShift translation +
        chartData.descendedTorusCoordinate
          (phaseConstantOnFibres_of_generatedSeams
            generator chartData hphase hexhaustive)
          point :=
  chartData.descendedTorusCoordinate_equivariant
    (phaseConstantOnFibres_of_generatedSeams
      generator chartData hphase hexhaustive)
    translation point

/-!
`ancestryInternalPhase_shift_cocycle` supplies an exact algebraic certificate
for the ancestry part of a proposed one-step chart generator.  To instantiate
the generic reduction above for the published CAP hierarchy one must still:

1. define the actual boundary-crossing/re-rooting generators geometrically;
2. use the cocycle and the accompanying origin displacement to prove
   `GeneratorPreservesOriginTorusCoordinate`;
3. prove common translation stability; and
4. prove `SeamGeneratorsExhaustChartFibres`.

Only item 4 identifies the formal generated quotient with every fibre of a
concrete physical CAP hull chart.  It is deliberately not assumed or claimed
here.
-/

end

end CAPGeneratedSeamDescent
end HatHull
end EEPRH
