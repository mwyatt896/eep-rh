import EEPRH.HatHull.CAPBoundaryDimensionCertificate
import EEPRH.HatHull.CAPDensityAlgebra
import EEPRH.HatHull.CAPTotalInternalWindow
import EEPRH.HatHull.CAPTotalWindowHexagonReduction
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Measure equations for the twenty-four CAP internal windows

This file connects the symbolic CAP window IFS to planar Lebesgue measure.
It keeps the two genuinely geometric inputs to the boundary-null theorem
explicit:

* `ProductiveBranchClosure`; and
* a concrete `BoundaryDimensionCertificate`.

One further, minimal classification premise is isolated below.  It says only
that a *nonempty* intersection of two distinct incoming sibling images
descends to a physical geometric contact.  Empty pairs require no
classification.  Under those three inputs, distinct sibling images are
almost-everywhere disjoint, so the graph-directed set equations become exact
twenty-four component-volume equations.

Those equations are homogeneous: they determine the admissible relative
window-volume vector but do **not** determine its absolute area scale.  The
source-density realization at the end of this file is a logically separate
bridge.  It fixes that one scalar normalization and, together with the
independently proved total-window upper inclusion, yields the regular-hexagon
identity.  No boundary-null or component-equation theorem below is used to
manufacture that density realization.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowVolumeEquations

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFiniteContactAutomaton
open CAPGeometricContactBound
open CAPBoundaryDimensionCertificate
open CAPControlPointSource
open CAPSourceDisplacementTable
open CAPDensityAlgebra
open CAPTotalInternalWindow
open CAPRegularHexagonCandidate
open CAPTotalWindowHexagonReduction
open AnalyticEEP.NativeHatFrequencyModule
open AnalyticEEP

noncomputable section

/-! ## Incoming sibling pieces -/

/-- The compact image contributed by one incoming occurrence. -/
def SiblingImage
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    Set CAPProjectionPlane :=
  edgeAffine edge.1 ''
    (capInternalWindows (edgeSource edge.1) :
      Set CAPProjectionPlane)

/-- The target component is exactly the finite union of its sibling images. -/
theorem capInternalWindows_eq_iUnion_siblingImage
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) =
      ⋃ edge : IncomingEdge target,
        SiblingImage edge := by
  ext point
  constructor
  · intro hpoint
    rcases
        (mem_capInternalWindows_iff target point).1 hpoint with
      ⟨edge, sourcePoint, hsource, heq⟩
    rw [mem_iUnion]
    exact ⟨edge, sourcePoint, hsource, heq.symm⟩
  · intro hpoint
    rw [mem_iUnion] at hpoint
    rcases hpoint with
      ⟨edge, sourcePoint, hsource, heq⟩
    apply (mem_capInternalWindows_iff target point).2
    exact ⟨edge, sourcePoint, hsource, heq.symm⟩

/-- Each sibling image is compact, hence measurable. -/
theorem isCompact_siblingImage
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    IsCompact (SiblingImage edge) := by
  exact
    (capInternalWindows (edgeSource edge.1)).isCompact.image
      (continuous_edgeAffine edge.1)

theorem measurableSet_siblingImage
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    MeasurableSet (SiblingImage edge) :=
  (isCompact_siblingImage edge).measurableSet

/-! ## Exact sibling-contact identity -/

/-- The zero-shift contact state on one target window. -/
def siblingContactState
    (target : CAPWindowClass) :
    CAPWindowContactState where
  left := target
  right := target
  shift := 0

/--
The intersection of two incoming images is exactly the contact branch
obtained by descending the zero-shift target contact.
-/
theorem siblingImage_inter_eq_contactBranchLocus
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target) :
    SiblingImage leftEdge ∩ SiblingImage rightEdge =
      ContactBranchLocus
        (siblingContactState target)
        leftEdge rightEdge := by
  ext point
  constructor
  · rintro
      ⟨⟨leftSource, hleftSource, hleftEq⟩,
        ⟨rightSource, hrightSource, hrightEq⟩⟩
    refine
      ⟨leftSource,
        ⟨hleftSource, rightSource, hrightSource, ?_⟩,
        hleftEq⟩
    apply
      (edgeAffine_overlap_iff_descended
        (siblingContactState target).shift
        leftEdge.1 rightEdge.1
        leftSource rightSource).mp
    have hequality :=
      hleftEq.trans hrightEq.symm
    apply Prod.ext
    · simpa [siblingContactState] using
        congrArg Prod.fst hequality
    · simpa [siblingContactState] using
        congrArg Prod.snd hequality
  · rintro
      ⟨leftSource,
        ⟨hleftSource, rightSource,
          hrightSource, hdescended⟩,
        hleftEq⟩
    have hoverlap :
        edgeAffine leftEdge.1 leftSource =
          edgeAffine rightEdge.1 rightSource := by
      have :=
        (edgeAffine_overlap_iff_descended
          (siblingContactState target).shift
          leftEdge.1 rightEdge.1
          leftSource rightSource).mpr
          hdescended
      apply Prod.ext
      · simpa [siblingContactState] using
          congrArg Prod.fst this
      · simpa [siblingContactState] using
          congrArg Prod.snd this
    constructor
    · exact ⟨leftSource, hleftSource, hleftEq⟩
    · refine ⟨rightSource, hrightSource, ?_⟩
      rw [← hoverlap]
      exact hleftEq

/-!
The weakest additional classification needed by the measure argument:
only a nonempty intersection of *distinct siblings* must descend to a
physical geometric contact.  No assertion is made about empty pairs.
-/
def NonemptyDistinctSiblingClassification : Prop :=
  ∀ (target : CAPWindowClass)
    (leftEdge rightEdge : IncomingEdge target),
    leftEdge ≠ rightEdge →
    (SiblingImage leftEdge ∩
      SiblingImage rightEdge).Nonempty →
    GeometricContact
      (descendContact
        (siblingContactState target)
        leftEdge rightEdge)

/-! ## Affine planar scaling -/

/-- Fixed centre that realizes an edge affine map as a homothety. -/
def edgeAffineCenter
    (edge : CAPWindowEdge) :
    CAPProjectionPlane :=
  (1 - etaConjReal)⁻¹ •
    edgeInternalTranslation edge

theorem edgeAffine_eq_homothety
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane) :
    edgeAffine edge point =
      AffineMap.homothety
        (edgeAffineCenter edge)
        etaConjReal point := by
  rw [AffineMap.homothety_apply]
  have hscale :
      1 - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr
      (ne_of_gt etaConjReal_lt_one)
  apply Prod.ext <;>
    simp only [edgeAffine, edgeAffineCenter,
      Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  · rw [inv_eq_one_div]
    field_simp [hscale]
    ring
  · rw [inv_eq_one_div]
    field_simp [hscale]
    ring

/-- Every edge image scales planar volume by exactly `η₋²`. -/
theorem volume_edgeAffine_image
    (edge : CAPWindowEdge)
    (set : Set CAPProjectionPlane) :
    volume (edgeAffine edge '' set) =
      ‖etaConjReal‖₊ ^ (2 : ℕ) *
        volume set := by
  rw [← hausdorffMeasure_prod_real]
  have hfun :
      edgeAffine edge =
        AffineMap.homothety
          (edgeAffineCenter edge)
          etaConjReal := by
    funext point
    exact edgeAffine_eq_homothety edge point
  rw [hfun,
    hausdorffMeasure_homothety_image
      (d := (2 : ℝ)) (by positivity)
      (edgeAffineCenter edge)
      (ne_of_gt etaConjReal_pos)]
  simp only [ENNReal.smul_def, smul_eq_mul]
  congr 1
  norm_cast

/-- Specialization of affine scaling to an incoming sibling piece. -/
theorem volume_siblingImage
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    volume (SiblingImage edge) =
      ‖etaConjReal‖₊ ^ (2 : ℕ) *
        volume
          (capInternalWindows
            (edgeSource edge.1) :
              Set CAPProjectionPlane) := by
  exact volume_edgeAffine_image edge.1 _

/-! ## Null sibling intersections -/

/-- A Lipschitz edge image of a planar null set is planar null. -/
theorem volume_edgeAffine_image_eq_zero
    (edge : CAPWindowEdge)
    {set : Set CAPProjectionPlane}
    (hzero : volume set = 0) :
    volume (edgeAffine edge '' set) = 0 := by
  rw [volume_edgeAffine_image, hzero, mul_zero]

/--
Under the three explicit geometric inputs, distinct incoming sibling pieces
overlap only on a planar null set.
-/
theorem volume_siblingImage_inter_eq_zero
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge) :
    volume
        (SiblingImage leftEdge ∩
          SiblingImage rightEdge) = 0 := by
  by_cases hnonempty :
      (SiblingImage leftEdge ∩
        SiblingImage rightEdge).Nonempty
  · have hbranchNonempty :
        (ContactBranchLocus
          (siblingContactState target)
          leftEdge rightEdge).Nonempty := by
      rwa [← siblingImage_inter_eq_contactBranchLocus]
    have hdescendedOverlap :
        GenuineWindowOverlap
          (descendContact
            (siblingContactState target)
            leftEdge rightEdge) := by
      apply
        (componentWindowOverlapLocus_nonempty_iff
          (descendContact
            (siblingContactState target)
            leftEdge rightEdge)).1
      rcases hbranchNonempty with
        ⟨point, sourcePoint, hsourcePoint, hpointEq⟩
      exact ⟨sourcePoint, hsourcePoint⟩
    let state : ProductiveContactState :=
      ⟨descendContact
          (siblingContactState target)
          leftEdge rightEdge,
        hdescendedOverlap,
        hclassification target leftEdge rightEdge
          hne hnonempty⟩
    rw [siblingImage_inter_eq_contactBranchLocus]
    exact
      volume_edgeAffine_image_eq_zero leftEdge.1
        (volume_component_eq_zero
          hclosure certificate state)
  · rw [not_nonempty_iff_eq_empty.mp hnonempty,
      measure_empty]

/-- Pairwise almost-everywhere disjointness of the sibling family. -/
theorem siblingImage_pairwise_aedisjoint
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    (target : CAPWindowClass) :
    Pairwise (fun
      leftEdge rightEdge : IncomingEdge target =>
        AEDisjoint volume
          (SiblingImage leftEdge)
          (SiblingImage rightEdge)) := by
  intro leftEdge rightEdge hne
  exact
    volume_siblingImage_inter_eq_zero
      hclosure certificate hclassification
      leftEdge rightEdge hne

/-! ## The twenty-four component-volume equations -/

/--
Each of the twenty-four component volumes is the exact sum of its incoming
sibling-image volumes.
-/
theorem volume_capInternalWindows_eq_sum_siblings
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    (target : CAPWindowClass) :
    volume
        (capInternalWindows target :
          Set CAPProjectionPlane) =
      ∑ edge : IncomingEdge target,
        volume (SiblingImage edge) := by
  rw [capInternalWindows_eq_iUnion_siblingImage]
  rw [measure_iUnion₀
    (siblingImage_pairwise_aedisjoint
      hclosure certificate hclassification target)
    (fun edge =>
      (measurableSet_siblingImage edge).nullMeasurableSet)]
  exact tsum_fintype _

/--
Exact graph-directed area equation for every oriented CAP component.
-/
theorem volume_capInternalWindows_equation
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    (target : CAPWindowClass) :
    volume
        (capInternalWindows target :
          Set CAPProjectionPlane) =
      ‖etaConjReal‖₊ ^ (2 : ℕ) *
        ∑ edge : IncomingEdge target,
          volume
            (capInternalWindows
              (edgeSource edge.1) :
                Set CAPProjectionPlane) := by
  rw [volume_capInternalWindows_eq_sum_siblings
    hclosure certificate hclassification target]
  simp_rw [volume_siblingImage]
  rw [Finset.mul_sum]

/-! ## Aggregation over the six orientations -/

/-- Incoming edges with a fixed *unoriented* target metatile kind. -/
abbrev IncomingEdgeOfKind
    (child : MetaTile) :=
  Σ orientation : Fin 6,
    IncomingEdge (child, orientation)

/-- All window edges whose target has a fixed metatile kind. -/
abbrev WindowEdgeToKind
    (child : MetaTile) :=
  {edge : CAPWindowEdge //
    (edgeTarget edge).1 = child}

/--
Forgetting the target orientation identifies the dependent family of
incoming edges with the corresponding subtype of the global edge carrier.
-/
def incomingEdgeOfKindEquiv
    (child : MetaTile) :
    IncomingEdgeOfKind child ≃
      WindowEdgeToKind child where
  toFun bundled :=
    ⟨bundled.2.1,
      congrArg Prod.fst bundled.2.2⟩
  invFun edge :=
    ⟨(edgeTarget edge.1).2,
      ⟨edge.1, by
        apply Prod.ext
        · exact edge.2
        · rfl⟩⟩
  left_inv bundled := by
    rcases bundled with
      ⟨orientation, ⟨edge, hedge⟩⟩
    cases hedge
    rfl
  right_inv edge := by
    rcases edge with ⟨edge, hedge⟩
    apply Subtype.ext
    rfl

/-- Slots in one parent whose child has a fixed metatile kind. -/
abbrev ChildSlotOfType
    (parent child : MetaTile) :=
  {slot : ChildSlot parent //
    childType parent slot = child}

/--
An edge targeting `child` is equivalently an oriented parent together with
a source slot of child type `child`.
-/
def windowEdgeToKindEquiv
    (child : MetaTile) :
    WindowEdgeToKind child ≃
      Σ parentClass : CAPWindowClass,
        ChildSlotOfType parentClass.1 child where
  toFun edge :=
    ⟨edge.1.1,
      ⟨edge.1.2, edge.2⟩⟩
  invFun occurrence :=
    ⟨⟨occurrence.1, occurrence.2.1⟩,
      occurrence.2.2⟩
  left_inv edge := by
    rcases edge with ⟨⟨parentClass, slot⟩, hedge⟩
    rfl
  right_inv occurrence := by
    rcases occurrence with
      ⟨parentClass, ⟨slot, hslot⟩⟩
    rfl

/--
The finite slot count in the dependent source table is exactly the
authenticated incidence entry.
-/
theorem card_childSlotOfType_eq_incidence
    (parent child : MetaTile) :
    Fintype.card (ChildSlotOfType parent child) =
      incidence parent child := by
  fin_cases parent <;> fin_cases child <;> decide

/-- Six-orientation sum of an arbitrary component mass. -/
def kindMass
    {M : Type*} [AddCommMonoid M]
    (mass : CAPWindowClass → M)
    (kind : MetaTile) : M :=
  ∑ orientation : Fin 6,
    mass (kind, orientation)

/-- Transpose incidence action over an arbitrary additive mass type. -/
def incidenceMassAction
    {M : Type*} [AddCommMonoid M]
    (mass : MetaTile → M) :
    MetaTile → M
  | H =>
      3 • mass H + mass T +
        2 • mass P + 2 • mass F
  | T => mass H
  | P =>
      3 • mass H + mass P + mass F
  | F =>
      3 • mass H + 2 • mass P +
        3 • mass F

/-- Exhaustive four-state sum in the repository's `H,T,P,F` order. -/
theorem sum_metaTile
    {M : Type*} [AddCommMonoid M]
    (value : MetaTile → M) :
    (∑ tile : MetaTile, value tile) =
      value H + value T + value P + value F := by
  have huniv :
      (Finset.univ : Finset MetaTile) =
        {H, T, P, F} := by
    decide
  rw [huniv]
  simp [add_assoc]

/--
Exact finite combinatorial reduction of the twenty-four oriented incoming
sums to the published four-state transpose incidence action.
-/
theorem sum_incoming_source_mass_eq_incidenceMassAction
    {M : Type*} [AddCommMonoid M]
    (mass : CAPWindowClass → M)
    (child : MetaTile) :
    (∑ orientation : Fin 6,
        ∑ edge : IncomingEdge (child, orientation),
          mass (edgeSource edge.1)) =
      incidenceMassAction (kindMass mass) child := by
  calc
    (∑ orientation : Fin 6,
        ∑ edge : IncomingEdge (child, orientation),
          mass (edgeSource edge.1)) =
        ∑ bundled : IncomingEdgeOfKind child,
          mass (edgeSource bundled.2.1) := by
      rw [Fintype.sum_sigma]
    _ =
        ∑ edge : WindowEdgeToKind child,
          mass (edgeSource edge.1) := by
      exact
        Fintype.sum_equiv
          (incomingEdgeOfKindEquiv child)
          (fun bundled =>
            mass (edgeSource bundled.2.1))
          (fun edge =>
            mass (edgeSource edge.1))
          (fun _ => rfl)
    _ =
        ∑ occurrence :
            Σ parentClass : CAPWindowClass,
              ChildSlotOfType parentClass.1 child,
          mass occurrence.1 := by
      exact
        Fintype.sum_equiv
          (windowEdgeToKindEquiv child)
          (fun edge =>
            mass (edgeSource edge.1))
          (fun occurrence =>
            mass occurrence.1)
          (fun _ => rfl)
    _ =
        ∑ parentClass : CAPWindowClass,
          ∑ _slot :
              ChildSlotOfType parentClass.1 child,
            mass parentClass := by
      rw [Fintype.sum_sigma]
    _ =
        ∑ parentClass : CAPWindowClass,
          incidence parentClass.1 child •
            mass parentClass := by
      apply Finset.sum_congr rfl
      intro parentClass _
      rw [← card_childSlotOfType_eq_incidence]
      simp
    _ =
        ∑ parent : MetaTile,
          incidence parent child •
            kindMass mass parent := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro parent _
      rw [kindMass, ← Finset.sum_nsmul]
    _ =
        incidenceMassAction (kindMass mass) child := by
      rw [sum_metaTile]
      fin_cases child <;>
        simp [incidenceMassAction, incidence,
          substitutionWord, add_assoc]

/-- Multiplicity-counted area of all six oriented components of one kind. -/
def kindWindowVolume
    (kind : MetaTile) : ENNReal :=
  kindMass
    (fun target =>
      volume
        (capInternalWindows target :
          Set CAPProjectionPlane))
    kind

/--
The aggregated component-area vector obeys the same exact transpose
incidence eigen-equation as the source frequency vector.
-/
theorem kindWindowVolume_equation
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    (child : MetaTile) :
    kindWindowVolume child =
      ‖etaConjReal‖₊ ^ (2 : ℕ) *
        incidenceMassAction kindWindowVolume child := by
  unfold kindWindowVolume kindMass
  calc
    (∑ orientation : Fin 6,
        volume
          (capInternalWindows
            (child, orientation) :
              Set CAPProjectionPlane)) =
        ∑ orientation : Fin 6,
          ‖etaConjReal‖₊ ^ (2 : ℕ) *
            ∑ edge :
                IncomingEdge (child, orientation),
              volume
                (capInternalWindows
                  (edgeSource edge.1) :
                    Set CAPProjectionPlane) := by
      apply Finset.sum_congr rfl
      intro orientation _
      exact
        volume_capInternalWindows_equation
          hclosure certificate hclassification
          (child, orientation)
    _ =
        ‖etaConjReal‖₊ ^ (2 : ℕ) *
          ∑ orientation : Fin 6,
            ∑ edge :
                IncomingEdge (child, orientation),
              volume
                (capInternalWindows
                  (edgeSource edge.1) :
                    Set CAPProjectionPlane) := by
      rw [Finset.mul_sum]
    _ =
        ‖etaConjReal‖₊ ^ (2 : ℕ) *
          incidenceMassAction
            (kindMass
              (fun target =>
                volume
                  (capInternalWindows target :
                    Set CAPProjectionPlane)))
            child := by
      rw [
        sum_incoming_source_mass_eq_incidenceMassAction
          (fun target =>
            volume
              (capInternalWindows target :
                Set CAPProjectionPlane))
          child]

/-! ## Real-valued Perron--Frobenius form -/

/-- Real planar volume of one oriented component. -/
def componentWindowVolumeReal
    (target : CAPWindowClass) : ℝ :=
  volume.real
    (capInternalWindows target :
      Set CAPProjectionPlane)

/-- Six-orientation real volume of one metatile kind. -/
def kindWindowVolumeReal
    (kind : MetaTile) : ℝ :=
  kindMass componentWindowVolumeReal kind

/-- Every compact component has finite planar volume. -/
theorem volume_capInternalWindows_ne_top
    (target : CAPWindowClass) :
    volume
        (capInternalWindows target :
          Set CAPProjectionPlane) ≠ ⊤ :=
  ne_of_lt
    (capInternalWindows target).isCompact.measure_lt_top

/-- Real-valued form of each exact component area equation. -/
theorem componentWindowVolumeReal_equation
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    (target : CAPWindowClass) :
    componentWindowVolumeReal target =
      etaConjReal ^ 2 *
        ∑ edge : IncomingEdge target,
          componentWindowVolumeReal
            (edgeSource edge.1) := by
  unfold componentWindowVolumeReal
  rw [Measure.real_def,
    volume_capInternalWindows_equation
      hclosure certificate hclassification target,
    ENNReal.toReal_mul]
  rw [ENNReal.toReal_sum]
  · have hetaNorm :
        ‖etaConjReal‖ = etaConjReal := by
      exact abs_of_pos etaConjReal_pos
    simp only [Measure.real_def]
    congr 1
    simp [hetaNorm]
  · intro edge _
    exact
      volume_capInternalWindows_ne_top
        (edgeSource edge.1)

/--
The aggregated real area vector is a right eigenvector of the authenticated
transpose incidence action with eigenvalue `η₊²`.
-/
theorem kindWindowVolumeReal_eigen
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification)
    (child : MetaTile) :
    incidenceMassAction kindWindowVolumeReal child =
      etaReal ^ 2 * kindWindowVolumeReal child := by
  have hequation :
      kindWindowVolumeReal child =
        etaConjReal ^ 2 *
          incidenceMassAction
            kindWindowVolumeReal child := by
    unfold kindWindowVolumeReal kindMass
    calc
      (∑ orientation : Fin 6,
          componentWindowVolumeReal
            (child, orientation)) =
          ∑ orientation : Fin 6,
            etaConjReal ^ 2 *
              ∑ edge :
                  IncomingEdge (child, orientation),
                componentWindowVolumeReal
                  (edgeSource edge.1) := by
        apply Finset.sum_congr rfl
        intro orientation _
        exact
          componentWindowVolumeReal_equation
            hclosure certificate hclassification
            (child, orientation)
      _ =
          etaConjReal ^ 2 *
            ∑ orientation : Fin 6,
              ∑ edge :
                  IncomingEdge (child, orientation),
                componentWindowVolumeReal
                  (edgeSource edge.1) := by
        rw [Finset.mul_sum]
      _ =
          etaConjReal ^ 2 *
            incidenceMassAction
              (kindMass componentWindowVolumeReal)
              child := by
        rw [
          sum_incoming_source_mass_eq_incidenceMassAction
            componentWindowVolumeReal child]
  have hunit :
      etaReal ^ 2 * etaConjReal ^ 2 = 1 := by
    calc
      etaReal ^ 2 * etaConjReal ^ 2 =
          (etaReal * etaConjReal) ^ 2 := by
        ring
      _ = 1 := by
        rw [etaReal_mul_etaConjReal]
        norm_num
  calc
    incidenceMassAction kindWindowVolumeReal child =
        1 *
          incidenceMassAction kindWindowVolumeReal child := by
      rw [one_mul]
    _ =
        (etaReal ^ 2 * etaConjReal ^ 2) *
          incidenceMassAction kindWindowVolumeReal child := by
      rw [hunit]
    _ =
        etaReal ^ 2 *
          (etaConjReal ^ 2 *
            incidenceMassAction
              kindWindowVolumeReal child) := by
      ring
    _ =
        etaReal ^ 2 *
          kindWindowVolumeReal child := by
      rw [← hequation]

/--
Independent source authentication: the published frequency vector obeys the
same real transpose-incidence eigen-equation.
-/
theorem capMetatileFrequencyReal_eigen
    (child : MetaTile) :
    incidenceMassAction
        capMetatileFrequencyReal child =
      etaReal ^ 2 *
        capMetatileFrequencyReal child := by
  have hetaPhi :
      etaReal = capPhiReal ^ 2 := by
    rw [capPhiReal]
    nlinarith [etaReal_relation]
  have hetaSq :
      etaReal ^ 2 =
        3 * capPhiReal + 2 := by
    rw [hetaPhi]
    calc
      (capPhiReal ^ 2) ^ 2 =
          (capPhiReal + 1) ^ 2 := by
        rw [capPhiReal_relation]
      _ = 3 * capPhiReal + 2 := by
        nlinarith [capPhiReal_relation]
  fin_cases child <;>
    simp only [incidenceMassAction,
      capMetatileFrequencyReal_H,
      capMetatileFrequencyReal_T,
      capMetatileFrequencyReal_P,
      capMetatileFrequencyReal_F,
      nsmul_eq_mul] <;>
    nlinarith [capPhiReal_relation, hetaSq]

/--
The authenticated `η₊²` eigenspace of the four-state transpose-incidence
action is one-dimensional.  Thus every real kind-mass eigenvector is a
single scalar multiple of the published CAP frequency vector.

This is an explicit four-state calculation, not an invocation of an abstract
Perron--Frobenius uniqueness theorem.
-/
theorem incidenceMassAction_eigen_eq_smul_frequency
    (mass : MetaTile → ℝ)
    (heigen :
      ∀ child : MetaTile,
        incidenceMassAction mass child =
          etaReal ^ 2 * mass child) :
    ∃ scale : ℝ,
      ∀ kind : MetaTile,
        mass kind =
          scale * capMetatileFrequencyReal kind := by
  let scale : ℝ := 3 * mass H
  let lambda : ℝ := etaReal ^ 2
  have hlambda_pos : 0 < lambda := by
    exact pow_pos etaReal_pos 2
  have hlambda_ne : lambda ≠ 0 :=
    ne_of_gt hlambda_pos
  have hlambda_polynomial :
      lambda ^ 2 - 7 * lambda + 1 = 0 := by
    dsimp [lambda]
    calc
      (etaReal ^ 2) ^ 2 -
            7 * etaReal ^ 2 + 1 =
          (etaReal ^ 2 - 3 * etaReal + 1) *
            (etaReal ^ 2 + 3 * etaReal + 1) := by
        ring
      _ = 0 := by
        rw [etaReal_relation]
        ring
  have hcoefficient :
      2 - (lambda - 3) * (lambda - 1) =
        -3 * lambda := by
    nlinarith [hlambda_polynomial]
  have hmassT := heigen T
  have hmassP := heigen P
  have hmassF := heigen F
  have hfrequencyT :=
    capMetatileFrequencyReal_eigen T
  have hfrequencyP :=
    capMetatileFrequencyReal_eigen P
  have hfrequencyF :=
    capMetatileFrequencyReal_eigen F
  simp only [incidenceMassAction, nsmul_eq_mul] at hmassT hmassP hmassF
  simp only [incidenceMassAction, nsmul_eq_mul] at hfrequencyT hfrequencyP hfrequencyF
  change mass H = lambda * mass T at hmassT
  change
    3 * mass H + mass P + mass F =
      lambda * mass P at hmassP
  change
    3 * mass H + 2 * mass P + 3 * mass F =
      lambda * mass F at hmassF
  change
    capMetatileFrequencyReal H =
      lambda * capMetatileFrequencyReal T at hfrequencyT
  change
    3 * capMetatileFrequencyReal H +
          capMetatileFrequencyReal P +
          capMetatileFrequencyReal F =
      lambda * capMetatileFrequencyReal P at hfrequencyP
  change
    3 * capMetatileFrequencyReal H +
          2 * capMetatileFrequencyReal P +
          3 * capMetatileFrequencyReal F =
      lambda * capMetatileFrequencyReal F at hfrequencyF
  have hscaleH :
      scale * capMetatileFrequencyReal H =
        mass H := by
    dsimp [scale]
    rw [capMetatileFrequencyReal_H]
    ring
  let deltaT : ℝ :=
    mass T -
      scale * capMetatileFrequencyReal T
  let deltaP : ℝ :=
    mass P -
      scale * capMetatileFrequencyReal P
  let deltaF : ℝ :=
    mass F -
      scale * capMetatileFrequencyReal F
  have hdeltaT_scaled :
      lambda * deltaT = 0 := by
    dsimp [deltaT]
    calc
      lambda *
            (mass T -
              scale *
                capMetatileFrequencyReal T) =
          lambda * mass T -
            scale *
              (lambda *
                capMetatileFrequencyReal T) := by
        ring
      _ =
          mass H -
            scale *
              capMetatileFrequencyReal H := by
        rw [← hmassT, ← hfrequencyT]
      _ = 0 := by
        rw [hscaleH]
        ring
  have hdeltaT : deltaT = 0 :=
    (mul_eq_zero.mp hdeltaT_scaled).resolve_left
      hlambda_ne
  have hmassP_tail :
      mass P + mass F =
        lambda * mass P - 3 * mass H := by
    linarith
  have hfrequencyP_tail :
      capMetatileFrequencyReal P +
          capMetatileFrequencyReal F =
        lambda *
            capMetatileFrequencyReal P -
          3 * capMetatileFrequencyReal H := by
    linarith
  have hdeltaPF :
      deltaP + deltaF =
        lambda * deltaP := by
    dsimp [deltaP, deltaF]
    calc
      (mass P -
            scale *
              capMetatileFrequencyReal P) +
          (mass F -
            scale *
              capMetatileFrequencyReal F) =
          (mass P + mass F) -
            scale *
              (capMetatileFrequencyReal P +
                capMetatileFrequencyReal F) := by
        ring
      _ =
          (lambda * mass P - 3 * mass H) -
            scale *
              (lambda *
                  capMetatileFrequencyReal P -
                3 *
                  capMetatileFrequencyReal H) := by
        rw [hmassP_tail, hfrequencyP_tail]
      _ =
          lambda *
              (mass P -
                scale *
                  capMetatileFrequencyReal P) +
            3 *
              (scale *
                  capMetatileFrequencyReal H -
                mass H) := by
        ring
      _ =
          lambda *
            (mass P -
              scale *
                capMetatileFrequencyReal P) := by
        rw [hscaleH]
        ring
  have hmassF_tail :
      2 * mass P + 3 * mass F =
        lambda * mass F - 3 * mass H := by
    linarith
  have hfrequencyF_tail :
      2 * capMetatileFrequencyReal P +
          3 * capMetatileFrequencyReal F =
        lambda *
            capMetatileFrequencyReal F -
          3 * capMetatileFrequencyReal H := by
    linarith
  have hdeltaFP :
      2 * deltaP + 3 * deltaF =
        lambda * deltaF := by
    dsimp [deltaP, deltaF]
    calc
      2 *
            (mass P -
              scale *
                capMetatileFrequencyReal P) +
          3 *
            (mass F -
              scale *
                capMetatileFrequencyReal F) =
          (2 * mass P + 3 * mass F) -
            scale *
              (2 *
                  capMetatileFrequencyReal P +
                3 *
                  capMetatileFrequencyReal F) := by
        ring
      _ =
          (lambda * mass F - 3 * mass H) -
            scale *
              (lambda *
                  capMetatileFrequencyReal F -
                3 *
                  capMetatileFrequencyReal H) := by
        rw [hmassF_tail, hfrequencyF_tail]
      _ =
          lambda *
              (mass F -
                scale *
                  capMetatileFrequencyReal F) +
            3 *
              (scale *
                  capMetatileFrequencyReal H -
                mass H) := by
        ring
      _ =
          lambda *
            (mass F -
              scale *
                capMetatileFrequencyReal F) := by
        rw [hscaleH]
        ring
  have hdeltaF_from_P :
      deltaF = (lambda - 1) * deltaP := by
    linarith
  have hdeltaP_from_F :
      2 * deltaP =
        (lambda - 3) * deltaF := by
    linarith
  have hdeltaP_coefficient :
      (2 - (lambda - 3) * (lambda - 1)) *
          deltaP =
        0 := by
    calc
      (2 - (lambda - 3) * (lambda - 1)) *
            deltaP =
          2 * deltaP -
            (lambda - 3) *
              ((lambda - 1) * deltaP) := by
        ring
      _ =
          2 * deltaP -
            (lambda - 3) * deltaF := by
        rw [← hdeltaF_from_P]
      _ = 0 := by
        rw [hdeltaP_from_F]
        ring
  rw [hcoefficient] at hdeltaP_coefficient
  have hnegative_coefficient_ne :
      -3 * lambda ≠ 0 :=
    mul_ne_zero (by norm_num) hlambda_ne
  have hdeltaP : deltaP = 0 :=
    (mul_eq_zero.mp hdeltaP_coefficient).resolve_left
      hnegative_coefficient_ne
  have hdeltaF : deltaF = 0 := by
    rw [hdeltaF_from_P, hdeltaP, mul_zero]
  refine ⟨scale, ?_⟩
  intro kind
  fin_cases kind
  · exact hscaleH.symm
  · dsimp [deltaT] at hdeltaT
    linarith
  · dsimp [deltaP] at hdeltaP
    linarith
  · dsimp [deltaF] at hdeltaF
    linarith

/--
Consequently, the boundary-nullity branch fixes the relative kind-window
areas uniquely.  It leaves exactly one real scalar, which the independent
source-density realization must determine.
-/
theorem kindWindowVolumeReal_eq_smul_frequency
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctSiblingClassification) :
    ∃ scale : ℝ,
      ∀ kind : MetaTile,
        kindWindowVolumeReal kind =
          scale * capMetatileFrequencyReal kind :=
  incidenceMassAction_eigen_eq_smul_frequency
    kindWindowVolumeReal
    (kindWindowVolumeReal_eigen
      hclosure certificate hclassification)

/-! ## Cross-component union and total volume -/

/-- Zero-shift contact between two (possibly differently colored) windows. -/
def componentContactState
    (left right : CAPWindowClass) :
    CAPWindowContactState where
  left := left
  right := right
  shift := 0

theorem componentWindow_inter_eq_overlapLocus
    (left right : CAPWindowClass) :
    (capInternalWindows left :
        Set CAPProjectionPlane) ∩
      (capInternalWindows right :
        Set CAPProjectionPlane) =
      ComponentWindowOverlapLocus
        (componentContactState left right) := by
  ext point
  constructor
  · rintro ⟨hleft, hright⟩
    exact
      ⟨hleft, point, hright, by
        simp [componentContactState]⟩
  · rintro
      ⟨hleft, rightPoint, hright, hequality⟩
    constructor
    · exact hleft
    · have : point = rightPoint := by
        apply Prod.ext
        · simpa [componentContactState] using
            congrArg Prod.fst hequality
        · simpa [componentContactState] using
            congrArg Prod.snd hequality
      rwa [this]

/-!
The minimal cross-component analogue of sibling classification.  It is
needed only if one wants the measure of the *set-theoretic union* of all
twenty-four components rather than their multiplicity-counted total.
-/
def NonemptyDistinctComponentClassification : Prop :=
  ∀ (left right : CAPWindowClass),
    left ≠ right →
    ((capInternalWindows left :
        Set CAPProjectionPlane) ∩
      (capInternalWindows right :
        Set CAPProjectionPlane)).Nonempty →
    GeometricContact
      (componentContactState left right)

theorem volume_componentWindow_inter_eq_zero
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctComponentClassification)
    (left right : CAPWindowClass)
    (hne : left ≠ right) :
    volume
        ((capInternalWindows left :
            Set CAPProjectionPlane) ∩
          (capInternalWindows right :
            Set CAPProjectionPlane)) = 0 := by
  by_cases hnonempty :
      ((capInternalWindows left :
          Set CAPProjectionPlane) ∩
        (capInternalWindows right :
          Set CAPProjectionPlane)).Nonempty
  · have hoverlap :
        GenuineWindowOverlap
          (componentContactState left right) := by
      apply
        (componentWindowOverlapLocus_nonempty_iff
          (componentContactState left right)).1
      rwa [← componentWindow_inter_eq_overlapLocus]
    let state : ProductiveContactState :=
      ⟨componentContactState left right,
        hoverlap,
        hclassification left right hne hnonempty⟩
    rw [componentWindow_inter_eq_overlapLocus]
    exact volume_component_eq_zero
      hclosure certificate state
  · rw [not_nonempty_iff_eq_empty.mp hnonempty,
      measure_empty]

theorem componentWindow_pairwise_aedisjoint
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctComponentClassification) :
    Pairwise (fun left right : CAPWindowClass =>
      AEDisjoint volume
        (capInternalWindows left :
          Set CAPProjectionPlane)
        (capInternalWindows right :
          Set CAPProjectionPlane)) := by
  intro left right hne
  exact
    volume_componentWindow_inter_eq_zero
      hclosure certificate hclassification
      left right hne

/--
If distinct colored components meet only through classified productive
contacts, the total-window volume is their exact finite sum.
-/
theorem volume_capTotalInternalWindow_eq_sum_components
    (hclosure : ProductiveBranchClosure)
    (certificate : BoundaryDimensionCertificate)
    (hclassification :
      NonemptyDistinctComponentClassification) :
    volume
        (CAPTotalInternalWindow.capTotalInternalWindow :
          Set CAPProjectionPlane) =
      ∑ target : CAPWindowClass,
        volume
          (capInternalWindows target :
            Set CAPProjectionPlane) := by
  change
    volume
        (⋃ target : CAPWindowClass,
          (capInternalWindows target :
            Set CAPProjectionPlane)) = _
  rw [measure_iUnion₀
    (componentWindow_pairwise_aedisjoint
      hclosure certificate hclassification)
    (fun target =>
      (capInternalWindows target).isCompact.measurableSet
        |>.nullMeasurableSet)]
  exact tsum_fintype _

/-! ## Source-density normalization and the exact remaining bridge -/

/--
The standard model-set density bridge, stated without assuming a target
window area:

`source control-point density = lattice density × actual total-window area`.

All three scalar expressions on the left and in the lattice factor have
already been derived from authenticated PF frequencies, polygon areas, and
the exact Minkowski determinant.  What remains in this proposition is the
geometric identification of the actual control-point set with the
cut-and-project window.

This premise is independent of the sibling/contact branch above.  Branch
closure, a boundary-dimension certificate, and contact classification prove
the homogeneous component-volume equations and almost-everywhere
disjointness.  They do not prove this absolute density normalization.
-/
def CAPControlPointDensityRealization : Prop :=
  capControlPointDensityExpression =
    capMinkowskiLatticeDensityExpression *
      volume.real
        (capTotalInternalWindow :
          Set CAPProjectionPlane)

/--
The authenticated source density ledger forces the actual total-window area
once the model-set density realization is supplied.  No positivity or
candidate-area equality is assumed.
-/
theorem volumeReal_capTotalInternalWindow_eq_source_area
    (hdensity : CAPControlPointDensityRealization) :
    volume.real
        (capTotalInternalWindow :
          Set CAPProjectionPlane) =
      capTotalWindowAreaExpression := by
  have hequality :
      capMinkowskiLatticeDensityExpression *
          volume.real
            (capTotalInternalWindow :
              Set CAPProjectionPlane) =
        capMinkowskiLatticeDensityExpression *
          capTotalWindowAreaExpression :=
    hdensity.symm.trans
      capDensityExpressions_agree
  rw [capMinkowskiLatticeDensityExpression_eq] at hequality
  linarith

/-- ENNReal-valued actual source-area equality. -/
theorem volume_capTotalInternalWindow_eq_source_area
    (hdensity : CAPControlPointDensityRealization) :
    volume
        (capTotalInternalWindow :
          Set CAPProjectionPlane) =
      ENNReal.ofReal
        capTotalWindowAreaExpression := by
  have hfinite :
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) ≠ ⊤ :=
    ne_of_lt capTotalInternalWindow.isCompact.measure_lt_top
  calc
    volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        ENNReal.ofReal
          (volume
            (capTotalInternalWindow :
              Set CAPProjectionPlane)).toReal :=
      (ENNReal.ofReal_toReal hfinite).symm
    _ =
        ENNReal.ofReal
          (volume.real
            (capTotalInternalWindow :
              Set CAPProjectionPlane)) := by
      rw [Measure.real_def]
    _ =
        ENNReal.ofReal
          capTotalWindowAreaExpression := by
      rw [volumeReal_capTotalInternalWindow_eq_source_area
        hdensity]

/--
The exact upper inclusion now in the library combines with the derived
source area to identify the abstract total attractor with the published
regular hexagon.
-/
theorem capTotalInternalWindow_eq_regularHexagon_of_density_realization
    (hdensity : CAPControlPointDensityRealization) :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) =
      capRegularHexagonCandidate := by
  apply
    capTotalInternalWindow_eq_regularHexagon_iff_volume_eq_source_area.2
  rw [
    volume_capTotalInternalWindow_eq_source_area
      hdensity,
    capRegularHexagonCandidateAreaExpression_eq]

end

end CAPWindowVolumeEquations
end HatHull
end EEPRH
