import EEPRH.HatHull.CAPFrontierBoundaryCarrier
import EEPRH.AnalyticEEP.PFMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Interior disjointness from exact CAP mass balance

The graph-directed equations for the twenty-four CAP internal windows are
set-theoretic union equations before any boundary regularity input is used.
Consequently planar volume always gives a *subeigenvector* inequality.

This file proves that the inequality has no slack.  The reason is finite and
exact: the published Hat substitution has a strictly positive dual
Perron--Frobenius vector, and the internal contraction factor is the reciprocal
of its Perron eigenvalue.  Pairing the twenty-four volume inequalities with
that vector makes the sum of all nonnegative slacks equal to zero.  Hence every
oriented component equation is an equality.

Equality in the finite union bound then forces distinct incoming sibling
pieces to intersect only in a planar null set.  Since an open null set is
empty, their interiors are disjoint.  Thus
`DistinctSiblingInteriorDisjointness` is a theorem of the exact CAP window
system; it is not an additional geometric premise.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowInteriorDisjointness

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPWindowVolumeEquations
open CAPFrontierBoundaryCarrier
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Unconditional real-volume subeigenvector inequalities -/

/-- Real planar volume of one sibling image. -/
theorem volumeReal_siblingImage
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    volume.real (SiblingImage edge) =
      etaConjReal ^ 2 *
        componentWindowVolumeReal
          (edgeSource edge.1) := by
  rw [Measure.real_def, volume_siblingImage,
    ENNReal.toReal_mul]
  have hetaNorm :
      ‖etaConjReal‖ = etaConjReal :=
    abs_of_pos etaConjReal_pos
  simp only [componentWindowVolumeReal,
    Measure.real_def]
  congr 1
  simp [hetaNorm]

/--
Before proving disjointness, every component volume is bounded by the sum of
the volumes of its incoming sibling pieces.
-/
theorem componentWindowVolumeReal_le
    (target : CAPWindowClass) :
    componentWindowVolumeReal target ≤
      etaConjReal ^ 2 *
        ∑ edge : IncomingEdge target,
          componentWindowVolumeReal
            (edgeSource edge.1) := by
  change
    volume.real
        (capInternalWindows target :
          Set CAPProjectionPlane) ≤
      etaConjReal ^ 2 *
        ∑ edge : IncomingEdge target,
          volume.real
            (capInternalWindows
              (edgeSource edge.1) :
                Set CAPProjectionPlane)
  rw [capInternalWindows_eq_iUnion_siblingImage]
  calc
    volume.real
        (⋃ edge : IncomingEdge target,
          SiblingImage edge) ≤
        ∑ edge : IncomingEdge target,
          volume.real (SiblingImage edge) :=
      MeasureTheory.measureReal_iUnion_fintype_le _
    _ =
        ∑ edge : IncomingEdge target,
          etaConjReal ^ 2 *
            volume.real
              (capInternalWindows
                (edgeSource edge.1) :
                  Set CAPProjectionPlane) := by
      apply Finset.sum_congr rfl
      intro edge _
      exact volumeReal_siblingImage edge
    _ =
        etaConjReal ^ 2 *
          ∑ edge : IncomingEdge target,
            volume.real
              (capInternalWindows
                (edgeSource edge.1) :
                  Set CAPProjectionPlane) := by
      rw [Finset.mul_sum]

/--
The six-orientation kind volumes form a subeigenvector of the authenticated
transpose incidence action.
-/
theorem kindWindowVolumeReal_le
    (child : MetaTile) :
    kindWindowVolumeReal child ≤
      etaConjReal ^ 2 *
        incidenceMassAction
          kindWindowVolumeReal child := by
  unfold kindWindowVolumeReal kindMass
  calc
    (∑ orientation : Fin 6,
        componentWindowVolumeReal
          (child, orientation)) ≤
        ∑ orientation : Fin 6,
          etaConjReal ^ 2 *
            ∑ edge :
                IncomingEdge (child, orientation),
              componentWindowVolumeReal
                (edgeSource edge.1) := by
      apply Finset.sum_le_sum
      intro orientation _
      exact
        componentWindowVolumeReal_le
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

/-! ## Exact Perron--Frobenius slack cancellation -/

/-- Pair a four-state mass vector with the positive Hat PF area weights. -/
def pfMassPairing
    (mass : MetaTile → ℝ) : ℝ :=
  ∑ tile : MetaTile,
    pfWeight tile * mass tile

/--
The PF pairing turns the transpose incidence action into multiplication by
the exact area scale.
-/
theorem pfMassPairing_incidenceMassAction
    (mass : MetaTile → ℝ) :
    pfMassPairing
        (incidenceMassAction mass) =
      areaScale * pfMassPairing mass := by
  have hH :
      3 * pfWeight H + pfWeight T +
          3 * pfWeight P + 3 * pfWeight F =
        areaScale * pfWeight H := by
    have hbalance := childWeightSum_eq H
    simp [childWeightSum, substitutionWord] at hbalance
    linarith
  have hT :
      pfWeight H =
        areaScale * pfWeight T := by
    simpa [childWeightSum, substitutionWord]
      using childWeightSum_eq T
  have hP :
      2 * pfWeight H + pfWeight P +
          2 * pfWeight F =
        areaScale * pfWeight P := by
    have hbalance := childWeightSum_eq P
    simp [childWeightSum, substitutionWord] at hbalance
    linarith
  have hF :
      2 * pfWeight H + pfWeight P +
          3 * pfWeight F =
        areaScale * pfWeight F := by
    have hbalance := childWeightSum_eq F
    simp [childWeightSum, substitutionWord] at hbalance
    linarith
  unfold pfMassPairing
  rw [CAPWindowVolumeEquations.sum_metaTile,
    CAPWindowVolumeEquations.sum_metaTile]
  simp only [incidenceMassAction, nsmul_eq_mul]
  calc
    pfWeight H *
          (3 * mass H + mass T +
            2 * mass P + 2 * mass F) +
        pfWeight T * mass H +
        pfWeight P *
          (3 * mass H + mass P + mass F) +
        pfWeight F *
          (3 * mass H + 2 * mass P +
            3 * mass F) =
      (3 * pfWeight H + pfWeight T +
          3 * pfWeight P + 3 * pfWeight F) *
            mass H +
        pfWeight H * mass T +
        (2 * pfWeight H + pfWeight P +
          2 * pfWeight F) * mass P +
        (2 * pfWeight H + pfWeight P +
          3 * pfWeight F) * mass F := by
      ring
    _ =
      areaScale * pfWeight H * mass H +
        areaScale * pfWeight T * mass T +
        areaScale * pfWeight P * mass P +
        areaScale * pfWeight F * mass F := by
      linear_combination
        mass H * hH + mass T * hT +
          mass P * hP + mass F * hF
    _ =
      areaScale *
        (pfWeight H * mass H +
          pfWeight T * mass T +
          pfWeight P * mass P +
          pfWeight F * mass F) := by
      ring

/-- Internal contraction squared is the reciprocal of the Hat area scale. -/
theorem etaConjReal_sq_mul_areaScale :
    etaConjReal ^ 2 * areaScale = 1 := by
  rw [areaScale]
  calc
    etaConjReal ^ 2 * etaReal ^ 2 =
        (etaConjReal * etaReal) ^ 2 := by
      ring
    _ = 1 := by
      rw [mul_comm, etaReal_mul_etaConjReal]
      norm_num

/--
The PF-weighted total of the component-volume upper bounds is exactly the
PF-weighted total component volume.
-/
theorem pfMassPairing_contracted_incidence
    (mass : MetaTile → ℝ) :
    pfMassPairing
        (fun child =>
          etaConjReal ^ 2 *
            incidenceMassAction mass child) =
      pfMassPairing mass := by
  unfold pfMassPairing
  calc
    (∑ tile : MetaTile,
        pfWeight tile *
          (etaConjReal ^ 2 *
            incidenceMassAction mass tile)) =
      etaConjReal ^ 2 *
        ∑ tile : MetaTile,
          pfWeight tile *
            incidenceMassAction mass tile := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tile _
      ring
    _ =
      etaConjReal ^ 2 *
        pfMassPairing
          (incidenceMassAction mass) := rfl
    _ =
      etaConjReal ^ 2 *
        (areaScale * pfMassPairing mass) := by
      rw [pfMassPairing_incidenceMassAction]
    _ = pfMassPairing mass := by
      rw [← mul_assoc,
        etaConjReal_sq_mul_areaScale,
        one_mul]

/--
Every kind-level subeigenvector inequality is an equality.  Positivity of the
dual PF vector prevents slack in any individual metatile coordinate.
-/
theorem kindWindowVolumeReal_equation_unconditional
    (child : MetaTile) :
    kindWindowVolumeReal child =
      etaConjReal ^ 2 *
        incidenceMassAction
          kindWindowVolumeReal child := by
  have htermLe :
      ∀ tile : MetaTile,
        pfWeight tile *
            kindWindowVolumeReal tile ≤
          pfWeight tile *
            (etaConjReal ^ 2 *
              incidenceMassAction
                kindWindowVolumeReal tile) := by
    intro tile
    exact
      mul_le_mul_of_nonneg_left
        (kindWindowVolumeReal_le tile)
        (pfWeight_pos tile).le
  have hsumEq :
      (∑ tile : MetaTile,
          pfWeight tile *
            kindWindowVolumeReal tile) =
        ∑ tile : MetaTile,
          pfWeight tile *
            (etaConjReal ^ 2 *
              incidenceMassAction
                kindWindowVolumeReal tile) := by
    exact
      (pfMassPairing_contracted_incidence
        kindWindowVolumeReal).symm
  have htermEq :
      pfWeight child *
          kindWindowVolumeReal child =
        pfWeight child *
          (etaConjReal ^ 2 *
            incidenceMassAction
              kindWindowVolumeReal child) := by
    exact
      (Finset.sum_eq_sum_iff_of_le
        (fun tile _ => htermLe tile)).mp
          hsumEq child (Finset.mem_univ child)
  exact
    (mul_left_cancel₀
      (ne_of_gt (pfWeight_pos child)))
      htermEq

/--
The equality also holds before orientation aggregation: every one of the
twenty-four component inequalities has zero slack.
-/
theorem componentWindowVolumeReal_equation_unconditional
    (target : CAPWindowClass) :
    componentWindowVolumeReal target =
      etaConjReal ^ 2 *
        ∑ edge : IncomingEdge target,
          componentWindowVolumeReal
            (edgeSource edge.1) := by
  rcases target with ⟨child, targetOrientation⟩
  have htermLe :
      ∀ orientation : Fin 6,
        componentWindowVolumeReal
            (child, orientation) ≤
          etaConjReal ^ 2 *
            ∑ edge :
                IncomingEdge (child, orientation),
              componentWindowVolumeReal
                (edgeSource edge.1) :=
    fun orientation =>
      componentWindowVolumeReal_le
        (child, orientation)
  have hsumEq :
      (∑ orientation : Fin 6,
          componentWindowVolumeReal
            (child, orientation)) =
        ∑ orientation : Fin 6,
          etaConjReal ^ 2 *
            ∑ edge :
                IncomingEdge (child, orientation),
              componentWindowVolumeReal
                (edgeSource edge.1) := by
    calc
      (∑ orientation : Fin 6,
          componentWindowVolumeReal
            (child, orientation)) =
        kindWindowVolumeReal child := rfl
      _ =
        etaConjReal ^ 2 *
          incidenceMassAction
            kindWindowVolumeReal child :=
        kindWindowVolumeReal_equation_unconditional
          child
      _ =
        etaConjReal ^ 2 *
          ∑ orientation : Fin 6,
            ∑ edge :
                IncomingEdge (child, orientation),
              componentWindowVolumeReal
                (edgeSource edge.1) := by
        rw [
          sum_incoming_source_mass_eq_incidenceMassAction
            componentWindowVolumeReal child]
        rfl
      _ =
        ∑ orientation : Fin 6,
          etaConjReal ^ 2 *
            ∑ edge :
                IncomingEdge (child, orientation),
              componentWindowVolumeReal
                (edgeSource edge.1) := by
        rw [Finset.mul_sum]
  exact
    (Finset.sum_eq_sum_iff_of_le
      (fun orientation _ => htermLe orientation)).mp
        hsumEq targetOrientation
        (Finset.mem_univ targetOrientation)

/--
Unconditional Perron eigen-equation for the aggregated real window-volume
vector.
-/
theorem kindWindowVolumeReal_eigen_unconditional
    (child : MetaTile) :
    incidenceMassAction kindWindowVolumeReal child =
      etaReal ^ 2 *
        kindWindowVolumeReal child := by
  have hequation :=
    kindWindowVolumeReal_equation_unconditional
      child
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
          incidenceMassAction
            kindWindowVolumeReal child := by
      rw [one_mul]
    _ =
        (etaReal ^ 2 * etaConjReal ^ 2) *
          incidenceMassAction
            kindWindowVolumeReal child := by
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
The relative kind-window volumes therefore lie unconditionally on the
published one-dimensional frequency ray.
-/
theorem kindWindowVolumeReal_eq_smul_frequency_unconditional :
    ∃ scale : ℝ,
      ∀ kind : MetaTile,
        kindWindowVolumeReal kind =
          scale *
            CAPDensityAlgebra.capMetatileFrequencyReal
              kind :=
  incidenceMassAction_eigen_eq_smul_frequency
    kindWindowVolumeReal
    kindWindowVolumeReal_eigen_unconditional

/-! ## Equality in the union bound and sibling-interior disjointness -/

/-- The real component measure is the exact sum of sibling real measures. -/
theorem componentWindowVolumeReal_eq_sum_siblings
    (target : CAPWindowClass) :
    componentWindowVolumeReal target =
      ∑ edge : IncomingEdge target,
        volume.real (SiblingImage edge) := by
  rw [componentWindowVolumeReal_equation_unconditional]
  calc
    etaConjReal ^ 2 *
          ∑ edge : IncomingEdge target,
            componentWindowVolumeReal
              (edgeSource edge.1) =
        ∑ edge : IncomingEdge target,
          etaConjReal ^ 2 *
            componentWindowVolumeReal
              (edgeSource edge.1) := by
      rw [Finset.mul_sum]
    _ =
        ∑ edge : IncomingEdge target,
          volume.real (SiblingImage edge) := by
      apply Finset.sum_congr rfl
      intro edge _
      rw [volumeReal_siblingImage]

/--
Removing one sibling from the finite family leaves the displayed complement
union.  This elementary identity makes the equality case of subadditivity
usable without choosing an enumeration.
-/
theorem iUnion_siblingImage_eq_union_complement
    {target : CAPWindowClass}
    (leftEdge : IncomingEdge target) :
    (⋃ edge : IncomingEdge target,
        SiblingImage edge) =
      SiblingImage leftEdge ∪
        ⋃ edge :
            {edge : IncomingEdge target //
              edge ≠ leftEdge},
          SiblingImage edge.1 := by
  ext point
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨edge, hedge⟩
    by_cases heq : edge = leftEdge
    · left
      simpa [heq] using hedge
    · right
      exact ⟨⟨edge, heq⟩, hedge⟩
  · rintro (hleft | ⟨edge, hedge⟩)
    · exact ⟨leftEdge, hleft⟩
    · exact ⟨edge.1, hedge⟩

/-- Exact decomposition of a finite sum into one edge and all other edges. -/
theorem sum_incomingEdge_eq_add_complement
    {target : CAPWindowClass}
    (leftEdge : IncomingEdge target)
    (value : IncomingEdge target → ℝ) :
    (∑ edge : IncomingEdge target, value edge) =
      value leftEdge +
        ∑ edge :
            {edge : IncomingEdge target //
              edge ≠ leftEdge},
          value edge.1 := by
  exact
    Fintype.sum_eq_add_sum_subtype_ne
      value leftEdge

/--
Every sibling is almost-everywhere disjoint from the union of all other
siblings.
-/
theorem volume_siblingImage_inter_complement_eq_zero
    {target : CAPWindowClass}
    (leftEdge : IncomingEdge target) :
    volume
        (SiblingImage leftEdge ∩
          ⋃ edge :
              {edge : IncomingEdge target //
                edge ≠ leftEdge},
            SiblingImage edge.1) = 0 := by
  let rest :
      Set CAPProjectionPlane :=
    ⋃ edge :
        {edge : IncomingEdge target //
          edge ≠ leftEdge},
      SiblingImage edge.1
  have hrestLe :
      volume.real rest ≤
        ∑ edge :
            {edge : IncomingEdge target //
              edge ≠ leftEdge},
          volume.real (SiblingImage edge.1) := by
    exact
      MeasureTheory.measureReal_iUnion_fintype_le _
  have hunion :
      volume.real
          (SiblingImage leftEdge ∪ rest) =
        volume.real (SiblingImage leftEdge) +
          ∑ edge :
              {edge : IncomingEdge target //
                edge ≠ leftEdge},
            volume.real (SiblingImage edge.1) := by
    calc
      volume.real
          (SiblingImage leftEdge ∪ rest) =
        componentWindowVolumeReal target := by
          change
            volume.real
                (SiblingImage leftEdge ∪ rest) =
              volume.real
                (capInternalWindows target :
                  Set CAPProjectionPlane)
          apply congrArg volume.real
          calc
            SiblingImage leftEdge ∪ rest =
                ⋃ edge : IncomingEdge target,
                  SiblingImage edge := by
              simpa [rest] using
                (iUnion_siblingImage_eq_union_complement
                  leftEdge).symm
            _ =
                (capInternalWindows target :
                  Set CAPProjectionPlane) :=
              (capInternalWindows_eq_iUnion_siblingImage
                target).symm
      _ =
        ∑ edge : IncomingEdge target,
          volume.real (SiblingImage edge) :=
        componentWindowVolumeReal_eq_sum_siblings
          target
      _ =
        volume.real (SiblingImage leftEdge) +
          ∑ edge :
              {edge : IncomingEdge target //
                edge ≠ leftEdge},
            volume.real (SiblingImage edge.1) :=
        sum_incomingEdge_eq_add_complement
          leftEdge _
  have hunionAdd :
      volume.real
          (SiblingImage leftEdge ∪ rest) =
        volume.real (SiblingImage leftEdge) +
          volume.real rest := by
    apply le_antisymm
    · exact measureReal_union_le _ _
    · calc
        volume.real (SiblingImage leftEdge) +
              volume.real rest ≤
            volume.real (SiblingImage leftEdge) +
              ∑ edge :
                  {edge : IncomingEdge target //
                    edge ≠ leftEdge},
                volume.real
                  (SiblingImage edge.1) :=
          add_le_add
            (le_refl
              (volume.real
                (SiblingImage leftEdge)))
            hrestLe
        _ =
            volume.real
              (SiblingImage leftEdge ∪ rest) :=
          hunion.symm
  have hinterReal :
      volume.real
          (SiblingImage leftEdge ∩ rest) = 0 := by
    have hformula :=
      measureReal_union_add_inter
        (MeasurableSet.iUnion
          (fun edge :
              {edge : IncomingEdge target //
                edge ≠ leftEdge} =>
            measurableSet_siblingImage edge.1))
        (isCompact_siblingImage leftEdge).measure_lt_top.ne
        (by
          apply
            measure_ne_top_of_subset
              (show
                rest ⊆
                  (capInternalWindows target :
                    Set CAPProjectionPlane) by
                intro point hpoint
                rw [
                  capInternalWindows_eq_iUnion_siblingImage]
                rcases Set.mem_iUnion.1 hpoint with
                  ⟨edge, hedge⟩
                exact
                  Set.mem_iUnion.2
                    ⟨edge.1, hedge⟩)
          exact
            volume_capInternalWindows_ne_top
              target)
    change
      volume.real
          (SiblingImage leftEdge ∪ rest) +
            volume.real
              (SiblingImage leftEdge ∩ rest) =
        volume.real (SiblingImage leftEdge) +
          volume.real rest at hformula
    rw [hunionAdd] at hformula
    linarith
  apply
    (measureReal_eq_zero_iff
      (measure_ne_top_of_subset
        inter_subset_left
        (isCompact_siblingImage leftEdge).measure_lt_top.ne)).1
  exact hinterReal

/-- Distinct sibling images have planar-null intersection. -/
theorem volume_siblingImage_inter_eq_zero_unconditional
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge) :
    volume
        (SiblingImage leftEdge ∩
          SiblingImage rightEdge) = 0 := by
  apply
    measure_mono_null
      (show
        SiblingImage leftEdge ∩
            SiblingImage rightEdge ⊆
          SiblingImage leftEdge ∩
            ⋃ edge :
                {edge : IncomingEdge target //
                  edge ≠ leftEdge},
              SiblingImage edge.1 by
        intro point hpoint
        exact
          ⟨hpoint.1,
            Set.mem_iUnion.2
              ⟨⟨rightEdge, Ne.symm hne⟩,
                hpoint.2⟩⟩)
  exact
    volume_siblingImage_inter_complement_eq_zero
      leftEdge

/-- Pairwise almost-everywhere disjointness, with no geometric premise. -/
theorem siblingImage_pairwise_aedisjoint_unconditional
    (target : CAPWindowClass) :
    Pairwise (fun
      leftEdge rightEdge : IncomingEdge target =>
        AEDisjoint volume
          (SiblingImage leftEdge)
          (SiblingImage rightEdge)) := by
  intro leftEdge rightEdge hne
  exact
    volume_siblingImage_inter_eq_zero_unconditional
      leftEdge rightEdge hne

/--
The component measure is the exact finite sum of sibling measures, now
directly in `ENNReal`.
-/
theorem volume_capInternalWindows_eq_sum_siblings_unconditional
    (target : CAPWindowClass) :
    volume
        (capInternalWindows target :
          Set CAPProjectionPlane) =
      ∑ edge : IncomingEdge target,
        volume (SiblingImage edge) := by
  rw [capInternalWindows_eq_iUnion_siblingImage]
  rw [measure_iUnion₀
    (siblingImage_pairwise_aedisjoint_unconditional
      target)
    (fun edge =>
      (measurableSet_siblingImage edge).nullMeasurableSet)]
  exact tsum_fintype _

/--
Unconditional graph-directed component equation in planar `ENNReal` volume.
-/
theorem volume_capInternalWindows_equation_unconditional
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
  rw [
    volume_capInternalWindows_eq_sum_siblings_unconditional
      target]
  simp_rw [volume_siblingImage]
  rw [Finset.mul_sum]

/--
The exact CAP graph-directed window system has pairwise-disjoint sibling
interiors, with no boundary classification or dimension premise.
-/
theorem distinctSiblingInteriorDisjointness :
    DistinctSiblingInteriorDisjointness := by
  intro target leftEdge rightEdge hne
  rw [Set.disjoint_left]
  intro point hleft hright
  have hnull :
      volume
          (SiblingImage leftEdge ∩
            SiblingImage rightEdge) = 0 :=
    volume_siblingImage_inter_eq_zero_unconditional
      leftEdge rightEdge hne
  have hinteriorEmpty :
      interior
          (SiblingImage leftEdge ∩
            SiblingImage rightEdge) = ∅ :=
    volume.interior_eq_empty_of_null hnull
  have hpointInterior :
      point ∈
        interior
          (SiblingImage leftEdge ∩
            SiblingImage rightEdge) := by
    rw [interior_inter]
    exact ⟨hleft, hright⟩
  rw [hinteriorEmpty] at hpointInterior
  exact hpointInterior

/-! ## Direct entry into the frontier carrier -/

/--
Once any one component has interior, the unconditional sibling-interior
theorem supplies the exact frontier classification.
-/
theorem distinctSiblingFrontierClassification_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    DistinctSiblingFrontierClassification :=
  distinctSiblingFrontierClassification_of_interiorDisjointness_of_seed
    seed hseed distinctSiblingInteriorDisjointness

/--
With one seed interior and the independent physical-contact classification,
every nonempty distinct sibling contact enters the finite frontier carrier.
No sibling-separation premise remains.
-/
theorem exists_frontierProductiveContactState_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (hgeometric :
      NonemptyDistinctSiblingClassification)
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge)
    (hnonempty :
      (SiblingImage leftEdge ∩
        SiblingImage rightEdge).Nonempty) :
    ∃ state : FrontierProductiveContactState,
      state.1.1 =
        descendContact
          (siblingContactState target)
          leftEdge rightEdge :=
  exists_frontierProductiveContactState_of_distinct_siblings
    hgeometric
    (distinctSiblingFrontierClassification_of_seed
      seed hseed)
    leftEdge rightEdge hne hnonempty

end

end CAPWindowInteriorDisjointness
end HatHull
end EEPRH
