import EEPRH.HatHull.CAPFWindowFirstReturnCounting
import EEPRH.HatHull.CAPFWindowRenewalTailDecay
import EEPRH.HatHull.CAPWindowFiniteWordVolume
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Exact first-return cover criterion for the CAP F0 source triangle

The coarse one-step upper regions are not the correct carrier for proving
that the F0 internal window fills its sharp source triangle.  The correct
carrier is the countable family of genuine first-return triangles.

This file proves two exact bridges.

* If the first-return triangles are dense in the source triangle, contraction
  and invariance force the entire source triangle into the F0 window.
* Pairwise almost-everywhere disjoint first-return triangles whose exact area
  series equals the source-triangle area have dense union.

Thus the remaining renewal obligation is isolated as a countable,
measure-theoretic certificate.  No finite sibling-region assumption is used.
-/

namespace EEPRH.HatHull.CAPFWindowTriangleReturnCover

open Set MeasureTheory
open CAPCutAndProjectDensity CAPInternalWindowIFS CAPWindowFiniteCoding
open CAPFWindowTriangleVertices CAPFWindowTriangleUpperBound CAPFWindowFirstReturn
open CAPFWindowFirstReturnCounting CAPFWindowRenewalCounts
open CAPFWindowRenewalPolynomial CAPFWindowRenewalTailDecay
open CAPWindowFiniteWordVolume CAPWindowVolumeEquations
open AnalyticEEP.NativeHatFrequencyModule
open CAPInternalHierarchyPhase Metric

noncomputable section

/-- The sharp closed source triangle. -/
abbrev sourceT : Set CAPProjectionPlane :=
  convexHull ℝ f0SourceTriangle

/-- The actual compact F0 internal window. -/
abbrev f0K : Set CAPProjectionPlane :=
  capInternalWindows f0WindowClass

/-- The countable union of all genuine F0 first-return triangle cylinders. -/
def firstReturnTriangleUnion : Set CAPProjectionPlane :=
  ⋃ word : CAPF0FirstReturnWord, firstReturnTriangle word

/-- The exact topological cover condition needed by the contraction proof. -/
def DenseFirstReturnTriangleCover : Prop :=
  closure firstReturnTriangleUnion = sourceT

lemma firstReturn_depth_pos (word : CAPF0FirstReturnWord) :
    0 < word.1 := by
  rcases word with ⟨depth, word⟩
  cases word
  · exact Nat.succ_pos 0
  · exact Nat.succ_pos _

lemma firstReturn_pow_le_eta (word : CAPF0FirstReturnWord) :
    etaConjReal ^ word.1 ≤ etaConjReal := by
  obtain ⟨n, hn⟩ :=
    Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (firstReturn_depth_pos word))
  rw [hn, pow_succ]
  exact
    mul_le_of_le_one_left etaConjReal_pos.le
      (pow_le_one₀ etaConjReal_pos.le etaConjReal_lt_one.le)

lemma firstReturnAffine_lipschitz_eta
    (word : CAPF0FirstReturnWord) :
    LipschitzWith ⟨etaConjReal, etaConjReal_pos.le⟩
      (firstReturnAffine word) := by
  apply
    (lipschitzWith_windowWordAffine
      (firstReturnFiniteWord word)).weaken
  apply NNReal.coe_le_coe.mp
  change etaConjReal ^ word.1 ≤ etaConjReal
  exact firstReturn_pow_le_eta word

lemma firstReturnAffine_mem_f0
    (word : CAPF0FirstReturnWord)
    {point : CAPProjectionPlane}
    (hpoint : point ∈ f0K) :
    firstReturnAffine word point ∈ f0K := by
  exact
    windowWordAffine_mem
      (firstReturnFiniteWord word) hpoint

lemma sourceT_compact : IsCompact sourceT := by
  have hfinite : f0SourceTriangle.Finite := by
    simp [f0SourceTriangle]
  exact hfinite.isCompact_convexHull ℝ

lemma sourceT_nonempty : sourceT.Nonempty :=
  f0SourceTriangle_convexHull_interior_nonempty.mono
    interior_subset

lemma f0K_compact : IsCompact f0K :=
  (capInternalWindows f0WindowClass).isCompact

lemma f0K_nonempty : f0K.Nonempty :=
  (capInternalWindows f0WindowClass).nonempty

lemma f0K_closed : IsClosed f0K :=
  f0K_compact.isClosed

lemma f0K_subset_sourceT : f0K ⊆ sourceT :=
  capInternalWindows_F0_subset_sourceTriangleConvexHull

set_option maxHeartbeats 800000 in
/--
Dense genuine return cylinders force the actual compact F0 window to fill its
sharp source triangle.

The proof maximizes distance from the invariant F0 window on the compact
source triangle.  Every first-return map contracts that distance by at most
`etaConjReal`.  Density propagates this inequality to the maximizing point,
forcing the maximum distance to be zero.
-/
theorem fill_of_dense_firstReturnTriangleCover
    (hcover : DenseFirstReturnTriangleCover) :
    CAPF0SourceTriangleFillCertificate := by
  refine ⟨?_⟩
  intro point hpoint
  obtain ⟨maxPoint, hmaxPoint, hmax⟩ :=
    sourceT_compact.exists_isMaxOn sourceT_nonempty
      ((continuous_infDist_pt f0K).continuousOn)
  let D : ℝ := infDist maxPoint f0K
  have hD_nonneg : 0 ≤ D := infDist_nonneg
  have hboundUnion :
      firstReturnTriangleUnion ⊆
        {candidate |
          infDist candidate f0K ≤ etaConjReal * D} := by
    intro candidate hcandidate
    rw [firstReturnTriangleUnion] at hcandidate
    rcases Set.mem_iUnion.mp hcandidate with
      ⟨word, hword⟩
    rcases hword with
      ⟨sourcePoint, hsourcePoint, rfl⟩
    obtain ⟨nearPoint, hnearPoint, hnearEq⟩ :=
      f0K_compact.exists_infDist_eq_dist
        f0K_nonempty sourcePoint
    have hsourceBound :
        infDist sourcePoint f0K ≤ D :=
      hmax hsourcePoint
    have himageMem :
        firstReturnAffine word nearPoint ∈ f0K :=
      firstReturnAffine_mem_f0 word hnearPoint
    calc
      infDist (firstReturnAffine word sourcePoint) f0K ≤
          dist (firstReturnAffine word sourcePoint)
            (firstReturnAffine word nearPoint) :=
        infDist_le_dist_of_mem himageMem
      _ ≤ etaConjReal * dist sourcePoint nearPoint :=
        (firstReturnAffine_lipschitz_eta word).dist_le_mul
          sourcePoint nearPoint
      _ = etaConjReal * infDist sourcePoint f0K := by
        rw [hnearEq]
      _ ≤ etaConjReal * D :=
        mul_le_mul_of_nonneg_left
          hsourceBound etaConjReal_pos.le
  have hclosedBound :
      IsClosed
        {candidate : CAPProjectionPlane |
          infDist candidate f0K ≤ etaConjReal * D} :=
    isClosed_le
      (continuous_infDist_pt f0K) continuous_const
  have hclosureBound :
      closure firstReturnTriangleUnion ⊆
        {candidate : CAPProjectionPlane |
          infDist candidate f0K ≤ etaConjReal * D} :=
    closure_minimal hboundUnion hclosedBound
  have hmaxBound : D ≤ etaConjReal * D := by
    apply hclosureBound
    rw [hcover]
    exact hmaxPoint
  have hD_zero : D = 0 := by
    nlinarith [etaConjReal_lt_one]
  have hpointBound : infDist point f0K ≤ D :=
    hmax hpoint
  have hpointZero : infDist point f0K = 0 := by
    linarith [infDist_nonneg (x := point) (s := f0K)]
  exact
    (f0K_closed.mem_iff_infDist_zero f0K_nonempty).2
      hpointZero

noncomputable instance firstReturnCountable :
    Countable CAPF0FirstReturnWord :=
  inferInstance

lemma isCompact_firstReturnTriangle
    (word : CAPF0FirstReturnWord) :
    IsCompact (firstReturnTriangle word) := by
  exact
    sourceT_compact.image
      (continuous_windowWordAffine
        (firstReturnFiniteWord word))

/-- Every typed finite-word affine image has the exact expected area scale. -/
theorem volume_windowWordAffine_image
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (set : Set CAPProjectionPlane) :
    volume (windowWordAffine word '' set) =
      (‖etaConjReal‖₊ ^ (2 : ℕ)) ^ depth *
        volume set := by
  induction word with
  | nil component =>
      simp [windowWordAffine]
  | @cons depth initial next terminal edge
      target_eq source_eq tail inductionHypothesis =>
      rw [show
        windowWordAffine
              (.cons edge target_eq source_eq tail) '' set =
            edgeAffine edge ''
              (windowWordAffine tail '' set) by
          simp only [windowWordAffine, image_image]]
      rw [volume_edgeAffine_image,
        inductionHypothesis, pow_succ']
      ring

/-- Exact area of one genuine first-return source-triangle cylinder. -/
theorem volume_firstReturnTriangle
    (word : CAPF0FirstReturnWord) :
    volume (firstReturnTriangle word) =
      (‖etaConjReal‖₊ ^ (2 : ℕ)) ^ word.1 *
        volume sourceT := by
  exact
    volume_windowWordAffine_image
      (firstReturnFiniteWord word) sourceT

lemma convex_firstReturnTriangle
    (word : CAPF0FirstReturnWord) :
    Convex ℝ (firstReturnTriangle word) := by
  have himage :
      firstReturnTriangle word =
        (fun point =>
          windowWordCode (firstReturnFiniteWord word) +
            (etaConjReal : ℝ) ^ word.1 • point) ''
          sourceT := by
    ext point
    constructor
    · rintro ⟨sourcePoint, hsourcePoint, rfl⟩
      exact
        ⟨sourcePoint, hsourcePoint,
          (firstReturnAffine_eq_code word sourcePoint).symm⟩
    · rintro ⟨sourcePoint, hsourcePoint, rfl⟩
      exact
        ⟨sourcePoint, hsourcePoint,
          firstReturnAffine_eq_code word sourcePoint⟩
  rw [himage]
  exact
    (convex_convexHull ℝ f0SourceTriangle).affinity
      (windowWordCode (firstReturnFiniteWord word))
      ((etaConjReal : ℝ) ^ word.1)

/--
Interior separation of convex first-return triangles implies the exact
almost-everywhere separation needed for the renewal area sum.
-/
theorem firstReturn_aedisjoint_of_interiorSeparation
    (hseparation : FirstReturnInteriorSeparation) :
    Pairwise
      (fun left right : CAPF0FirstReturnWord =>
        AEDisjoint volume
          (firstReturnTriangle left)
          (firstReturnTriangle right)) := by
  intro left right hne
  rw [AEDisjoint]
  apply measure_mono_null
    (t := frontier (firstReturnTriangle left) ∪
      frontier (firstReturnTriangle right))
  · intro point hpoint
    by_cases hleft :
        point ∈ frontier (firstReturnTriangle left)
    · exact Or.inl hleft
    · by_cases hright :
          point ∈ frontier (firstReturnTriangle right)
      · exact Or.inr hright
      · have hleftInterior :
            point ∈ interior (firstReturnTriangle left) :=
          (mem_interior_iff_notMem_frontier hpoint.1).2
            hleft
        have hrightInterior :
            point ∈ interior (firstReturnTriangle right) :=
          (mem_interior_iff_notMem_frontier hpoint.2).2
            hright
        exact
          False.elim
            (Set.disjoint_left.1
              (hseparation left right hne)
              hleftInterior hrightInterior)
  · exact
      measure_union_null
        (Convex.addHaar_frontier volume
          (convex_firstReturnTriangle left))
        (Convex.addHaar_frontier volume
          (convex_firstReturnTriangle right))

lemma card_firstPassage_eq_count (depth : ℕ) :
    (Fintype.card
      (CAPF0FirstPassageWord depth f0WindowClass) : ℤ) =
        firstReturnCountAtDepth depth := by
  exact
    passageCardInt_f0_eq_firstReturnCountAtDepth depth

lemma volumeSum_fixedDepth (depth : ℕ) :
    (∑' word :
        CAPF0FirstPassageWord depth f0WindowClass,
      volume
        (firstReturnTriangle ⟨depth, word⟩)) =
      (Fintype.card
          (CAPF0FirstPassageWord depth f0WindowClass) :
          ENNReal) *
        ((‖etaConjReal‖₊ ^ (2 : ℕ) : ENNReal) ^
          depth) *
        volume sourceT := by
  rw [tsum_fintype]
  simp_rw [volume_firstReturnTriangle]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.card_univ]
  ring

lemma firstReturnAreaReal_nonneg (depth : ℕ) :
    0 ≤
      (firstReturnCountAtDepth depth : ℝ) *
        renewalAreaContraction ^ depth := by
  exact
    mul_nonneg
      (by
        exact_mod_cast
          firstReturnCountAtDepth_nonneg depth)
      (pow_nonneg (sq_nonneg _) _)

set_option maxHeartbeats 1000000 in
/--
The published renewal identity, shifted to include the empty depth-zero
fiber.  That fiber has cardinality zero.
-/
lemma hasSum_firstReturn_area_allDepth :
    HasSum
      (fun depth : ℕ =>
        (firstReturnCountAtDepth depth : ℝ) *
          renewalAreaContraction ^ depth)
      1 := by
  let term : ℕ → ℝ :=
    fun depth =>
      (firstReturnCountAtDepth depth : ℝ) *
        renewalAreaContraction ^ depth
  have hshift :
      HasSum (fun index => term (index + 1)) 1 := by
    simpa [term] using
      hasSum_firstReturn_area_eq_one
  have hall :
      HasSum term
        (1 + ∑ index ∈ Finset.range 1, term index) :=
    (hasSum_nat_add_iff 1).1 hshift
  simpa [term, firstReturnCountAtDepth] using hall

lemma tsum_ennreal_firstReturn_area_allDepth :
    (∑' depth : ℕ,
      ENNReal.ofReal
        ((firstReturnCountAtDepth depth : ℝ) *
          renewalAreaContraction ^ depth)) = 1 := by
  rw
    [← ENNReal.ofReal_tsum_of_nonneg
      firstReturnAreaReal_nonneg
      hasSum_firstReturn_area_allDepth.summable]
  rw
    [hasSum_firstReturn_area_allDepth.tsum_eq,
      ENNReal.ofReal_one]

lemma ennreal_count_area_eq (depth : ℕ) :
    (Fintype.card
        (CAPF0FirstPassageWord depth f0WindowClass) :
        ENNReal) *
        ((‖etaConjReal‖₊ ^ (2 : ℕ) : ENNReal) ^
          depth) =
      ENNReal.ofReal
        ((firstReturnCountAtDepth depth : ℝ) *
          renewalAreaContraction ^ depth) := by
  unfold renewalAreaContraction
  rw
    [ENNReal.ofReal_mul
      (by
        exact_mod_cast
          firstReturnCountAtDepth_nonneg depth)]
  rw
    [ENNReal.ofReal_pow
      (sq_nonneg etaConjReal) depth]
  congr 1
  · have hcardReal :
        (Fintype.card
            (CAPF0FirstPassageWord depth f0WindowClass) :
            ℝ) =
          (firstReturnCountAtDepth depth : ℝ) := by
      exact_mod_cast card_firstPassage_eq_count depth
    rw [← hcardReal, ENNReal.ofReal_natCast]
  · congr 1
    rw [ENNReal.coe_nnreal_eq]
    rw [show
      (‖etaConjReal‖₊ : ℝ) = etaConjReal by
        simp [Real.norm_eq_abs,
          abs_of_pos etaConjReal_pos]]
    exact
      (ENNReal.ofReal_pow etaConjReal_pos.le 2).symm

/--
The exact word count and renewal identity discharge the complete
first-return triangle area series unconditionally.
-/
theorem volumeSum_firstReturnTriangle :
    HasSum
      (fun word : CAPF0FirstReturnWord =>
        volume (firstReturnTriangle word))
      (volume sourceT) := by
  apply ENNReal.summable.hasSum_iff.2
  rw [ENNReal.tsum_sigma']
  simp_rw [volumeSum_fixedDepth]
  simp_rw [ennreal_count_area_eq]
  rw [ENNReal.tsum_mul_right]
  rw
    [tsum_ennreal_firstReturn_area_allDepth,
      one_mul]

lemma firstReturnTriangleUnion_subset_sourceT :
    firstReturnTriangleUnion ⊆ sourceT := by
  intro point membership
  rw [firstReturnTriangleUnion] at membership
  rcases Set.mem_iUnion.mp membership with
    ⟨word, hword⟩
  exact
    firstReturnTriangle_subset_sourceTriangle word hword

lemma closure_firstReturnTriangleUnion_subset_sourceT :
    closure firstReturnTriangleUnion ⊆ sourceT := by
  apply
    closure_minimal
      firstReturnTriangleUnion_subset_sourceT
  exact sourceT_compact.isClosed

lemma closure_interior_sourceT :
    closure (interior sourceT) = sourceT := by
  calc
    closure (interior sourceT) = closure sourceT :=
      (convex_convexHull ℝ f0SourceTriangle).closure_interior_eq_closure_of_nonempty_interior
        f0SourceTriangle_convexHull_interior_nonempty
    _ = sourceT := sourceT_compact.isClosed.closure_eq

lemma closed_subset_sourceT_eq_of_volume_eq
    (set : Set CAPProjectionPlane)
    (hclosed : IsClosed set)
    (hsubset : set ⊆ sourceT)
    (hvolume : volume set = volume sourceT) :
    set = sourceT := by
  apply Set.Subset.antisymm hsubset
  intro point hpoint
  by_contra hnotMem
  have hcompactSet : IsCompact set :=
    sourceT_compact.of_isClosed_subset hclosed hsubset
  have hnullDifference :
      volume (sourceT \ set) = 0 := by
    rw
      [measure_sdiff hsubset
        hclosed.nullMeasurableSet
        hcompactSet.measure_ne_top]
    rw [hvolume, tsub_self]
  have hpointClosure :
      point ∈ closure (interior sourceT) := by
    rw [closure_interior_sourceT]
    exact hpoint
  have hopen :
      IsOpen (setᶜ ∩ interior sourceT) :=
    hclosed.isOpen_compl.inter isOpen_interior
  have hpointComplement : point ∈ setᶜ := by
    simpa using hnotMem
  have hnonempty :
      (setᶜ ∩ interior sourceT).Nonempty := by
    simpa [inter_comm] using
      (_root_.mem_closure_iff.1
        hpointClosure setᶜ hclosed.isOpen_compl
        hpointComplement)
  have hpositive :
      0 < volume (setᶜ ∩ interior sourceT) :=
    hopen.measure_pos volume hnonempty
  have hsub :
      setᶜ ∩ interior sourceT ⊆ sourceT \ set := by
    intro candidate hcandidate
    exact
      ⟨interior_subset hcandidate.2, hcandidate.1⟩
  have hzero :
      volume (setᶜ ∩ interior sourceT) = 0 :=
    measure_mono_null hsub hnullDifference
  exact (ne_of_gt hpositive) hzero

/--
Pairwise-null renewal cylinders whose exact area series is the source
triangle area have dense union in the source triangle.
-/
theorem denseFirstReturnTriangleCover_of_measure
    (hseparation : FirstReturnInteriorSeparation) :
    DenseFirstReturnTriangleCover := by
  have hunionVolume :
      volume firstReturnTriangleUnion =
        volume sourceT := by
    rw
      [firstReturnTriangleUnion,
        measure_iUnion₀
          (firstReturn_aedisjoint_of_interiorSeparation
            hseparation)
          (fun word =>
            (isCompact_firstReturnTriangle word).measurableSet.nullMeasurableSet)]
    exact volumeSum_firstReturnTriangle.tsum_eq
  apply
    closed_subset_sourceT_eq_of_volume_eq
      (closure firstReturnTriangleUnion)
      isClosed_closure
      closure_firstReturnTriangleUnion_subset_sourceT
  apply le_antisymm
  · exact
      measure_mono
        closure_firstReturnTriangleUnion_subset_sourceT
  · calc
      volume sourceT =
          volume firstReturnTriangleUnion :=
        hunionVolume.symm
      _ ≤ volume (closure firstReturnTriangleUnion) :=
        measure_mono subset_closure

/--
The corrected countably infinite renewal carrier yields the desired filled
source-triangle certificate.
-/
theorem fill_of_firstReturnInteriorSeparation
    (hseparation : FirstReturnInteriorSeparation) :
    CAPF0SourceTriangleFillCertificate :=
  fill_of_dense_firstReturnTriangleCover
    (denseFirstReturnTriangleCover_of_measure
      hseparation)

end

end EEPRH.HatHull.CAPFWindowTriangleReturnCover
