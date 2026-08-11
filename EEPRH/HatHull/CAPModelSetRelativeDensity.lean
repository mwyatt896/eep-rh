import EEPRH.HatHull.CAPMinkowskiCoarseRounding
import EEPRH.HatHull.CAPModelSetInclusion
import EEPRH.HatHull.CAPWindowSeedInteriorCertificate

/-!
# Relative density of the total-window CAP model set

This file completes the standard two-stage cut-and-project covering
argument, conditional only on an exact positive-radius ball in the total
internal window.

First, `CAPMinkowskiCoarseRounding` assigns every physical point a CAP
coefficient whose physical error and internal coordinate have one uniform
bound.  Second, density of the internal projection gives an open family of
coefficient corrections.  Compactness of the bounded residual ball reduces
that infinite family to finitely many corrections.  Their physical norms
therefore have one finite uniform bound.

Adding the selected correction puts the star coordinate in the certified
window while keeping the physical coordinate uniformly close to the
requested point.  Hence the total-window model set is relatively dense.

No numerical sampling, window polygon, density formula, recognizability, or
physical Hat hull is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPModelSetRelativeDensity

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPTotalInternalWindow
open CAPWindowSeedInteriorCertificate
open CAPModelSetInclusion
open CAPMinkowskiCoarseRounding
open CAPMinkowskiTopologicalLattice

noncomputable section

/-! ## Open internal correction regions -/

/--
Internal residuals repaired by adding one fixed CAP coefficient.
-/
def internalCorrectionRegion
    (certificate : CAPTotalWindowBallCertificate)
    (correction : CAPCoeff) :
    Set CAPProjectionPlane :=
  (fun residual =>
      residual + capInternalProjection correction) ⁻¹'
    Metric.ball certificate.center certificate.radius

/-- Every fixed correction region is open. -/
theorem isOpen_internalCorrectionRegion
    (certificate : CAPTotalWindowBallCertificate)
    (correction : CAPCoeff) :
    IsOpen
      (internalCorrectionRegion certificate correction) := by
  apply Metric.isOpen_ball.preimage
  fun_prop

/--
Density of the CAP star projection says that the correction regions cover
the entire internal plane.
-/
theorem iUnion_internalCorrectionRegion_eq_univ
    (certificate : CAPTotalWindowBallCertificate) :
    (⋃ correction : CAPCoeff,
      internalCorrectionRegion certificate correction) =
        (Set.univ : Set CAPProjectionPlane) := by
  apply Set.eq_univ_of_forall
  intro residual
  obtain ⟨correction, hcorrection⟩ :=
    capInternalProjection_denseRange.exists_dist_lt
      (certificate.center - residual)
      certificate.radius_pos
  rw [Set.mem_iUnion]
  refine ⟨correction, ?_⟩
  change
    residual + capInternalProjection correction ∈
      Metric.ball certificate.center certificate.radius
  rw [Metric.mem_ball, dist_eq_norm]
  rw [dist_eq_norm] at hcorrection
  calc
    ‖residual + capInternalProjection correction -
        certificate.center‖ =
        ‖-((certificate.center - residual) -
          capInternalProjection correction)‖ := by
          congr 1
          abel
    _ =
        ‖(certificate.center - residual) -
          capInternalProjection correction‖ :=
      norm_neg _
    _ < certificate.radius := hcorrection

/-! ## Compactness produces finitely many corrections -/

/--
The uniformly bounded internal residual ball is covered by finitely many
CAP coefficient correction regions.
-/
theorem exists_finite_internal_correction_cover
    (certificate : CAPTotalWindowBallCertificate) :
    ∃ corrections : Finset CAPCoeff,
      Metric.closedBall
          (0 : CAPProjectionPlane)
          capMinkowskiFundamentalRadius ⊆
        ⋃ correction ∈ corrections,
          internalCorrectionRegion certificate correction := by
  apply
    (ProperSpace.isCompact_closedBall
      (0 : CAPProjectionPlane)
      capMinkowskiFundamentalRadius).elim_finite_subcover
      (internalCorrectionRegion certificate)
  · exact isOpen_internalCorrectionRegion certificate
  · rw [iUnion_internalCorrectionRegion_eq_univ]
    exact Set.subset_univ _

/--
One explicit uniform physical allowance for a finite correction family.
The sum is used instead of a maximum so no separate nonemptiness proof is
needed.
-/
def finiteCorrectionPhysicalRadius
    (corrections : Finset CAPCoeff) :
    ℝ :=
  ∑ correction ∈ corrections,
    ‖capPhysicalProjection correction‖

/-- Every member's physical norm is bounded by the finite-family radius. -/
theorem norm_capPhysicalProjection_le_finiteCorrectionPhysicalRadius
    {corrections : Finset CAPCoeff}
    {correction : CAPCoeff}
    (membership : correction ∈ corrections) :
    ‖capPhysicalProjection correction‖ ≤
      finiteCorrectionPhysicalRadius corrections := by
  unfold finiteCorrectionPhysicalRadius
  exact
    Finset.single_le_sum
      (fun candidate _membership =>
        norm_nonneg (capPhysicalProjection candidate))
      membership

/--
Finite-correction form of the second-stage theorem.  Every residual in the
coarse bounded ball admits one correction that lands inside the certified
window and has uniformly bounded physical norm.
-/
theorem exists_finite_internal_corrections
    (certificate : CAPTotalWindowBallCertificate) :
    ∃ (corrections : Finset CAPCoeff) (bound : ℝ),
      0 ≤ bound ∧
      ∀ residual : CAPProjectionPlane,
        ‖residual‖ ≤ capMinkowskiFundamentalRadius →
        ∃ correction ∈ corrections,
          residual + capInternalProjection correction ∈
              (capTotalInternalWindow :
                Set CAPProjectionPlane) ∧
            ‖capPhysicalProjection correction‖ ≤ bound := by
  obtain ⟨corrections, hcover⟩ :=
    exists_finite_internal_correction_cover certificate
  refine
    ⟨corrections,
      finiteCorrectionPhysicalRadius corrections,
      Finset.sum_nonneg
        (fun correction _membership =>
          norm_nonneg
            (capPhysicalProjection correction)),
      ?_⟩
  intro residual hresidual
  have hclosedBall :
      residual ∈
        Metric.closedBall
          (0 : CAPProjectionPlane)
          capMinkowskiFundamentalRadius := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hresidual
  have hfiniteCover := hcover hclosedBall
  rw [Set.mem_iUnion] at hfiniteCover
  obtain ⟨correction, hfiniteCover⟩ := hfiniteCover
  rw [Set.mem_iUnion] at hfiniteCover
  obtain ⟨membership, hregion⟩ := hfiniteCover
  refine
    ⟨correction, membership, ?_,
      norm_capPhysicalProjection_le_finiteCorrectionPhysicalRadius
        membership⟩
  exact
    certificate.closedBall_subset_total
      (Metric.ball_subset_closedBall hregion)

/-! ## Relative density -/

/--
Metric relative density: every physical point lies within one fixed radius
of a point of the total-window model set.
-/
def IsRelativelyDense
    (points : Set CAPProjectionPlane) : Prop :=
  ∃ radius : ℝ,
    0 ≤ radius ∧
      ∀ point : CAPProjectionPlane,
        ∃ modelPoint ∈ points,
          dist point modelPoint ≤ radius

/--
Compact-translate formulation of syndeticity in the additive physical
plane.
-/
def IsSyndetic
    (points : Set CAPProjectionPlane) : Prop :=
  ∃ correctionSet : Set CAPProjectionPlane,
    IsCompact correctionSet ∧
      ∀ point : CAPProjectionPlane,
        ∃ correction ∈ correctionSet,
          ∃ modelPoint ∈ points,
            point = correction + modelPoint

/--
An exact internal ball certificate makes the total-window CAP model set
relatively dense in the physical plane.
-/
theorem capTotalWindowModelSet_relativelyDense
    (certificate : CAPTotalWindowBallCertificate) :
    IsRelativelyDense capTotalWindowModelSet := by
  obtain
    ⟨corrections, correctionBound,
      correctionBound_nonneg, hcorrections⟩ :=
    exists_finite_internal_corrections certificate
  refine
    ⟨capMinkowskiFundamentalRadius + correctionBound,
      add_nonneg
        (by
          exact
            Finset.sum_nonneg
              (fun index _membership =>
                norm_nonneg
                  (publishedMinkowskiRealBasis index)))
        correctionBound_nonneg,
      ?_⟩
  intro point
  let coarse : CAPCoeff :=
    coarseRoundedCoefficient point
  obtain
    ⟨correction, correction_mem,
      internal_mem, physical_bound⟩ :=
    hcorrections
      (capInternalProjection coarse)
      (norm_internal_coarseRoundedCoefficient_le point)
  let selected : CAPCoeff := coarse + correction
  refine
    ⟨capPhysicalProjection selected, ?_, ?_⟩
  · rw [mem_capTotalWindowModelSet_iff]
    refine ⟨selected, ?_, rfl⟩
    simpa [selected, coarse, map_add] using internal_mem
  · rw [dist_eq_norm]
    calc
      ‖point - capPhysicalProjection selected‖ =
          ‖(point - capPhysicalProjection coarse) -
            capPhysicalProjection correction‖ := by
            rw [show
              capPhysicalProjection selected =
                capPhysicalProjection coarse +
                  capPhysicalProjection correction by
                    exact map_add capPhysicalProjection coarse correction]
            congr 1
            abel
      _ ≤
          ‖point - capPhysicalProjection coarse‖ +
            ‖capPhysicalProjection correction‖ :=
        norm_sub_le _ _
      _ ≤
          capMinkowskiFundamentalRadius +
            correctionBound :=
        add_le_add
          (norm_physical_coarseRoundedCoefficient_error_le point)
          physical_bound

/--
Expanded pointwise form of relative density, convenient for later physical
hull and Delone-set interfaces.
-/
theorem exists_uniform_modelPoint_of_totalWindowBall
    (certificate : CAPTotalWindowBallCertificate) :
    ∃ radius : ℝ,
      0 ≤ radius ∧
      ∀ point : CAPProjectionPlane,
        ∃ coefficient : CAPCoeff,
          capInternalProjection coefficient ∈
              (capTotalInternalWindow :
                Set CAPProjectionPlane) ∧
            dist point
              (capPhysicalProjection coefficient) ≤ radius := by
  obtain ⟨radius, radius_nonneg, hrelative⟩ :=
    capTotalWindowModelSet_relativelyDense certificate
  refine ⟨radius, radius_nonneg, ?_⟩
  intro point
  obtain ⟨modelPoint, modelMembership, distanceBound⟩ :=
    hrelative point
  rw [mem_capTotalWindowModelSet_iff] at modelMembership
  obtain ⟨coefficient, internalMembership, rfl⟩ :=
    modelMembership
  exact ⟨coefficient, internalMembership, distanceBound⟩

/--
The same covering theorem in compact-translate form: one compact physical
closed ball, added to the total-window model set, covers the whole plane.
-/
theorem capTotalWindowModelSet_syndetic
    (certificate : CAPTotalWindowBallCertificate) :
    IsSyndetic capTotalWindowModelSet := by
  obtain ⟨radius, _radius_nonneg, hrelative⟩ :=
    capTotalWindowModelSet_relativelyDense certificate
  refine
    ⟨Metric.closedBall
        (0 : CAPProjectionPlane) radius,
      ProperSpace.isCompact_closedBall
        (0 : CAPProjectionPlane) radius,
      ?_⟩
  intro point
  obtain
    ⟨modelPoint, modelMembership, distanceBound⟩ :=
    hrelative point
  refine
    ⟨point - modelPoint, ?_,
      modelPoint, modelMembership, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right,
      ← dist_eq_norm]
    exact distanceBound
  · abel

end

end CAPModelSetRelativeDensity
end HatHull
end EEPRH
