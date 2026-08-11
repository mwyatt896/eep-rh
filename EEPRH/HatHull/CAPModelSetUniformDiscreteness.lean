import EEPRH.HatHull.CAPModelSetRelativeDensity
import EEPRH.HatHull.CAPModelSetLocalFiniteness

/-!
# Uniform discreteness of the total-window CAP model set

Compactness of the internal window gives more than local finiteness.  The
difference of two selected coefficients has uniformly bounded internal
coordinate.  Among those differences whose physical coordinate has norm at
most one, joint Minkowski discreteness leaves only finitely many
coefficients.  The nonzero physical norms in that finite set therefore have
a positive minimum.

This proves uniform discreteness of the total-window model set
unconditionally.  Combined with the relative-density theorem from an exact
window-ball certificate, it gives the precise Delone implication needed by
the physical-hull program.
-/

namespace EEPRH
namespace HatHull
namespace CAPModelSetUniformDiscreteness

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowCoding
open CAPTotalInternalWindow
open CAPWindowContactScaffold
open CAPModelSetInclusion
open CAPWindowSeedInteriorCertificate
open CAPModelSetRelativeDensity

noncomputable section

/-- Metric uniform discreteness with an explicit positive separation. -/
def IsUniformlyDiscrete
    (points : Set CAPProjectionPlane) : Prop :=
  ∃ separation : ℝ,
    0 < separation ∧
      ∀ left ∈ points,
        ∀ right ∈ points,
          left ≠ right →
            separation ≤ dist left right

/--
A finite family of vectors has a positive lower norm bound away from zero.
The bound is normalized to be at most one for later case splitting.
-/
theorem finite_positive_norm_lower_bound
    {α V : Type*}
    [NormedAddCommGroup V]
    (points : Set α)
    (finitePoints : points.Finite)
    (value : α → V) :
    ∃ separation : ℝ,
      0 < separation ∧
        separation ≤ 1 ∧
          ∀ point ∈ points,
            value point ≠ 0 →
              separation ≤ ‖value point‖ := by
  classical
  let finiteSet : Finset α := finitePoints.toFinset
  have hfinite :
      ∃ separation : ℝ,
        0 < separation ∧
          separation ≤ 1 ∧
            ∀ point ∈ finiteSet,
              value point ≠ 0 →
                separation ≤ ‖value point‖ := by
    induction finiteSet using Finset.induction_on with
    | empty =>
        refine ⟨1, zero_lt_one, le_rfl, ?_⟩
        simp
    | @insert point finiteSet point_not_mem inductionHypothesis =>
        obtain
          ⟨separation, separation_pos,
            separation_le_one, lowerBound⟩ :=
          inductionHypothesis
        by_cases hzero : value point = 0
        · refine
            ⟨separation, separation_pos,
              separation_le_one, ?_⟩
          intro candidate membership nonzero
          rw [Finset.mem_insert] at membership
          rcases membership with rfl | membership
          · exact (nonzero hzero).elim
          · exact lowerBound candidate membership nonzero
        · let nextSeparation : ℝ :=
            min separation (min 1 ‖value point‖)
          have valueNorm_pos :
              0 < ‖value point‖ :=
            norm_pos_iff.mpr hzero
          have nextSeparation_pos :
              0 < nextSeparation := by
            exact
              lt_min separation_pos
                (lt_min zero_lt_one valueNorm_pos)
          refine
            ⟨nextSeparation, nextSeparation_pos,
              ?_, ?_⟩
          · exact
              (min_le_right separation
                (min 1 ‖value point‖)).trans
                (min_le_left 1 ‖value point‖)
          · intro candidate membership nonzero
            rw [Finset.mem_insert] at membership
            rcases membership with rfl | membership
            · exact
                (min_le_right separation
                  (min 1 ‖value candidate‖)).trans
                  (min_le_right 1 ‖value candidate‖)
            · exact
                (min_le_left separation
                  (min 1 ‖value point‖)).trans
                  (lowerBound candidate membership nonzero)
  obtain
    ⟨separation, separation_pos,
      separation_le_one, lowerBound⟩ :=
    hfinite
  refine
    ⟨separation, separation_pos,
      separation_le_one, ?_⟩
  intro point membership nonzero
  apply lowerBound point
  · simpa [finiteSet] using membership
  · exact nonzero

/--
The compact-window model set has one positive separation valid between
every pair of distinct physical points.
-/
theorem capTotalWindowModelSet_uniformlyDiscrete :
    IsUniformlyDiscrete capTotalWindowModelSet := by
  obtain
      ⟨internalBound, internalBound_pos,
        internalBoundProperty⟩ :=
    exists_uniform_capInternalWindows_norm_bound
  let differenceCandidates : Set CAPCoeff :=
    JointlyBoundedCAPCoefficients
      1 (2 * internalBound)
  have finiteCandidates :
      differenceCandidates.Finite :=
    finite_jointlyBoundedCAPCoefficients
      1 (2 * internalBound)
  obtain
    ⟨separation, separation_pos,
      separation_le_one, separationProperty⟩ :=
    finite_positive_norm_lower_bound
      differenceCandidates finiteCandidates
      capPhysicalProjection
  refine
    ⟨separation, separation_pos, ?_⟩
  intro left leftMembership right rightMembership
      distinct
  rw [mem_capTotalWindowModelSet_iff] at leftMembership
  rw [mem_capTotalWindowModelSet_iff] at rightMembership
  obtain
    ⟨leftCoefficient, leftInternal, rfl⟩ :=
    leftMembership
  obtain
    ⟨rightCoefficient, rightInternal, rfl⟩ :=
    rightMembership
  let difference : CAPCoeff :=
    leftCoefficient - rightCoefficient
  have physicalNorm :
      ‖capPhysicalProjection difference‖ =
        dist
          (capPhysicalProjection leftCoefficient)
          (capPhysicalProjection rightCoefficient) := by
    rw [dist_eq_norm, map_sub]
  have physicalNonzero :
      capPhysicalProjection difference ≠ 0 := by
    intro hzero
    apply distinct
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  by_cases hunit :
      dist
          (capPhysicalProjection leftCoefficient)
          (capPhysicalProjection rightCoefficient) ≤ 1
  · have differenceMembership :
        difference ∈ differenceCandidates := by
      constructor
      · rw [physicalNorm]
        exact hunit
      · rw [map_sub]
        change
          capInternalProjection leftCoefficient ∈
            (capTotalInternalWindow :
              Set CAPProjectionPlane)
          at leftInternal
        change
          capInternalProjection rightCoefficient ∈
            (capTotalInternalWindow :
              Set CAPProjectionPlane)
          at rightInternal
        rw [mem_capTotalInternalWindow_iff] at leftInternal
        rw [mem_capTotalInternalWindow_iff] at rightInternal
        obtain
          ⟨leftComponent, leftComponentMembership⟩ :=
          leftInternal
        obtain
          ⟨rightComponent, rightComponentMembership⟩ :=
          rightInternal
        calc
          ‖capInternalProjection leftCoefficient -
              capInternalProjection rightCoefficient‖ ≤
              ‖capInternalProjection leftCoefficient‖ +
                ‖capInternalProjection rightCoefficient‖ :=
            norm_sub_le _ _
          _ ≤ internalBound + internalBound :=
            add_le_add
              (internalBoundProperty leftComponent
                (capInternalProjection leftCoefficient)
                leftComponentMembership)
              (internalBoundProperty rightComponent
                (capInternalProjection rightCoefficient)
                rightComponentMembership)
          _ = 2 * internalBound := by ring
    have lower :=
      separationProperty difference
        differenceMembership physicalNonzero
    rwa [physicalNorm] at lower
  · exact
      separation_le_one.trans
        (le_of_lt (lt_of_not_ge hunit))

/-- A metric Delone set is uniformly discrete and relatively dense. -/
def IsDelone
    (points : Set CAPProjectionPlane) : Prop :=
  IsUniformlyDiscrete points ∧
    IsRelativelyDense points

/--
An exact positive-radius total-window certificate upgrades the unconditional
uniform-discreteness theorem to the full Delone property.
-/
theorem capTotalWindowModelSet_delone
    (certificate : CAPTotalWindowBallCertificate) :
    IsDelone capTotalWindowModelSet :=
  ⟨capTotalWindowModelSet_uniformlyDiscrete,
    capTotalWindowModelSet_relativelyDense certificate⟩

end

end CAPModelSetUniformDiscreteness
end HatHull
end EEPRH
