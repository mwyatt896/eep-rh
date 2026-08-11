import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCanonicalSourceCutoff
import EEPRH.AnalyticEEP.NativeEulerMellinCrossCarrierFactorization

/-!
# Audit of the canonical Euler--theta occurrence intertwiner

The profile-faithful Hat carrier, its parameter-independent refinement and
adjoint coarsening, and the genuine finite theta source have already been
constructed.  This file performs the decisive local test proposed for the
canonical Euler--theta intertwiner.

The result is exact.  The authenticated source-aware node sends the theta
source into orthogonal Hat detail, while coarsening returns the parent profile
unchanged.  Consequently, on a nonzero parent, asking the coarsened output to
equal the Mellin-weighted parent is equivalent to asking that the hierarchy
multiplier be one, hence to the centered equation `sigma = 1/2`.

Thus the profile-valued occurrence carrier and its source routing are genuine,
but this primitive node does not independently generate the Mellin multiplier.
The finite gate fails before any telescoping or analytic completion is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPCanonicalEulerThetaOccurrenceIntertwinerAudit

open NativeCriticalStripDependency
open NativeEulerMellinCrossCarrierFactorization
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff

noncomputable section

/-- The real hierarchy multiplier regarded as the scalar acting on the
complex profile Hilbert space. -/
def complexHierarchyMultiplier (point : SpectralPoint) : ℂ :=
  (hierarchyMultiplier point : ℂ)

/-- The exact local identity proposed for the finite Euler--theta
intertwiner: route the canonical theta source through the authenticated Hat
node, coarsen, and compare with the Mellin-weighted parent. -/
def CanonicalThetaCoarsenedMellinIntertwining
    (radius : ℝ) (point : SpectralPoint)
    (parent : ThetaProfileParentHilbert 0) : Prop :=
  thetaProfileOccurrenceP 0
      (canonicalThetaSourceSystemNodeOutput radius parent).visible =
    complexHierarchyMultiplier point • parent

/-- The canonical theta source occupies only authenticated child detail, so
the parent readout of the source-aware node is exactly unchanged. -/
theorem canonicalThetaSourceNode_coarsening
    (radius : ℝ) (parent : ThetaProfileParentHilbert 0) :
    thetaProfileOccurrenceP 0
        (canonicalThetaSourceSystemNodeOutput radius parent).visible =
      parent := by
  exact thetaSourceSystemNodeOutput_coarsening parent
    (thetaKernelSourceCutoffProfile radius)

/-- Off the center line the complex hierarchy multiplier is not one. -/
theorem complexHierarchyMultiplier_ne_one_of_offCenter
    (point : SpectralPoint)
    (hoffCenter : point.1 ≠ (1 / 2 : ℝ)) :
    complexHierarchyMultiplier point ≠ 1 := by
  have hreal : hierarchyMultiplier point ≠ 1 := by
    intro hmultiplier
    exact hoffCenter
      ((hierarchyMultiplier_eq_one_iff_centered point).mp hmultiplier)
  change (hierarchyMultiplier point : ℂ) ≠ 1
  exact_mod_cast hreal

/-- The decisive finite-gate theorem.  For a nonzero parent, the proposed
coarsened Euler--theta/Mellin identity holds exactly on the center line. -/
theorem canonicalThetaCoarsenedMellinIntertwining_iff_centered
    (radius : ℝ) (point : SpectralPoint)
    {parent : ThetaProfileParentHilbert 0}
    (hparent : parent ≠ 0) :
    CanonicalThetaCoarsenedMellinIntertwining radius point parent ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [CanonicalThetaCoarsenedMellinIntertwining,
    canonicalThetaSourceNode_coarsening]
  constructor
  · intro hintertwining
    have hzero :
        (1 - complexHierarchyMultiplier point) • parent = 0 := by
      rw [sub_smul, one_smul, ← hintertwining]
      exact sub_self parent
    rcases smul_eq_zero.mp hzero with hcoefficient | hparentZero
    · have hcomplex : complexHierarchyMultiplier point = 1 := by
        exact (sub_eq_zero.mp hcoefficient).symm
      have hreal : hierarchyMultiplier point = 1 := by
        change (hierarchyMultiplier point : ℂ) = 1 at hcomplex
        exact_mod_cast hcomplex
      exact (hierarchyMultiplier_eq_one_iff_centered point).mp hreal
    · exact (hparent hparentZero).elim
  · intro hcenter
    have hreal : hierarchyMultiplier point = 1 :=
      (hierarchyMultiplier_eq_one_iff_centered point).mpr hcenter
    have hcomplex : complexHierarchyMultiplier point = 1 := by
      change (hierarchyMultiplier point : ℂ) = 1
      exact_mod_cast hreal
    rw [hcomplex, one_smul]

/-- In particular, the intended local identity is impossible for every
nonzero parent off the center line. -/
theorem no_canonicalThetaCoarsenedMellinIntertwining_offCenter
    (radius : ℝ) (point : SpectralPoint)
    {parent : ThetaProfileParentHilbert 0}
    (hparent : parent ≠ 0)
    (hoffCenter : point.1 ≠ (1 / 2 : ℝ)) :
    ¬ CanonicalThetaCoarsenedMellinIntertwining radius point parent := by
  intro hintertwining
  exact hoffCenter
    ((canonicalThetaCoarsenedMellinIntertwining_iff_centered
      radius point hparent).mp hintertwining)

/-- The stronger visible-output equation also cannot hold off center.  This
uses the full occurrence state rather than only its coarsened parent readout. -/
theorem canonicalThetaSource_visible_ne_mellinScaledRefinement_offCenter
    (radius : ℝ) (point : SpectralPoint)
    {parent : ThetaProfileParentHilbert 0}
    (hparent : parent ≠ 0)
    (hoffCenter : point.1 ≠ (1 / 2 : ℝ)) :
    (canonicalThetaSourceSystemNodeOutput radius parent).visible ≠
      complexHierarchyMultiplier point •
        thetaProfileOccurrenceW 0 parent := by
  exact thetaSourceSystemNodeOutput_visible_ne_scaled_refinement
    hparent (thetaKernelSourceCutoffProfile radius)
      (complexHierarchyMultiplier_ne_one_of_offCenter point hoffCenter)

end

end NativeEEPCanonicalEulerThetaOccurrenceIntertwinerAudit
end AnalyticEEP
end HatHull
end EEPRH
