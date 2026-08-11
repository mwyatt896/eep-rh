import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroCoefficientSpaceConvergence
import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelOrbitK62

/-!
# Xi-zero coefficient-gap multiplicity feasibility

The coefficient-space stop condition asks whether the affine-source minus
Duhamel coefficient profile tends strongly to zero.  A proposed repair was
to use `collaredOrbitMultiplicity` as an inverse-density filter.  The
compiled K6.2 orbit interface has the opposite exact behavior:

* orbit synthesis copies one complete coefficient profile to every face and
  multiplies each copy by a natural-number path multiplicity;
* orbit analysis reads an authenticated nonzero descendant coordinate and
  divides by precisely the same multiplicity;
* consequently analysis after synthesis is the identity at every depth.

This file specializes that existing left-inverse theorem to the K6.17
source--Duhamel gap.  It also checks the diagonal choice `depth = radius`, so
allowing the collared depth to grow with the analytic cutoff does not change
the coefficient sequence after authenticated recovery.  Thus the orbit
multiplicities transport the missing convergence statement faithfully; they
do not prove it or damp it.

No coordinate expansion, path-count asymptotic, Xi-zero consequence,
admission, or source-matching premise is introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroCoefficientGapSqueeze

open Filter Topology
open NativeCanonicalEulerCollaredAPDuhamelOrbitK62
open NativeCanonicalEulerXiZeroCoefficientSpaceConvergence
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier

noncomputable section

/-! ## Exact orbit encoding of the coefficient gap -/

/-- The K6.17 coefficient gap encoded in the exact-depth collared orbit
space.  The underlying coefficient profile is not altered before orbit
synthesis. -/
def coefficientGapOrbitState
    {sigma tau : ℝ} (depth radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    CollaredOrbitSpace depth :=
  ⟨collaredOrbitSynthesis depth
      (canonicalSourceDuhamelCoefficientGap radius hzero),
    ⟨canonicalSourceDuhamelCoefficientGap radius hzero, rfl⟩⟩

/-- At every face, the orbit state is the same complete coefficient gap
multiplied by the exact natural-number path count.  In particular, the path
count is not an inverse-density weight. -/
theorem coefficientGapOrbitState_apply_eq_multiplicity_smul
    {sigma tau : ℝ} (depth radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) (face) :
    (coefficientGapOrbitState depth radius hzero).1 face =
      (collaredOrbitMultiplicity depth face : ℂ) •
        canonicalSourceDuhamelCoefficientGap radius hzero := by
  exact collaredOrbitSynthesis_apply_eq_multiplicity_smul
    depth (canonicalSourceDuhamelCoefficientGap radius hzero) face

/-- The authenticated K6.2 analysis map recovers the coefficient gap
exactly.  All multiplicity factors cancel before any limit is taken. -/
@[simp]
theorem collaredOrbitAnalysis_coefficientGapOrbitState
    {sigma tau : ℝ} (depth radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    collaredOrbitAnalysis depth
        (coefficientGapOrbitState depth radius hzero) =
      canonicalSourceDuhamelCoefficientGap radius hzero := by
  exact collaredOrbitAnalysis_synthesis depth
    (canonicalSourceDuhamelCoefficientGap radius hzero)

/-- The exact norm of the recovered gap is independent of the collared
depth.  The contractive norm estimate for orbit analysis therefore cannot
be read as strict decay of the encoded coefficient profile. -/
theorem norm_collaredOrbitAnalysis_coefficientGapOrbitState
    {sigma tau : ℝ} (depth radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ‖collaredOrbitAnalysis depth
        (coefficientGapOrbitState depth radius hzero)‖ =
      ‖canonicalSourceDuhamelCoefficientGap radius hzero‖ := by
  rw [collaredOrbitAnalysis_coefficientGapOrbitState]

/-! ## Growing-depth feasibility audit -/

/-- Even on the proposed diagonal `depth = radius`, authenticated orbit
analysis returns the original analytic-radius coefficient gap termwise. -/
@[simp]
theorem diagonalCollaredOrbitAnalysis_coefficientGap
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    collaredOrbitAnalysis radius
        (coefficientGapOrbitState radius radius hzero) =
      canonicalSourceDuhamelCoefficientGap radius hzero := by
  exact collaredOrbitAnalysis_coefficientGapOrbitState
    radius radius hzero

/-- The diagonal orbit route tends to zero if and only if the original
coefficient gap tends to zero.  This is the exact feasibility result for the
proposed path-multiplicity squeeze. -/
theorem diagonalCollaredOrbitGap_tendsto_zero_iff
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
        (fun radius : ℕ =>
          collaredOrbitAnalysis radius
            (coefficientGapOrbitState radius radius hzero))
        atTop (nhds 0) ↔
      Tendsto
        (fun radius : ℕ =>
          canonicalSourceDuhamelCoefficientGap radius hzero)
        atTop (nhds 0) := by
  simp only [diagonalCollaredOrbitAnalysis_coefficientGap]

/-- Combining K6.17 with the diagonal audit shows that the proposed orbit
squeeze is exactly equivalent to the already isolated affine-source limit;
it supplies no additional convergence input. -/
theorem canonicalSource_tendsto_iff_diagonalCollaredOrbitGap_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
        (fun radius : ℕ =>
          canonicalCrossRoleSourceCoefficientProfile sigma tau radius)
        atTop (nhds (canonicalCompletedDuhamelCoefficientTarget hzero)) ↔
      Tendsto
        (fun radius : ℕ =>
          collaredOrbitAnalysis radius
            (coefficientGapOrbitState radius radius hzero))
        atTop (nhds 0) :=
  (canonicalCrossRoleSourceCoefficientProfile_tendsto_iff_gap_tendsto_zero
      hzero).trans
    (diagonalCollaredOrbitGap_tendsto_zero_iff hzero).symm

end

end NativeCanonicalEulerXiZeroCoefficientGapSqueeze
end AnalyticEEP
end HatHull
end EEPRH
