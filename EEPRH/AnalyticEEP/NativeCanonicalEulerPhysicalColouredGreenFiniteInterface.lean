import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5IncidencePositivityBoundary

/-!
# Finite positive coloured Green interface on the corrected carrier

This is the exact finite-to-completed interface which the physical CAP cell
calculation must inhabit.  It does not postulate passivity or a zero
location.  Instead it asks for finite nonnegative bulk energies and an
explicit residual which becomes arbitrarily small when the already-defined
external native-Xi boundary closes.

The epsilon formulation is intentionally elementary.  It makes clear that
the completed sign follows from finite positive identities and tail control,
not from declaring a limiting state admitted.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhysicalColouredGreenFiniteInterface

open NativeCanonicalEulerTileCarrier
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerColouredGreenSelectionBoundary
open NativeCompletedXiEEP

noncomputable section

/-- Data produced by a successful finite physical coloured Green--Stokes
calculation.  `bulkEnergy` is intended to be the finite CAP Gram/detail sum;
`error` contains the exposed Xi seam and the two cutoff tails. -/
structure CanonicalEulerPositiveGreenApproximation where
  bulkEnergy : ℝ → ℝ → ℕ → ℝ
  error : ℝ → ℝ → ℕ → ℝ
  bulk_nonnegative :
    ∀ sigma tau depth, 0 ≤ bulkEnergy sigma tau depth
  finite_identity :
    ∀ sigma tau depth,
      roleScaleGreenPairing
          (correctedCarrierRoleScaleGreenLocalSystem
            (canonicalCarrier sigma tau))
          hMiddleRoleScaleBoundary =
        bulkEnergy sigma tau depth + error sigma tau depth
  error_small_at_nativeXi_zero :
    ∀ sigma tau,
      nativeXiEEP sigma tau = 0 →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ depth : ℕ, |error sigma tau depth| < epsilon

/-- Finite nonnegative energy plus a vanishing external/tail residual forces
the completed corrected coloured Green pairing to be nonnegative at a native
Xi zero. -/
theorem colouredGreen_nonnegative_at_zero_of_finiteApproximation
    (approximation : CanonicalEulerPositiveGreenApproximation)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ roleScaleGreenPairing
      (correctedCarrierRoleScaleGreenLocalSystem
        (canonicalCarrier sigma tau))
      hMiddleRoleScaleBoundary := by
  let green : ℝ :=
    roleScaleGreenPairing
      (correctedCarrierRoleScaleGreenLocalSystem
        (canonicalCarrier sigma tau))
      hMiddleRoleScaleBoundary
  by_contra hnot
  have hnegative : green < 0 := lt_of_not_ge hnot
  let epsilon : ℝ := -green / 2
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  obtain ⟨depth, herror⟩ :=
    approximation.error_small_at_nativeXi_zero
      sigma tau hzero epsilon hepsilon
  have hbulk := approximation.bulk_nonnegative sigma tau depth
  have hidentity := approximation.finite_identity sigma tau depth
  have hlower : -epsilon < approximation.error sigma tau depth :=
    (abs_lt.mp herror).1
  change green =
      approximation.bulkEnergy sigma tau depth +
        approximation.error sigma tau depth at hidentity
  dsimp [epsilon] at hlower
  nlinarith

/-- A concrete finite approximation inhabits the exact global sign predicate
isolated in the previous module. -/
theorem everyZero_colouredGreen_nonnegative_of_finiteApproximation
    (approximation : CanonicalEulerPositiveGreenApproximation) :
    EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen := by
  intro sigma tau hzero
  exact colouredGreen_nonnegative_at_zero_of_finiteApproximation
    approximation hzero

/-- The complete already-proved suffix from one finite physical Green--Stokes
constructor to Mathlib's RH proposition. -/
theorem riemannHypothesis_of_finitePhysicalColouredGreen
    (approximation : CanonicalEulerPositiveGreenApproximation) :
    RiemannHypothesis :=
  riemannHypothesis_of_everyZero_colouredGreen_nonnegative
    (everyZero_colouredGreen_nonnegative_of_finiteApproximation approximation)

end

end NativeCanonicalEulerPhysicalColouredGreenFiniteInterface
end AnalyticEEP
end HatHull
end EEPRH
