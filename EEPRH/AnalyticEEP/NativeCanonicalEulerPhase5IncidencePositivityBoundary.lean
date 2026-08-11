import EEPRH.AnalyticEEP.NativeCanonicalEulerColouredGreenSelectionBoundary

/-!
# What phase-5 incidence does and does not force

The phase-5 convention now constructs exact opposite role/scale occurrences
and proves their algebraic pointed-polygon refinement stability.  This file
checks the next logical gate adversarially: whether that combinatorial
certificate alone forces the associated signed Green pairing to be
nonnegative.

It does not.  A one-dimensional real Green local system can be attached to
the very same occurrence certificate with negative coloured flux.  Thus the
missing positive theorem must use a carrier-specific metric/current law
which couples the canonical Euler amplitudes to the authenticated incidence;
ownership and refinement of the sides alone are insufficient.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhase5IncidencePositivityBoundary

open NativeEulerCAPAugmentedSignedGreen
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerPhase5AlgebraicCollarBridge

noncomputable section

/-- A negative scale port on the one-dimensional real Hilbert carrier. -/
def negativeScalePort : SignedBoundaryPort ℝ where
  value := 1
  normalFlux := -1

/-- A silent return port. -/
def zeroBoundaryReturnPort : SignedBoundaryPort ℝ where
  value := 0
  normalFlux := 0

/-- A Green local system compatible with any occurrence ownership data but
with strictly negative coloured boundary pairing. -/
def negativeTestGreenLocalSystem : RoleScaleGreenLocalSystem ℝ where
  scalePort := negativeScalePort
  boundaryReturnPort := zeroBoundaryReturnPort

@[simp]
theorem signedGreenFlux_negativeScalePort :
    signedGreenFlux negativeScalePort = -2 := by
  norm_num [signedGreenFlux, negativeScalePort, real_inner_comm]

@[simp]
theorem signedGreenFlux_zeroBoundaryReturnPort :
    signedGreenFlux zeroBoundaryReturnPort = 0 := by
  norm_num [signedGreenFlux, zeroBoundaryReturnPort]

/-- Exact countermodel: the middle coloured boundary is negative. -/
theorem negativeTestGreenLocalSystem_pairing :
    roleScaleGreenPairing negativeTestGreenLocalSystem
        hMiddleRoleScaleBoundary = -2 := by
  rw [roleScaleGreenPairing_hMiddleRoleScaleBoundary]
  change signedGreenFlux negativeScalePort -
      signedGreenFlux zeroBoundaryReturnPort = -2
  rw [signedGreenFlux_negativeScalePort,
    signedGreenFlux_zeroBoundaryReturnPort]
  norm_num

/-- Consequently the exact phase-5 algebraic occurrence certificate cannot,
without a further carrier-specific Green law, imply universal
nonnegativity of arbitrary compatible local coefficients. -/
theorem phase5_algebraic_incidence_does_not_force_universal_nonnegativity :
    ¬ (∀ system : RoleScaleGreenLocalSystem ℝ,
        0 ≤ roleScaleGreenPairing system hMiddleRoleScaleBoundary) := by
  intro hall
  have := hall negativeTestGreenLocalSystem
  rw [negativeTestGreenLocalSystem_pairing] at this
  norm_num at this

/-- The unconditional phase-5 occurrence certificate remains available in
the same theory as the negative countermodel. -/
def authenticatedPhase5OccurrenceCertificate :=
  phase5AlgebraicRoleScaleOccurrenceCertificate

end

end NativeCanonicalEulerPhase5IncidencePositivityBoundary
end AnalyticEEP
end HatHull
end EEPRH
