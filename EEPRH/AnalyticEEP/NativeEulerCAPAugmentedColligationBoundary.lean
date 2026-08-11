import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedGreenTelescoping
import EEPRH.AnalyticEEP.NativeEulerMellinArithmeticCAPScattering

/-!
# Exact boundary of the augmented Euler--CAP colligation

The signed Green boundary port is now intrinsic: it is obtained from the
linearized Fold and the oriented collar-to-boundary incidence.  This file
states the remaining conservative-colligation property using that fixed port
and proves its exact logical boundary at a closed finite Euler response.

For a nonzero Mellin/Hat state and a closed Euler port, existence of a
positive CAP detail completing the augmented lossless balance is equivalent
to the centered left-half-plane inequality.  The forward implication uses
only the signed Green identity.  The reverse implication reuses the existing
conditional two-port scattering construction, whose square-root detail is
available only after the inequality has been supplied.

Thus this module does not prove the missing admission theorem.  It prevents
the conditional detail channel from being mistaken for an incidence-derived
proof and records exactly what a future primitive CAP colligation must
establish without assuming the inequality.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAugmentedColligationBoundary

open scoped Classical RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPInterRoleJunction
open NativeEulerMellinArithmeticCAPScattering
open NativeSpectralHatCoupling
open NativeXiMellinSelectionBoundary

noncomputable section

/-- The complex parameter represented by a real spectral point. -/
def spectralPointComplex (point : SpectralPoint) : ℂ :=
  (point.1 : ℂ) + (point.2 : ℂ) * Complex.I

/--
The exact augmented colligation target for the canonical multiplicative
Euler boundary port.  Only the concrete CAP detail state is existential;
the input, visible transfer, and boundary port are fixed.
-/
def HasCanonicalEulerCAPAugmentedColligation
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : Prop :=
  ∃ detail : SpectralHatHilbert,
    HasAugmentedLosslessBalance
      state
      (spectralForwardHierarchyTransfer point state)
      detail
      (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff
          (spectralPointComplex point)))

/-- A finite Euler boundary zero closes both traces of the canonical port. -/
theorem canonicalPort_closed_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff
          (spectralPointComplex point))).value = 0 ∧
      (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff
          (spectralPointComplex point))).normalFlux = 0 :=
  multiplicativeEulerBoundaryPort_closed_of_boundary_zero hzero

/--
At a closed Euler port, a conservative augmented colligation on a nonzero
state forces the centered left-half-plane inequality.
-/
theorem leftHalfPlane_of_canonicalAugmentedColligation
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcolligation :
      HasCanonicalEulerCAPAugmentedColligation cutoff point state) :
    point.1 ≤ (1 / 2 : ℝ) := by
  obtain ⟨detail, hbalance⟩ := hcolligation
  exact leftHalfPlane_of_multiplicativeBoundaryBalance
    cutoff point state detail hstate hzero hbalance

/--
Once the left-half-plane inequality is already known, the old conditional
two-port detail realizes the closed augmented balance.  This direction is a
construction, not an incidence-derived proof of the inequality.
-/
theorem canonicalAugmentedColligation_of_leftHalfPlane
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    HasCanonicalEulerCAPAugmentedColligation cutoff point state := by
  let detail : SpectralHatHilbert :=
    arithmeticCAPDetail
      (arithmeticCAPScattering point hpoint state)
  refine ⟨detail, ?_⟩
  obtain ⟨hvalue, hflux⟩ :=
    canonicalPort_closed_of_boundary_zero hzero
  have hledger :=
    arithmeticCAP_positive_cell_ledger point hpoint state
  unfold HasAugmentedLosslessBalance
  simp only [SignedBoundaryPort.incoming, SignedBoundaryPort.outgoing]
  rw [hvalue, hflux]
  simp [boundaryWaveEnergy]
  simpa [detail] using hledger

/--
Exact closed-port boundary: for a nonzero state, canonical augmented
colligation existence is equivalent to the centered left half-plane.
-/
theorem canonicalAugmentedColligation_iff_leftHalfPlane
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    HasCanonicalEulerCAPAugmentedColligation cutoff point state ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  constructor
  · exact leftHalfPlane_of_canonicalAugmentedColligation
      cutoff point state hstate hzero
  · intro hpoint
    exact canonicalAugmentedColligation_of_leftHalfPlane
      cutoff point state hpoint hzero

end

end NativeEulerCAPAugmentedColligationBoundary
end AnalyticEEP
end HatHull
end EEPRH
