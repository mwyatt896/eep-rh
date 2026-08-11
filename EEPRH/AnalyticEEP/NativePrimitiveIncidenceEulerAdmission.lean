import EEPRH.AnalyticEEP.NativeEulerCAPGreenTelescoping
import EEPRH.AnalyticEEP.NativeClosedEulerRestrictedPositiveFibre

/-!
# Primitive-incidence Euler admission: final exact boundary

This module closes the requested incidence-first audit.

* The authenticated Hat/CAP occurrence rules provide a directed, lossless,
  refinement-coherent carrier.
* They do not force positive parameter-weighted Euler admission: an explicit
  closed current accepted by every primitive rule violates such admission at
  a strict-right parameter.
* Restricting the requested admission statement to actual native Xi zeros
  makes it equivalent to the native critical-line theorem, and hence strong
  enough to imply Mathlib's `RiemannHypothesis`.

Accordingly the missing input is not another completion or telescoping lemma.
It is a new arithmetic coupling between the five Euler roles that is absent
from the authenticated CAP occurrence table.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePrimitiveIncidenceEulerAdmission

open scoped RealInnerProductSpace
open NativeClosedEulerRestrictedPositiveFibre
open NativeCriticalStripDependency
open NativeDirectedEulerCAPCells
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPGreenTelescoping
open NativeEulerCAPTileFirst
open NativeEulerMellinArithmeticCAPScattering
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-- Mellin mode decoded from any completed five-cell CAP current. -/
def decodedPrimitiveMellinMode
    (current : CompletedClosedEulerCAPCurrent PhaseScalar) :
    SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (decodedFiveCellRoot current 1)
    xiOperatorTestState

/-- The explicit primitive closed current decodes to the nonzero test mode. -/
theorem decodedPrimitiveMellinMode_geometryOnlyClosedCurrent :
    decodedPrimitiveMellinMode geometryOnlyClosedCurrent =
      geometryOnlyClosedMellinMode := by
  rw [decodedPrimitiveMellinMode,
    geometryOnlyClosedCurrent_mellin_one,
    geometryOnlyClosedMellinMode_eq]
  exact DFunLike.congr_fun spectralHatMultiplicationOperator_one _

/--
The statement that bare primitive incidence positively realizes every closed
current at every spectral parameter.
-/
def PrimitiveIncidenceUniversalPositiveRouting : Prop :=
  ∀ (point : SpectralPoint)
    (current : CompletedClosedEulerCAPCurrent PhaseScalar),
    decodedFiveCellRoot current 0 = 0 →
    decodedPrimitiveMellinMode current ≠ 0 →
    ∃ (J : SpectralHatHilbert →ₗᵢ[ℝ]
          ArithmeticCAPPortHilbert)
      (P : ArithmeticCAPPortHilbert →L[ℝ]
          SpectralHatHilbert),
      (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      spectralForwardHierarchyTransfer point
          (decodedPrimitiveMellinMode current) =
        P (J (decodedPrimitiveMellinMode current))

/-- Bare primitive incidence cannot force universal positive routing. -/
theorem not_primitiveIncidenceUniversalPositiveRouting :
    ¬ PrimitiveIncidenceUniversalPositiveRouting := by
  intro hrouting
  have hmode : decodedPrimitiveMellinMode geometryOnlyClosedCurrent ≠ 0 := by
    rw [decodedPrimitiveMellinMode_geometryOnlyClosedCurrent]
    exact geometryOnlyClosedMellinMode_ne_zero
  obtain ⟨J, P, hP, hfactor⟩ :=
    hrouting strictRightTestPoint geometryOnlyClosedCurrent
      geometryOnlyClosedCurrent_outer_zero hmode
  apply no_positiveRouting_for_geometryOnlyClosedCurrent
  refine ⟨J, P, hP, ?_⟩
  simpa [decodedPrimitiveMellinMode_geometryOnlyClosedCurrent] using hfactor

/-!
## The native-zero restriction

Once the domain is restricted from all primitive closed currents to the
specific arithmetic current over every native Xi zero, the requested theorem
is exactly the already isolated paired-positive-fibre statement.
-/

/-- Every native Xi zero is admitted by a forward and reflected positive CAP route. -/
abbrev NativeZeroPrimitiveArithmeticRouting : Prop :=
  EveryClosedEulerHasPairedPositiveFibre

/-- Native-zero arithmetic routing is exactly the native critical-line law. -/
theorem nativeZeroPrimitiveArithmeticRouting_iff_criticalLine :
    NativeZeroPrimitiveArithmeticRouting ↔
      (∀ sigma tau : ℝ,
        NativeCompletedXiEEP.nativeXiEEP sigma tau = 0 →
          sigma = (1 / 2 : ℝ)) :=
  everyClosedEulerHasPairedPositiveFibre_iff_criticalLine

/-- Such an additional arithmetic routing theorem would imply RH. -/
theorem riemannHypothesis_of_nativeZeroPrimitiveArithmeticRouting
    (hrouting : NativeZeroPrimitiveArithmeticRouting) :
    RiemannHypothesis :=
  riemannHypothesis_of_everyClosedEulerHasPairedPositiveFibre hrouting

end

end NativePrimitiveIncidenceEulerAdmission
end AnalyticEEP
end HatHull
end EEPRH
