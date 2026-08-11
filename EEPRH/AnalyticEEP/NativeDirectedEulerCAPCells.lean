import EEPRH.AnalyticEEP.NativeEulerMellinPortIntertwining
import EEPRH.AnalyticEEP.NativeEulerCAPTileFirstFreedom
import EEPRH.AnalyticEEP.NativeEulerMellinArithmeticCAPScattering

/-!
# Directed Euler/CAP occurrence cells and the primitive-routing boundary

The authenticated CAP substitution has twenty-two labelled occurrences.
This file retains those labels for all five Euler roles simultaneously and
proves the exact lift--route--coarsen identity.  It then audits what this
primitive routing actually constrains.

The result is decisive.  The occurrence table routes each Euler role
independently.  Cellular closedness and substitution coherence accept every
choice of the two reciprocal amplitudes in every role.  In particular, the
primitive rules admit a closed, nonzero Mellin current at a strictly expanding
spectral parameter.  No positive lossless factorization of the weighted
Mellin transfer can exist for that current.

Thus a positive Euler-weighted Green identity cannot be derived from the
currently authenticated incidence table alone.  A successful extension must
add and authenticate an arithmetic routing law coupling the five roles; it
cannot merely relabel the existing twenty-two occurrence ports.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeDirectedEulerCAPCells

open scoped BigOperators QuadraticAlgebra RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPFiniteColligation
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeEulerCAPTileFirstFreedom
open NativeEulerMellinArithmeticCAPScattering
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## All five roles on the labelled occurrence carrier -/

/-- Twenty-two labelled occurrence ports for each of the five Euler roles. -/
abbrev DirectedEulerCAPPorts (R : Type*) [CommRing R] :=
  EulerCAPCellKind → OccurrenceCAPPort (AP.XiCoeff R)

/-- Retain the exact parent, child slot, orientation, and arithmetic role. -/
def liftDirectedEulerCAPLayer
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) : DirectedEulerCAPPorts R :=
  fun kind => orientedOccurrenceLift (layer.cell kind)

/-- Forget occurrence labels only after routing, role by role. -/
def coarsenDirectedEulerCAPPorts
    {R : Type*} [CommRing R]
    (ports : DirectedEulerCAPPorts R) :
    EulerCAPCellKind → EulerCAPFaceCurrent R :=
  fun kind => coarsenOccurrencePorts (ports kind)

/--
The full directed route is exactly the authenticated CAP refinement on every
Euler role.  No arithmetic role is mixed with any other role.
-/
theorem coarsen_liftDirectedEulerCAPLayer
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) :
    coarsenDirectedEulerCAPPorts (liftDirectedEulerCAPLayer layer) =
      fun kind => refineEulerCAPFaceCurrent (layer.cell kind) := by
  funext kind
  exact coarsen_orientedOccurrenceLift (layer.cell kind)

/-- Coarsening the directed route gives the next refined layer cell. -/
theorem coarsen_liftDirectedEulerCAPLayer_eq_refinedCell
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R)
    (kind : EulerCAPCellKind) :
    coarsenDirectedEulerCAPPorts
        (liftDirectedEulerCAPLayer layer) kind =
      (refineEulerCAPLayer layer).cell kind := by
  exact congrFun (coarsen_liftDirectedEulerCAPLayer layer) kind

/-! ## Exact freedom of the five arithmetic roles -/

/--
An arbitrary pair of reciprocal amplitudes in every Euler role.  Each pair is
realized by the two published closed CAP cycles.
-/
def arbitraryFiveCellSeed
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) :
    ClosedCoordinateEulerCAPLayer PhaseScalar where
  coordinate kind := reciprocalToClosedCAPCoordinates (source kind)

/-- Every arbitrary five-role source generates a coherent completed current. -/
def arbitraryFiveCellCurrent
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar) :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  CompletedClosedEulerCAPCurrent.ofSeed (arbitraryFiveCellSeed source)

/-- The root decoder recovers every arbitrary source coefficient exactly. -/
@[simp]
theorem arbitraryFiveCellCurrent_root_decode
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar)
    (kind : EulerCAPCellKind) :
    closedCAPCoordinatesToReciprocal
        ((arbitraryFiveCellCurrent source).coordinateLayer 0
          |>.coordinate kind) =
      source kind := by
  exact closedCAPCoordinatesToReciprocal_roundtrip _

/--
The directed occurrence route also accepts every arbitrary five-role source.
This is a theorem about the authenticated occurrence data, not a dimension
count or a numerical experiment.
-/
theorem arbitraryFiveCellCurrent_occurrence_coherent
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar)
    (kind : EulerCAPCellKind) :
    coarsenOccurrencePorts
        (orientedOccurrenceLift
          ((arbitraryFiveCellSeed source).toLayer.cell kind)) =
      (refineEulerCAPLayer
        (arbitraryFiveCellSeed source).toLayer).cell kind := by
  exact coarsen_liftDirectedEulerCAPLayer_eq_refinedCell
    (arbitraryFiveCellSeed source).toLayer kind

/-! ## A symbolic geometry-only closed current at an expanding parameter -/

/-- Zero outer reciprocal coordinate and unit Mellin coordinate. -/
def unitMellinReciprocal : Fin 2 → PhaseScalar :=
  ![0, 1]

/-- Put the unit Mellin pair in the prime role and zero in all other roles. -/
def geometryOnlyClosedSource :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  fun kind => if kind = primeCell then unitMellinReciprocal else 0

/-- The resulting current satisfies every present primitive CAP rule. -/
def geometryOnlyClosedCurrent :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  arbitraryFiveCellCurrent geometryOnlyClosedSource

/-- Decode and sum one reciprocal channel over all five roles. -/
def decodedFiveCellRoot
    (current : CompletedClosedEulerCAPCurrent PhaseScalar)
    (channel : Fin 2) : PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    closedCAPCoordinatesToReciprocal
      ((current.coordinateLayer 0).coordinate kind) channel

/-- The primitive closed current has zero outer reciprocal boundary. -/
@[simp]
theorem geometryOnlyClosedCurrent_outer_zero :
    decodedFiveCellRoot geometryOnlyClosedCurrent 0 = 0 := by
  unfold decodedFiveCellRoot
  simp only [geometryOnlyClosedCurrent,
    arbitraryFiveCellCurrent_root_decode]
  simp [geometryOnlyClosedSource, unitMellinReciprocal,
    primeCell, Fin.sum_univ_succ]

/-- The same closed current retains a nonzero unit Mellin coordinate. -/
@[simp]
theorem geometryOnlyClosedCurrent_mellin_one :
    decodedFiveCellRoot geometryOnlyClosedCurrent 1 = 1 := by
  unfold decodedFiveCellRoot
  simp only [geometryOnlyClosedCurrent,
    arbitraryFiveCellCurrent_root_decode]
  simp [geometryOnlyClosedSource, unitMellinReciprocal,
    primeCell, Fin.sum_univ_succ]

/-- Spectral Hat mode read from the primitive current's Mellin coordinate. -/
def geometryOnlyClosedMellinMode : SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (decodedFiveCellRoot geometryOnlyClosedCurrent 1)
    xiOperatorTestState

/-- The read mode is exactly the fixed nonzero test mode. -/
theorem geometryOnlyClosedMellinMode_eq :
    geometryOnlyClosedMellinMode = xiOperatorTestState := by
  rw [geometryOnlyClosedMellinMode,
    geometryOnlyClosedCurrent_mellin_one]
  exact DFunLike.congr_fun spectralHatMultiplicationOperator_one _

/-- The primitive closed mode is nonzero. -/
theorem geometryOnlyClosedMellinMode_ne_zero :
    geometryOnlyClosedMellinMode ≠ 0 := by
  rw [geometryOnlyClosedMellinMode_eq]
  exact xiOperatorTestState_ne_zero

/-- A concrete spectral point strictly right of the center line. -/
def strictRightTestPoint : SpectralPoint :=
  (1, 0)

theorem strictRightTestPoint_gt_half :
    (1 / 2 : ℝ) < strictRightTestPoint.1 := by
  norm_num [strictRightTestPoint]

/--
Despite satisfying primitive CAP closedness and all occurrence refinement
rules, the test current cannot possess a positive lossless realization of its
weighted Mellin transport at the strict-right test point.
-/
theorem no_positiveRouting_for_geometryOnlyClosedCurrent :
    ¬ ∃ (J : SpectralHatHilbert →ₗᵢ[ℝ]
            ArithmeticCAPPortHilbert)
        (P : ArithmeticCAPPortHilbert →L[ℝ]
            SpectralHatHilbert),
      (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      spectralForwardHierarchyTransfer strictRightTestPoint
          geometryOnlyClosedMellinMode =
        P (J geometryOnlyClosedMellinMode) := by
  exact no_arithmeticCAPScattering_of_strictRight
    strictRightTestPoint geometryOnlyClosedMellinMode_ne_zero
    strictRightTestPoint_gt_half

/-!
## Consequence

The theorem above is the formal boundary of the proposed finite Green route.
Any new positive identity must use an additional arithmetic coupling law that
excludes `geometryOnlyClosedCurrent`.  Such a law is not present in the CAP
face/edge incidence, the twenty-two occurrence table, cellular closedness, or
substitution coherence formalized above.
-/

end

end NativeDirectedEulerCAPCells
end AnalyticEEP
end HatHull
end EEPRH
