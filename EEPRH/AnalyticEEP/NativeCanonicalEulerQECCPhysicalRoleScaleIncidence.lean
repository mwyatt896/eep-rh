import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalBacktrackGreen

/-!
# Physical cross-role incidence on the QECC H-panel seam

The two corrected Green roles traverse the same nondegenerate physical
segment in opposite directions.  This determines a parameter-independent
cellular incidence operator: the boundary of a role-labelled current is the
difference between the scale and boundary-return currents at one endpoint,
and its negative at the other endpoint.

The resulting Gram energy is a genuine positive physical energy

`2 * ‖scaleCurrent - boundaryReturnCurrent‖²`.

It is derived from the exact same-segment certificate, not selected from a
desired spectral defect.  This file deliberately stops before identifying
that Gram energy with the corrected Euler Green pairing; that is the finite
Green--Stokes/current-equation gate.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalRoleScaleIncidence

open scoped RealInnerProductSpace
open CAPQECCPhysicalHBacktrack
open NativeCanonicalEulerQECCPhysicalBacktrackGreen
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

noncomputable section

/-- The two exact endpoints of the selected physical belt segment. -/
inductive PhysicalHMiddleEndpoint where
  | initial
  | terminal
  deriving DecidableEq, Repr

instance : Fintype PhysicalHMiddleEndpoint where
  elems := {.initial, .terminal}
  complete endpoint := by
    cases endpoint <;> simp

/-- Exact geometric coordinate of either endpoint. -/
def physicalHMiddleEndpointPoint :
    PhysicalHMiddleEndpoint → ExactPoint
  | .initial => physicalHMiddleStart
  | .terminal => physicalHMiddleFinish

/-- The two endpoint coordinates are distinct. -/
theorem physicalHMiddleEndpointPoint_ne :
    physicalHMiddleEndpointPoint .initial ≠
      physicalHMiddleEndpointPoint .terminal :=
  physicalHMiddle_endpoints_ne

/--
Oriented incidence coefficient of a role traversal at a physical endpoint.
The scale traversal is the positive physical row; boundary return is the
opposite row.
-/
def physicalRoleScaleIncidence
    (role : RoleScaleSeamRole)
    (endpoint : PhysicalHMiddleEndpoint) : ℝ :=
  match role, endpoint with
  | .scale, .initial => 1
  | .scale, .terminal => -1
  | .boundaryReturn, .initial => -1
  | .boundaryReturn, .terminal => 1

/-- A Hilbert-valued current on the two physical role traversals. -/
abbrev PhysicalRoleScaleCurrent (H : Type*) :=
  RoleScaleSeamRole → H

/-- Cellular boundary of a role-labelled current on the physical segment. -/
def physicalRoleScaleBoundaryOperator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H)
    (endpoint : PhysicalHMiddleEndpoint) : H :=
  physicalRoleScaleIncidence .scale endpoint • current .scale +
    physicalRoleScaleIncidence .boundaryReturn endpoint •
      current .boundaryReturn

/-- At the initial endpoint the physical boundary is scale minus return. -/
theorem physicalRoleScaleBoundaryOperator_initial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) :
    physicalRoleScaleBoundaryOperator current .initial =
      current .scale - current .boundaryReturn := by
  simp [physicalRoleScaleBoundaryOperator, physicalRoleScaleIncidence,
    sub_eq_add_neg]

/-- At the terminal endpoint the physical boundary has opposite sign. -/
theorem physicalRoleScaleBoundaryOperator_terminal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) :
    physicalRoleScaleBoundaryOperator current .terminal =
      current .boundaryReturn - current .scale := by
  simp [physicalRoleScaleBoundaryOperator, physicalRoleScaleIncidence,
    sub_eq_add_neg, add_comm]

/-- The physical segment has no unaccounted boundary charge. -/
theorem physicalRoleScaleBoundaryOperator_endpoint_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) :
    physicalRoleScaleBoundaryOperator current .initial +
        physicalRoleScaleBoundaryOperator current .terminal = 0 := by
  rw [physicalRoleScaleBoundaryOperator_initial,
    physicalRoleScaleBoundaryOperator_terminal]
  abel

/-- Positive Gram energy of the physical incidence operator. -/
def physicalRoleScaleIncidenceEnergy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) : ℝ :=
  ‖physicalRoleScaleBoundaryOperator current .initial‖ ^ 2 +
    ‖physicalRoleScaleBoundaryOperator current .terminal‖ ^ 2

/-- Exact normal form: both endpoints measure the same role difference. -/
theorem physicalRoleScaleIncidenceEnergy_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) :
    physicalRoleScaleIncidenceEnergy current =
      2 * ‖current .scale - current .boundaryReturn‖ ^ 2 := by
  rw [physicalRoleScaleIncidenceEnergy,
    physicalRoleScaleBoundaryOperator_initial,
    physicalRoleScaleBoundaryOperator_terminal]
  have hopposite :
      current .boundaryReturn - current .scale =
        -(current .scale - current .boundaryReturn) := by
    abel
  rw [hopposite, norm_neg]
  ring

/-- The physical incidence Gram energy is nonnegative. -/
theorem physicalRoleScaleIncidenceEnergy_nonnegative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) :
    0 ≤ physicalRoleScaleIncidenceEnergy current := by
  rw [physicalRoleScaleIncidenceEnergy_eq]
  positivity

/-- The physical operator genuinely mixes the two role currents. -/
theorem physicalRoleScaleBoundaryOperator_eq_zero_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (current : PhysicalRoleScaleCurrent H) :
    (∀ endpoint,
        physicalRoleScaleBoundaryOperator current endpoint = 0) ↔
      current .scale = current .boundaryReturn := by
  constructor
  · intro hzero
    have hinitial := hzero .initial
    rw [physicalRoleScaleBoundaryOperator_initial, sub_eq_zero] at hinitial
    exact hinitial
  · intro hequal endpoint
    cases endpoint with
    | initial =>
        rw [physicalRoleScaleBoundaryOperator_initial, hequal, sub_self]
    | terminal =>
        rw [physicalRoleScaleBoundaryOperator_terminal, hequal, sub_self]

/-- The complete finite physical provenance for the derived positive block. -/
structure QECCPhysicalRoleScaleIncidenceCertificate : Prop where
  seam : QECCPhysicalRoleScaleGreenCertificate
  endpointsDistinct :
    physicalHMiddleEndpointPoint .initial ≠
      physicalHMiddleEndpointPoint .terminal
  boundaryConservative :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (current : PhysicalRoleScaleCurrent H),
      physicalRoleScaleBoundaryOperator current .initial +
          physicalRoleScaleBoundaryOperator current .terminal = 0
  gramNonnegative :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (current : PhysicalRoleScaleCurrent H),
      0 ≤ physicalRoleScaleIncidenceEnergy current

/-- The exact QECC seam constructs the fixed cross-role positive block. -/
theorem qecCPhysicalRoleScaleIncidenceCertificate :
    QECCPhysicalRoleScaleIncidenceCertificate where
  seam := qecCPhysicalRoleScaleGreenCertificate
  endpointsDistinct := physicalHMiddleEndpointPoint_ne
  boundaryConservative := physicalRoleScaleBoundaryOperator_endpoint_sum
  gramNonnegative := physicalRoleScaleIncidenceEnergy_nonnegative

end

end NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
end AnalyticEEP
end HatHull
end EEPRH
