import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
import EEPRH.AnalyticEEP.NativeCanonicalEulerPhysicalColouredGreenFiniteInterface

/-!
# The physical QECC seam as the corrected Euler Green--Stokes boundary

The fixed incidence row constructed from the QECC H-panel seam acts on two
different Hilbert currents:

* the Dirichlet current, containing the values of the hierarchy-scale and
  boundary-return ports; and
* the normal current, containing their outward normal traces.

This file evaluates the resulting physical Green pairing.  Away from a
native-Xi zero it differs from the corrected coloured Green mismatch by an
explicit cross-role residual.  At a native-Xi zero both boundary-return
traces close, the residual vanishes, and the physical incidence pairing is
exactly the corrected Green mismatch.

The final interface is the honest finite Stokes target: construct a
nonnegative CAP bulk energy whose difference from this physical incidence
pairing tends to zero.  An inhabitant of that interface implies the existing
finite coloured-Green approximation, and hence Mathlib's RH proposition.
No sign, admission, zero-location, critical-line, or RH premise is inserted
into the physical operator or the comparison theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary

open scoped RealInnerProductSpace
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerPhysicalColouredGreenFiniteInterface
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeEulerCAPAugmentedSignedGreen
open NativeSpectralHatCoupling

noncomputable section

/-! ## Same-carrier physical boundary currents -/

/-- Values of the two corrected ports, read from one canonical carrier. -/
def carrierPhysicalRoleDirichletCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    PhysicalRoleScaleCurrent SpectralHatHilbert
  | .scale => (carrierFoldScaleCollarBoundaryPort carrier).value
  | .boundaryReturn => (carrierBoundaryReturnPort carrier).value

/-- Normal traces of the same two corrected ports. -/
def carrierPhysicalRoleNormalCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    PhysicalRoleScaleCurrent SpectralHatHilbert
  | .scale => (carrierFoldScaleCollarBoundaryPort carrier).normalFlux
  | .boundaryReturn => (carrierBoundaryReturnPort carrier).normalFlux

@[simp]
theorem carrierPhysicalRoleDirichletCurrent_scale
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalRoleDirichletCurrent carrier .scale =
      (carrierFoldScaleCollarBoundaryPort carrier).value :=
  rfl

@[simp]
theorem carrierPhysicalRoleDirichletCurrent_boundaryReturn
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalRoleDirichletCurrent carrier .boundaryReturn =
      (carrierBoundaryReturnPort carrier).value :=
  rfl

@[simp]
theorem carrierPhysicalRoleNormalCurrent_scale
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalRoleNormalCurrent carrier .scale =
      (carrierFoldScaleCollarBoundaryPort carrier).normalFlux :=
  rfl

@[simp]
theorem carrierPhysicalRoleNormalCurrent_boundaryReturn
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalRoleNormalCurrent carrier .boundaryReturn =
      (carrierBoundaryReturnPort carrier).normalFlux :=
  rfl

/-! ## The finite physical Green boundary form -/

/--
Green pairing induced by the two endpoint rows of the physical segment.
There is no extra factor of two here: the two opposite endpoint rows already
contribute the two copies which occur in `signedGreenFlux`.
-/
def physicalRoleScaleIncidenceGreenPairing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (dirichlet normal : PhysicalRoleScaleCurrent H) : ℝ :=
  inner ℝ
      (physicalRoleScaleBoundaryOperator dirichlet .initial)
      (physicalRoleScaleBoundaryOperator normal .initial) +
    inner ℝ
      (physicalRoleScaleBoundaryOperator dirichlet .terminal)
      (physicalRoleScaleBoundaryOperator normal .terminal)

/-- Both endpoint rows reduce to twice the cross-role difference pairing. -/
theorem physicalRoleScaleIncidenceGreenPairing_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (dirichlet normal : PhysicalRoleScaleCurrent H) :
    physicalRoleScaleIncidenceGreenPairing dirichlet normal =
      2 * inner ℝ
        (dirichlet .scale - dirichlet .boundaryReturn)
        (normal .scale - normal .boundaryReturn) := by
  rw [physicalRoleScaleIncidenceGreenPairing,
    physicalRoleScaleBoundaryOperator_initial,
    physicalRoleScaleBoundaryOperator_terminal,
    physicalRoleScaleBoundaryOperator_initial,
    physicalRoleScaleBoundaryOperator_terminal]
  have hdirichlet :
      dirichlet .boundaryReturn - dirichlet .scale =
        -(dirichlet .scale - dirichlet .boundaryReturn) := by
    abel
  have hnormal :
      normal .boundaryReturn - normal .scale =
        -(normal .scale - normal .boundaryReturn) := by
    abel
  rw [hdirichlet, hnormal, inner_neg_neg]
  ring

/-- The physical Green boundary form on one canonical Euler carrier. -/
def carrierPhysicalRoleScaleIncidenceGreenPairing
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  physicalRoleScaleIncidenceGreenPairing
    (carrierPhysicalRoleDirichletCurrent carrier)
    (carrierPhysicalRoleNormalCurrent carrier)

/-- Expanded carrier normal form of the physical boundary pairing. -/
theorem carrierPhysicalRoleScaleIncidenceGreenPairing_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalRoleScaleIncidenceGreenPairing carrier =
      2 * inner ℝ
        ((carrierFoldScaleCollarBoundaryPort carrier).value -
          (carrierBoundaryReturnPort carrier).value)
        ((carrierFoldScaleCollarBoundaryPort carrier).normalFlux -
          (carrierBoundaryReturnPort carrier).normalFlux) := by
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing,
    physicalRoleScaleIncidenceGreenPairing_eq]
  rfl

/-! ## Exact comparison with the corrected coloured Green mismatch -/

/--
The explicit cross term which separates a boundary-of-differences pairing
from the difference of the two individual signed fluxes.  It is retained as
data rather than assumed to vanish.
-/
def carrierPhysicalRoleScaleCrossResidual
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  correctedBoundaryScaleFluxMismatch carrier -
    carrierPhysicalRoleScaleIncidenceGreenPairing carrier

/-- The corrected mismatch is physical boundary pairing plus the exact
cross-role residual. -/
theorem correctedBoundaryScaleFluxMismatch_eq_physicalPairing_add_residual
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    correctedBoundaryScaleFluxMismatch carrier =
      carrierPhysicalRoleScaleIncidenceGreenPairing carrier +
        carrierPhysicalRoleScaleCrossResidual carrier := by
  unfold carrierPhysicalRoleScaleCrossResidual
  ring

/-- At a native-Xi zero both value and normal traces of the return role close. -/
theorem carrierPhysicalBoundaryReturnCurrents_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleDirichletCurrent carrier .boundaryReturn = 0 ∧
      carrierPhysicalRoleNormalCurrent carrier .boundaryReturn = 0 := by
  simpa only [carrierPhysicalRoleDirichletCurrent_boundaryReturn,
    carrierPhysicalRoleNormalCurrent_boundaryReturn] using
      carrierBoundaryReturnPort_closed_of_nativeXiEEP_eq_zero carrier hzero

/--
At a native-Xi zero the physical incidence Green pairing is exactly the
corrected Euler scale/return mismatch.  This is the required commuting
boundary square; it uses only the already-proved closure of the return port.
-/
theorem carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleScaleIncidenceGreenPairing carrier =
      correctedBoundaryScaleFluxMismatch carrier := by
  obtain ⟨hvalue, hnormal⟩ :=
    carrierBoundaryReturnPort_closed_of_nativeXiEEP_eq_zero carrier hzero
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq,
    hvalue, hnormal, sub_zero, sub_zero]
  unfold correctedBoundaryScaleFluxMismatch signedGreenFlux
  rw [hvalue, hnormal]
  simp

/-- The explicit cross residual vanishes at a native-Xi zero. -/
theorem carrierPhysicalRoleScaleCrossResidual_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleScaleCrossResidual carrier = 0 := by
  unfold carrierPhysicalRoleScaleCrossResidual
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    carrier hzero]
  ring

/-- The physical pairing is the exact coloured Green boundary at a zero. -/
theorem carrierPhysicalRoleScaleIncidenceGreenPairing_eq_colouredGreen_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleScaleIncidenceGreenPairing carrier =
      roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary := by
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
    carrier hzero,
    correctedCarrier_colouredGreenBoundary_eq_mismatch]

/-! ## The exact finite Stokes completion interface -/

/--
The remaining constructive object.  `bulkEnergy` must be an actual finite
CAP Dirichlet/detail energy derived from the physical collared hierarchy;
`error` contains only the outer collar and cutoff tails.  Neither field may
depend on a zero-location or critical-line premise.
-/
structure CanonicalEulerPhysicalIncidenceStokesApproximation where
  bulkEnergy : ℝ → ℝ → ℕ → ℝ
  error : ℝ → ℝ → ℕ → ℝ
  bulk_nonnegative :
    ∀ sigma tau depth, 0 ≤ bulkEnergy sigma tau depth
  finite_stokes_identity :
    ∀ sigma tau depth,
      carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau) =
        bulkEnergy sigma tau depth + error sigma tau depth
  error_small_at_nativeXi_zero :
    ∀ sigma tau,
      nativeXiEEP sigma tau = 0 →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ depth : ℕ, |error sigma tau depth| < epsilon

/-- A physical incidence Stokes approximation supplies the previously
isolated finite coloured-Green approximation. -/
def CanonicalEulerPhysicalIncidenceStokesApproximation.toColouredGreen
    (approximation : CanonicalEulerPhysicalIncidenceStokesApproximation) :
    CanonicalEulerPositiveGreenApproximation where
  bulkEnergy := approximation.bulkEnergy
  error := fun sigma tau depth =>
    approximation.error sigma tau depth +
      carrierPhysicalRoleScaleCrossResidual
        (canonicalCarrier sigma tau)
  bulk_nonnegative := approximation.bulk_nonnegative
  finite_identity := by
    intro sigma tau depth
    rw [correctedCarrier_colouredGreenBoundary_eq_mismatch]
    rw [correctedBoundaryScaleFluxMismatch_eq_physicalPairing_add_residual]
    have hstokes := approximation.finite_stokes_identity sigma tau depth
    rw [hstokes]
    ring
  error_small_at_nativeXi_zero := by
    intro sigma tau hzero epsilon hepsilon
    obtain ⟨depth, hsmall⟩ :=
      approximation.error_small_at_nativeXi_zero
        sigma tau hzero epsilon hepsilon
    refine ⟨depth, ?_⟩
    rw [carrierPhysicalRoleScaleCrossResidual_eq_zero_of_nativeXiEEP_eq_zero
      (canonicalCarrier sigma tau) hzero, add_zero]
    exact hsmall

/--
The complete proved suffix: one independently constructed finite physical
incidence Stokes approximation implies Mathlib's `RiemannHypothesis`.
-/
theorem riemannHypothesis_of_physicalIncidenceStokes
    (approximation : CanonicalEulerPhysicalIncidenceStokesApproximation) :
    RiemannHypothesis :=
  riemannHypothesis_of_finitePhysicalColouredGreen
    approximation.toColouredGreen

end

end NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
end AnalyticEEP
end HatHull
end EEPRH
