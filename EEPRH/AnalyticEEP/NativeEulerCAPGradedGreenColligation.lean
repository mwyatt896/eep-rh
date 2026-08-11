import EEPRH.AnalyticEEP.NativeEulerCAPGradedScaleConnection
import EEPRH.AnalyticEEP.NativeEulerCAPScaleCollarGreenFactorization
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedInterRoleCandidate
import EEPRH.AnalyticEEP.NativeEulerMellinCrossCarrierFactorization

/-!
# The graded Euler--CAP Green colligation

The graded scale connection fixes the arithmetic degree of both native Fold
products.  This file adds the canonical signed Green completion of its
degree-two collar.

For a hierarchy multiplier `m`, the visible collar is `m² W ψ`, the signed
detail is `(1-m²) W ψ`, and the Green port pairs those two states.  The
resulting one-cell colligation is lossless on the whole real parameter line;
no positivity, zero, critical-line, or RH premise is used.

The arithmetic exterior port is constructed independently from the primitive
Euler Fold tangent.  The final section proves the exact gluing boundary:
on a nonzero state whose Euler boundary is closed, equality of the two signed
fluxes is equivalent to the centered exponent.  Thus the graded connection
and signed reservoir are complete, while deriving their arithmetic gluing
from more primitive incidence remains a separate RH-strength theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPGradedGreenColligation

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPScaleCollarGreenFactorization
open NativeEulerCAPSourceFacingColligation
open NativeEulerMellinCrossCarrierFactorization
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The canonical degree-two signed reservoir -/

/-- The native hierarchy coefficient on the degree-two collar. -/
def gradedCollarMultiplier (multiplier : ℝ) : ℝ :=
  multiplier ^ 2

/-- The visible degree-two occurrence current. -/
def gradedGreenVisible
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    DegreeTwoHatOccurrenceHilbert :=
  scaledDegreeTwoOccurrenceTransport multiplier state

/-- The canonical signed detail current of the degree-two scale collar.
It is constructed from the graded occurrence lift before any zero is
mentioned; it is not a square root of a desired norm deficit. -/
def gradedGreenDetail
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    DegreeTwoHatOccurrenceHilbert :=
  scalarScaleCollarDetail (gradedCollarMultiplier multiplier)
    (degreeTwoOccurrenceW state)

/-- The oriented Green port of the graded degree-two collar. -/
def gradedGreenPort
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    SignedBoundaryPort DegreeTwoHatOccurrenceHilbert :=
  scalarScaleCollarPort (gradedCollarMultiplier multiplier)
    (degreeTwoOccurrenceW state)

@[simp]
theorem gradedGreenVisible_eq_scalarVisible
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    gradedGreenVisible multiplier state =
      scalarScaleCollarVisible (gradedCollarMultiplier multiplier)
        (degreeTwoOccurrenceW state) := by
  rfl

@[simp]
theorem gradedGreenPort_value
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    (gradedGreenPort multiplier state).value =
      gradedGreenVisible multiplier state := by
  rfl

@[simp]
theorem gradedGreenPort_normalFlux
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    (gradedGreenPort multiplier state).normalFlux =
      gradedGreenDetail multiplier state := by
  rfl

/-- Exact positive norm of the incidence-derived signed detail. -/
theorem norm_gradedGreenDetail_sq
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    ‖gradedGreenDetail multiplier state‖ ^ 2 =
      (1 - multiplier ^ 2) ^ 2 * ‖state‖ ^ 2 := by
  unfold gradedGreenDetail gradedCollarMultiplier
  rw [scalarScaleCollarDetail, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, degreeTwoOccurrenceW_norm]

/-- Exact signed flux carried by the graded scale collar. -/
theorem signedGreenFlux_gradedGreenPort
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    signedGreenFlux (gradedGreenPort multiplier state) =
      2 * multiplier ^ 2 * (1 - multiplier ^ 2) * ‖state‖ ^ 2 := by
  unfold gradedGreenPort gradedCollarMultiplier
  rw [signedGreenFlux_scalarScaleCollarPort,
    degreeTwoOccurrenceW_norm]

/-! ## The one-cell lossless colligation -/

/-- The all-plane finite Green identity for the graded collar. -/
theorem gradedGreen_oneCellIdentity
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    ‖state‖ ^ 2 - ‖gradedGreenVisible multiplier state‖ ^ 2 =
      ‖gradedGreenDetail multiplier state‖ ^ 2 +
        signedGreenFlux (gradedGreenPort multiplier state) := by
  simpa only [gradedGreenVisible_eq_scalarVisible,
    gradedGreenDetail, gradedGreenPort,
    degreeTwoOccurrenceW_norm] using
      scalarScaleCollarGreenIdentity
        (gradedCollarMultiplier multiplier)
        (degreeTwoOccurrenceW state)

/-- Wave-polarized form of the same one-cell identity. -/
theorem gradedGreen_augmentedLosslessBalance
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    HasAugmentedLosslessBalance
      (degreeTwoOccurrenceW state)
      (gradedGreenVisible multiplier state)
      (gradedGreenDetail multiplier state)
      (gradedGreenPort multiplier state) := by
  apply (hasAugmentedLosslessBalance_iff_signedGreen
    (degreeTwoOccurrenceW state)
    (gradedGreenVisible multiplier state)
    (gradedGreenDetail multiplier state)
    (gradedGreenPort multiplier state)).2
  simpa only [degreeTwoOccurrenceW_norm] using
    gradedGreen_oneCellIdentity multiplier state

/-- On a nonzero state, the signed detail closes exactly when the squared
degree-two scale coefficient is one. -/
theorem gradedGreenDetail_eq_zero_iff_multiplier_sq_one
    (multiplier : ℝ) {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0) :
    gradedGreenDetail multiplier state = 0 ↔ multiplier ^ 2 = 1 := by
  unfold gradedGreenDetail gradedCollarMultiplier
  rw [scalarScaleCollarDetail_eq_zero_iff]
  have hW : degreeTwoOccurrenceW state ≠ 0 := by
    intro hzero
    apply hstate
    exact degreeTwoOccurrenceW.injective hzero
  simp [hW]

/-- For the positive hierarchy multiplier, closing the graded detail is
exactly centeredness. -/
theorem hierarchyGradedGreenDetail_eq_zero_iff_centered
    (point : SpectralPoint) {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0) :
    gradedGreenDetail (hierarchyMultiplier point) state = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [gradedGreenDetail_eq_zero_iff_multiplier_sq_one
    (hierarchyMultiplier point) hstate]
  have hpos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  constructor
  · intro hsquare
    have hone : hierarchyMultiplier point = 1 := by
      nlinarith
    exact (hierarchyMultiplier_eq_one_iff_centered point).mp hone
  · intro hcenter
    have hone : hierarchyMultiplier point = 1 :=
      (hierarchyMultiplier_eq_one_iff_centered point).2 hcenter
    rw [hone]
    norm_num

/-! ## Arithmetic exterior gluing and its exact boundary -/

/-- Equality of the independently constructed arithmetic Euler boundary
flux and the graded scale-collar flux.  This is the precise cross-carrier
gluing statement; neither side is defined from the other. -/
def GradedArithmeticCAPFluxMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert) : Prop :=
  signedGreenFlux
      (gradedGreenPort (hierarchyMultiplier point) state) =
    signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- A closed arithmetic Euler boundary has zero source-facing signed flux. -/
theorem canonicalEulerSourceFlux_eq_zero_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
  obtain ⟨hvalue, hnormal⟩ :=
    canonicalEulerSourcePort_closed_of_boundary_zero hzero
  simp [signedGreenFlux, hvalue, hnormal]

/-- On a nonzero state with closed arithmetic boundary, a proved flux match
forces the centered exponent. -/
theorem centered_of_gradedArithmeticCAPFluxMatch_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hmatch : GradedArithmeticCAPFluxMatch cutoff point state) :
    point.1 = (1 / 2 : ℝ) := by
  have hsource :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 :=
    canonicalEulerSourceFlux_eq_zero_of_boundary_zero hzero
  unfold GradedArithmeticCAPFluxMatch at hmatch
  rw [hsource] at hmatch
  rw [signedGreenFlux_gradedGreenPort] at hmatch
  have hmultiplier : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hproduct :
      (2 * hierarchyMultiplier point ^ 2 * ‖state‖ ^ 2) *
          (1 - hierarchyMultiplier point ^ 2) = 0 := by
    calc
      (2 * hierarchyMultiplier point ^ 2 * ‖state‖ ^ 2) *
          (1 - hierarchyMultiplier point ^ 2) =
          2 * hierarchyMultiplier point ^ 2 *
            (1 - hierarchyMultiplier point ^ 2) * ‖state‖ ^ 2 := by ring
      _ = 0 := hmatch
  have hprefix :
      2 * hierarchyMultiplier point ^ 2 * ‖state‖ ^ 2 ≠ 0 := by
    positivity
  have hfactor : 1 - hierarchyMultiplier point ^ 2 = 0 :=
    (mul_eq_zero.mp hproduct).resolve_left hprefix
  have hsquare : hierarchyMultiplier point ^ 2 = 1 := by
    linarith
  have hone : hierarchyMultiplier point = 1 := by
    nlinarith
  exact (hierarchyMultiplier_eq_one_iff_centered point).mp hone

/-- Conversely, centeredness makes both independently constructed fluxes
zero at a closed arithmetic boundary. -/
theorem gradedArithmeticCAPFluxMatch_of_centered_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (state : DegreeTwoHatParentHilbert)
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    GradedArithmeticCAPFluxMatch cutoff point state := by
  have hone : hierarchyMultiplier point = 1 :=
    (hierarchyMultiplier_eq_one_iff_centered point).2 hcenter
  unfold GradedArithmeticCAPFluxMatch
  rw [canonicalEulerSourceFlux_eq_zero_of_boundary_zero hzero,
    signedGreenFlux_gradedGreenPort, hone]
  norm_num

/-- Exact verification boundary: for a nonzero state at a closed arithmetic
Euler port, graded/arithmetic Green gluing is equivalent to the critical-line
equation. -/
theorem gradedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    GradedArithmeticCAPFluxMatch cutoff point state ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · exact centered_of_gradedArithmeticCAPFluxMatch_of_boundary_zero
      hstate hzero
  · intro hcenter
    exact gradedArithmeticCAPFluxMatch_of_centered_boundary_zero
      state hcenter hzero

/-! ## Audit of the already-constructed source occurrence reservoir -/

/-- The raw authenticated five-role source occurrence detail cannot be the
graded Green reservoir in general: if it has positive variance, then even at
a centered closed boundary it overcounts the lossless ledger. -/
theorem rawFiveRoleSourceReservoir_rejected_at_center
    {cutoff : ℕ} {point : SpectralPoint} {depth : ℕ}
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hvariance :
      0 < authenticatedFiveRoleSourceVariance
        (finiteEulerAuthenticatedSourceCells cutoff point depth)) :
    ¬ AuthenticatedSourceGreenEnergyMatch cutoff point depth :=
  not_match_of_centered_boundary_zero_of_variance_pos
    hcenter hzero hvariance

end

end NativeEulerCAPGradedGreenColligation
end AnalyticEEP
end HatHull
end EEPRH
