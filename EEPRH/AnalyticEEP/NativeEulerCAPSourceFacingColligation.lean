import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedOrientationAudit
import EEPRH.AnalyticEEP.NativeEulerCAPStationaryOccurrenceHilbert
import EEPRH.AnalyticEEP.NativeXiHatOperator

/-!
# Source-facing augmented Euler--CAP colligation

The primitive occurrence carrier already supplies the positive part of a
finite colligation: legal Hat refinement is an isometry, its Hilbert adjoint
is the visible conditional expectation, and the orthogonal complement is an
incidence-derived detail channel.

The Fold tangent supplies a different part: an oriented boundary reservoir.
The exterior-facing convention has nonnegative Green flux on the
multiplicative Euler route and therefore cannot feed an amplifying visible
channel.  This file uses the source-facing orientation and gives an exact
feasibility theorem for the resulting augmented balance.

The construction is deliberately explicit.  It proves that the missing
quantity is the nonnegativity of one incidence-fixed radicand.  At a closed
Euler boundary that radicand is precisely the ordinary weighted Mellin energy
defect, so its nonnegativity on a nonzero state is equivalent to the centered
left-half-plane inequality.  Thus reversing the port repairs the sign of the
open-source calculation, but does not smuggle the zero-mode admission theorem
into the definition of the detail channel.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPSourceFacingColligation

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPStationaryOccurrenceHilbert
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## The fixed source-facing port and its exact residual energy -/

/-- The multiplicative Euler port, oriented toward the arithmetic source. -/
def canonicalEulerSourcePort
    (cutoff : ℕ) (point : SpectralPoint) :
    SignedBoundaryPort SpectralHatHilbert :=
  tangentSourceBoundaryPort
    (multiplicativeEulerBoundaryTangent cutoff
      (spectralPointComplex point))

/--
Energy left for a positive detail after the visible weighted Mellin output
and the source-facing signed Green flux have both been charged.
-/
def sourceFacingDetailRadicand
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : ℝ :=
  weightedMellinEnergyDefect point state -
    signedGreenFlux (canonicalEulerSourcePort cutoff point)

/--
The source-facing multiplicative port is a pure incoming reservoir.  Its
incoming wave is twice the finite Euler boundary mode and its outgoing wave
vanishes.  This is a consequence of the primitive collar-to-boundary
incidence orientation, not an energy completion chosen after the fact.
-/
theorem canonicalEulerSourcePort_waves
    (cutoff : ℕ) (point : SpectralPoint) :
    (canonicalEulerSourcePort cutoff point).incoming =
        2 • traceMode
          (junctionBoundarySource cutoff (spectralPointComplex point)) ∧
      (canonicalEulerSourcePort cutoff point).outgoing = 0 := by
  obtain ⟨hvalue, hnormal⟩ :=
    tangentOuterBoundaryPort_multiplicative_traces cutoff
      (spectralPointComplex point)
  constructor
  · simp [canonicalEulerSourcePort, tangentSourceBoundaryPort,
      SignedBoundaryPort.incoming, SignedBoundaryPort.reverse,
      hvalue, hnormal, two_smul]
  · simp [canonicalEulerSourcePort, tangentSourceBoundaryPort,
      SignedBoundaryPort.outgoing, SignedBoundaryPort.reverse,
      hvalue, hnormal]

/-- The source reservoir contributes exactly twice the boundary norm-square. -/
theorem signedGreenFlux_canonicalEulerSourcePort
    (cutoff : ℕ) (point : SpectralPoint) :
    signedGreenFlux (canonicalEulerSourcePort cutoff point) =
      -2 * ‖traceMode
        (junctionBoundarySource cutoff (spectralPointComplex point))‖ ^ 2 := by
  obtain ⟨hvalue, hnormal⟩ :=
    tangentOuterBoundaryPort_multiplicative_traces cutoff
      (spectralPointComplex point)
  simp [canonicalEulerSourcePort, tangentSourceBoundaryPort,
    SignedBoundaryPort.reverse, signedGreenFlux,
    hvalue, hnormal, real_inner_self_eq_norm_sq]

/--
Expanded source-facing residual: parent energy plus the genuine incoming
Euler-boundary reservoir, minus the weighted visible energy.
-/
theorem sourceFacingDetailRadicand_eq
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    sourceFacingDetailRadicand cutoff point state =
      ‖state‖ ^ 2 +
          2 * ‖traceMode
            (junctionBoundarySource cutoff
              (spectralPointComplex point))‖ ^ 2 -
        ‖spectralForwardHierarchyTransfer point state‖ ^ 2 := by
  rw [sourceFacingDetailRadicand,
    signedGreenFlux_canonicalEulerSourcePort]
  unfold weightedMellinEnergyDefect
  ring

/-- A canonical radial detail state of any prescribed nonnegative energy. -/
def radialSpectralDetail (energy : ℝ) : SpectralHatHilbert :=
  (Real.sqrt energy / ‖xiOperatorTestState‖) •
    xiOperatorTestState

/-- The radial detail has exactly the requested nonnegative energy. -/
theorem norm_radialSpectralDetail_sq
    {energy : ℝ} (henergy : 0 ≤ energy) :
    ‖radialSpectralDetail energy‖ ^ 2 = energy := by
  have hnormPos : 0 < ‖xiOperatorTestState‖ :=
    norm_pos_iff.mpr xiOperatorTestState_ne_zero
  have hscaleNonneg :
      0 ≤ Real.sqrt energy / ‖xiOperatorTestState‖ :=
    div_nonneg (Real.sqrt_nonneg _) hnormPos.le
  rw [radialSpectralDetail, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hscaleNonneg]
  change
    ((Real.sqrt energy / ‖xiOperatorTestState‖) *
      ‖xiOperatorTestState‖) ^ 2 = energy
  rw [div_mul_cancel₀ _ (ne_of_gt hnormPos)]
  exact Real.sq_sqrt henergy

/-- Existence of a positive detail for the fixed source-facing port. -/
def HasCanonicalEulerCAPSourceColligation
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : Prop :=
  ∃ detail : SpectralHatHilbert,
    HasAugmentedLosslessBalance
      state
      (spectralForwardHierarchyTransfer point state)
      detail
      (canonicalEulerSourcePort cutoff point)

/--
Exact feasibility classification.  No half-plane premise occurs: the
colligation exists exactly when its incidence-fixed residual energy is
nonnegative.
-/
theorem sourceColligation_iff_radicand_nonnegative
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    HasCanonicalEulerCAPSourceColligation cutoff point state ↔
      0 ≤ sourceFacingDetailRadicand cutoff point state := by
  constructor
  · rintro ⟨detail, hbalance⟩
    have hgreen :=
      (hasAugmentedLosslessBalance_iff_signedGreen
        state (spectralForwardHierarchyTransfer point state)
        detail (canonicalEulerSourcePort cutoff point)).mp hbalance
    have hdetail : 0 ≤ ‖detail‖ ^ 2 := sq_nonneg _
    unfold sourceFacingDetailRadicand weightedMellinEnergyDefect
    unfold weightedMellinEnergyDefect at hgreen
    linarith
  · intro hradicand
    let detail :=
      radialSpectralDetail
        (sourceFacingDetailRadicand cutoff point state)
    refine ⟨detail, ?_⟩
    apply
      (hasAugmentedLosslessBalance_iff_signedGreen
        state (spectralForwardHierarchyTransfer point state)
        detail (canonicalEulerSourcePort cutoff point)).mpr
    have hdetail :
        ‖detail‖ ^ 2 =
          sourceFacingDetailRadicand cutoff point state := by
      exact norm_radialSpectralDetail_sq hradicand
    rw [hdetail]
    unfold sourceFacingDetailRadicand weightedMellinEnergyDefect
    ring

/-! ## Closure and the exact zero-mode boundary -/

/-- A finite Euler zero closes the source-facing port as well. -/
theorem canonicalEulerSourcePort_closed_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    (canonicalEulerSourcePort cutoff point).value = 0 ∧
      (canonicalEulerSourcePort cutoff point).normalFlux = 0 := by
  obtain ⟨hvalue, hflux⟩ :=
    canonicalPort_closed_of_boundary_zero hzero
  constructor
  · simpa [canonicalEulerSourcePort, tangentSourceBoundaryPort,
      SignedBoundaryPort.reverse] using hvalue
  · simp [canonicalEulerSourcePort, tangentSourceBoundaryPort,
      SignedBoundaryPort.reverse, hflux]

/-- At a closed Euler boundary the source reservoir contributes zero flux. -/
theorem sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    sourceFacingDetailRadicand cutoff point state =
      weightedMellinEnergyDefect point state := by
  obtain ⟨hvalue, hflux⟩ :=
    canonicalEulerSourcePort_closed_of_boundary_zero hzero
  simp [sourceFacingDetailRadicand, signedGreenFlux,
    hvalue, hflux]

/--
For a nonzero mode at a closed Euler boundary, source-facing colligation
existence is exactly the centered left-half-plane statement.
-/
theorem sourceColligation_iff_leftHalfPlane_of_boundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    HasCanonicalEulerCAPSourceColligation cutoff point state ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  rw [sourceColligation_iff_radicand_nonnegative,
    sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
      state hzero]
  constructor
  · intro hdefect
    apply
      (norm_spectralForwardHierarchyTransfer_le_iff
        point hstate).mp
    unfold weightedMellinEnergyDefect at hdefect
    have hinput : 0 ≤ ‖state‖ := norm_nonneg _
    have hvisible :
        0 ≤ ‖spectralForwardHierarchyTransfer point state‖ :=
      norm_nonneg _
    nlinarith
  · intro hpoint
    have hnorm :
        ‖spectralForwardHierarchyTransfer point state‖ ≤
          ‖state‖ :=
      (norm_spectralForwardHierarchyTransfer_le_iff
        point hstate).mpr hpoint
    unfold weightedMellinEnergyDefect
    have hinput : 0 ≤ ‖state‖ := norm_nonneg _
    have hvisible :
        0 ≤ ‖spectralForwardHierarchyTransfer point state‖ :=
      norm_nonneg _
    nlinarith

/-! ## The positive occurrence detail remains genuinely incidence-derived -/

/--
The finite Hat occurrence carrier supplies a positive detail independently of
the source-facing feasibility calculation.  This restates the exact
Pythagorean block that the final arithmetic intertwining must use.
-/
theorem primitiveOccurrence_visible_detail_ledger
    (depth : ℕ)
    (occurrences : StationaryOccurrenceCAPHilbert depth) :
    ‖occurrences‖ ^ 2 =
      ‖stationaryOccurrenceVisibleProjection depth occurrences‖ ^ 2 +
      ‖stationaryOccurrenceDetail depth occurrences‖ ^ 2 :=
  stationaryOccurrence_energy depth occurrences

end

end NativeEulerCAPSourceFacingColligation
end AnalyticEEP
end HatHull
end EEPRH
