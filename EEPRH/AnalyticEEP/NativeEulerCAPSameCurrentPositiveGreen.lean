import EEPRH.AnalyticEEP.NativeEulerCAPAnalyticCompletion
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedThetaRouter
import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveBalancedGreenRouting
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# The same-current positive Euler--theta--CAP Green bridge

This file places the authenticated arithmetic theta router, its positive CAP
occurrence realization, and its analytic Xi boundary in one dependency-safe
construction.

The router is first serialized on the genuine five-role, twenty-two-
occurrence Hilbert carrier.  Conditional expectation and orthogonal
projection then give a positive Pythagorean ledger for that *same* finite
current.  Separately, the router's exterior phase is realized as a signed
Hilbert boundary port and identified with the already-proved theta/Xi seam.

No zero location, half-plane condition, passivity premise, positive-part
operation, or square root of a desired norm defect occurs in these
definitions.  The final section exposes the one remaining comparison: the
positive visible projection of the routed current must be identified with
the parameter-weighted Mellin transfer.  That statement is kept as an exact
residual rather than inserted into a constructor.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPSameCurrentPositiveGreen

open scoped RealInnerProductSpace
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAnalyticCompletion
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPPrimitiveBalancedGreenRouting
open NativeEulerCAPSourceFacingColligation
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeRiemannReduction
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane
open NativeXiHatOperator
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## Positive serialization of the authenticated theta router -/

/-- Regard one phase-valued router coefficient as a scalar CAP coefficient. -/
def thetaRouterCAPCoefficient (value : PhaseScalar) :
    AP.XiCoeff PhaseScalar :=
  phaseCAPCoefficient value

/-- The five arithmetic roles and the five authenticated scale ports have the
same published order, but are intentionally distinct aliases in the source
modules.  Keep the conversion explicit at their interface. -/
def eulerCellKindToCrossRoleScalePort
    (kind : EulerCAPCellKind) : CrossRoleScalePort :=
  ⟨kind.val, kind.isLt⟩

/-- The actual authenticated router on the five-by-twenty-two occurrence
carrier.  Occurrence labels are retained; none are summed or forgotten here. -/
def authenticatedThetaCAPRouterOccurrencePorts
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    AuthenticatedEulerRoleOccurrencePorts :=
  fun kind occurrence =>
    thetaRouterCAPCoefficient
      (authenticatedThetaCAPRouter cutoff point level
        (eulerCellKindToCrossRoleScalePort kind, occurrence))

/-- Positive Hilbert serialization of that same routed occurrence current. -/
def authenticatedThetaCAPRouterOccurrenceState
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedEulerOccurrenceHilbertState
    (authenticatedThetaCAPRouterOccurrencePorts cutoff point level)

/-- Canonical visible/coarse current obtained by authenticated conditional
expectation. -/
def authenticatedThetaCAPRouterVisibleState
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    AuthenticatedEulerParentHilbert :=
  authenticatedOccurrenceP
    (authenticatedThetaCAPRouterOccurrenceState cutoff point level)

/-- Genuine orthogonal occurrence detail of the same routed current. -/
def authenticatedThetaCAPRouterDetailState
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceDetail
    (authenticatedThetaCAPRouterOccurrenceState cutoff point level)

/-- The visible and detail channels reconstruct the router occurrence state. -/
theorem authenticatedThetaCAPRouter_visible_add_detail
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    authenticatedOccurrenceW
          (authenticatedThetaCAPRouterVisibleState cutoff point level) +
        authenticatedThetaCAPRouterDetailState cutoff point level =
      authenticatedThetaCAPRouterOccurrenceState cutoff point level := by
  exact authenticatedOccurrence_visible_add_detail _

/-- The two channels of the actual router are orthogonal. -/
theorem authenticatedThetaCAPRouter_visible_orthogonal_detail
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    inner ℝ
        (authenticatedOccurrenceW
          (authenticatedThetaCAPRouterVisibleState cutoff point level))
        (authenticatedThetaCAPRouterDetailState cutoff point level) = 0 := by
  exact authenticatedOccurrence_visible_orthogonal_detail _

/-- Exact positive Pythagorean ledger for the same authenticated router
current.  This is derived from conditional expectation, not from a requested
spectral norm defect. -/
theorem authenticatedThetaCAPRouter_positiveLedger
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ‖authenticatedThetaCAPRouterOccurrenceState cutoff point level‖ ^ 2 =
      ‖authenticatedThetaCAPRouterVisibleState cutoff point level‖ ^ 2 +
        ‖authenticatedThetaCAPRouterDetailState cutoff point level‖ ^ 2 := by
  have hledger := authenticatedOccurrence_energy
    (authenticatedThetaCAPRouterOccurrenceState cutoff point level)
  simpa [authenticatedThetaCAPRouterVisibleState,
    authenticatedThetaCAPRouterDetailState,
    authenticatedOccurrenceVisibleProjection,
    authenticatedOccurrenceWCLM] using hledger

/-! ## Exterior boundary of the same router -/

/-- The router's exterior arithmetic seam realized in the spectral Hat
Hilbert carrier. -/
def authenticatedThetaCAPRouterExteriorMode
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    SpectralHatHilbert :=
  traceMode (thetaCAPExteriorEulerBoundary cutoff point level)

/-- The router's internal collar potential in the same spectral carrier. -/
def authenticatedThetaCAPRouterCollarMode
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    SpectralHatHilbert :=
  traceMode (thetaCAPCollarPotential cutoff point level)

/-- Boundary port extracted from the two authenticated traces of the router. -/
def authenticatedThetaCAPRouterBoundaryPort
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    SignedBoundaryPort SpectralHatHilbert where
  value := authenticatedThetaCAPRouterExteriorMode cutoff point level
  normalFlux := authenticatedThetaCAPRouterCollarMode cutoff point level

/-- A closed finite Euler boundary closes the exterior value of the router
port.  The internal collar trace is deliberately retained. -/
theorem authenticatedThetaCAPRouterBoundaryPort_value_eq_zero
    {cutoff : ℕ} {point : SpectralPoint} (level : ℤ)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    (authenticatedThetaCAPRouterBoundaryPort
        cutoff point level).value = 0 := by
  unfold authenticatedThetaCAPRouterBoundaryPort
    authenticatedThetaCAPRouterExteriorMode
  rw [thetaCAPExteriorEulerBoundary_eq_zero_of_boundary_zero level hzero]
  rw [traceMode, NativeXiHatOperator.spectralHatMultiplicationOperator_zero]
  rfl

/-- Hence a closed exterior value contributes zero signed Green pairing even
when the internal collar mode remains nonzero. -/
theorem signedGreenFlux_authenticatedThetaCAPRouterBoundaryPort_eq_zero
    {cutoff : ℕ} {point : SpectralPoint} (level : ℤ)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    signedGreenFlux
      (authenticatedThetaCAPRouterBoundaryPort cutoff point level) = 0 := by
  rw [signedGreenFlux]
  rw [authenticatedThetaCAPRouterBoundaryPort_value_eq_zero level hzero]
  simp

/-! ## The exact remaining same-current comparison -/

/-- The norm residual between the concrete router's visible parent current
and the intended parameter-weighted Mellin output.  Both sides are already
constructed; this definition does not alter either carrier. -/
def routerMellinVisibleNormResidual
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (mode : SpectralHatHilbert) : ℝ :=
  ‖authenticatedThetaCAPRouterVisibleState cutoff point level‖ ^ 2 -
    ‖spectralForwardHierarchyTransfer point mode‖ ^ 2

/-- The completed positive same-current theorem required for passivity.  It
states that, after the authenticated finite interfaces telescope and their
analytic tails vanish, the remaining energy defect is the positive router
detail plus the independently constructed Xi boundary pairing. -/
def HasCompletedSameCurrentPositiveGreenIdentity
    (sigma tau : ℝ) : Prop :=
  ∃ (detail : SpectralHatHilbert) (normal : SpectralHatHilbert),
    ‖pairedMellinHatMode sigma tau‖ ^ 2 -
        ‖spectralForwardHierarchyTransfer (sigma, tau)
          (pairedMellinHatMode sigma tau)‖ ^ 2 =
      ‖detail‖ ^ 2 +
        2 * inner ℝ normal
          (traceMode (intrinsicCAPOuterBoundary sigma tau))

/-- Any dependency-safe completed same-current identity gives forward
passivity at a native Xi zero. -/
theorem zeroModePassivity_of_completedSameCurrentPositiveGreenIdentity
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hgreen : HasCompletedSameCurrentPositiveGreenIdentity sigma tau) :
    ‖spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau)‖ ≤
      ‖pairedMellinHatMode sigma tau‖ := by
  rcases hgreen with ⟨detail, normal, hledger⟩
  have hboundary : intrinsicCAPOuterBoundary sigma tau = 0 := by
    rw [intrinsicCAPOuterBoundary_eq_nativeXiEEP, hzero]
  rw [hboundary] at hledger
  simp only [traceMode,
    NativeXiHatOperator.spectralHatMultiplicationOperator_zero,
    zero_apply, inner_zero_right, mul_zero, add_zero]
      at hledger
  have hdetail : 0 ≤ ‖detail‖ ^ 2 := sq_nonneg _
  have hinput : 0 ≤ ‖pairedMellinHatMode sigma tau‖ := norm_nonneg _
  have hvisible :
      0 ≤ ‖spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau)‖ := norm_nonneg _
  nlinarith

/-- Diagnostic converse at a closed Xi boundary.  Given passivity already,
one can manufacture a radial detail from the nonnegative norm defect.  This
is useful for classifying the proposition, but it is deliberately *not* the
incidence-derived construction sought by the project: `radialSpectralDetail`
contains a square root of the desired defect. -/
theorem completedSameCurrentPositiveGreenIdentity_of_zeroModePassivity
    {sigma tau : ℝ}
    (_hzero : nativeXiEEP sigma tau = 0)
    (hpassive :
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (pairedMellinHatMode sigma tau)‖ ≤
        ‖pairedMellinHatMode sigma tau‖) :
    HasCompletedSameCurrentPositiveGreenIdentity sigma tau := by
  let energy : ℝ :=
    ‖pairedMellinHatMode sigma tau‖ ^ 2 -
      ‖spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau)‖ ^ 2
  have hinput : 0 ≤ ‖pairedMellinHatMode sigma tau‖ := norm_nonneg _
  have houtput :
      0 ≤ ‖spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau)‖ := norm_nonneg _
  have henergy : 0 ≤ energy := by
    apply sub_nonneg.mpr
    exact (sq_le_sq₀ houtput hinput).2 hpassive
  refine ⟨radialSpectralDetail energy, 0, ?_⟩
  have hdetail : ‖radialSpectralDetail energy‖ ^ 2 = energy :=
    norm_radialSpectralDetail_sq henergy
  rw [hdetail]
  simp [energy]

/-! ## Closed global reduction and the exact proof boundary -/

/-- Every native Xi zero has the completed positive identity for the same
Euler--theta--CAP current.  This is the exact global theorem that a completed
finite-cell construction must inhabit; it is not placed in a structure field
or declared as an axiom. -/
def EveryNativeXiZeroHasCompletedSameCurrentPositiveGreenIdentity : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      HasCompletedSameCurrentPositiveGreenIdentity sigma tau

/-- The completed same-current Green identity supplies the already-isolated
concrete Mellin-mode selection statement. -/
theorem nativeXiMellinModeSelection_of_everyCompletedSameCurrentPositiveGreen
    (hgreen :
      EveryNativeXiZeroHasCompletedSameCurrentPositiveGreenIdentity) :
    NativeXiMellinModeSelection := by
  intro sigma tau hzero
  exact
    zeroModePassivity_of_completedSameCurrentPositiveGreenIdentity
      hzero (hgreen sigma tau hzero)

/-- Exact diagnostic classification: universal completed same-current Green
admission over native Xi zeros is equivalent to the already-isolated
Mellin-mode selection law.  The reverse direction uses the manufactured
radial detail above, so it must not be read as a primitive Hat/CAP proof. -/
theorem everyCompletedSameCurrentPositiveGreen_iff_nativeXiMellinModeSelection :
    EveryNativeXiZeroHasCompletedSameCurrentPositiveGreenIdentity ↔
      NativeXiMellinModeSelection := by
  constructor
  · exact
      nativeXiMellinModeSelection_of_everyCompletedSameCurrentPositiveGreen
  · intro hselection sigma tau hzero
    exact
      completedSameCurrentPositiveGreenIdentity_of_zeroModePassivity
        hzero (hselection sigma tau hzero)

/-- Consequently, an independently derived completed identity for every
native zero closes the existing formal reduction to Mathlib's exact RH
proposition.  This theorem is a reduction: its only project-specific premise
is displayed explicitly as `hgreen`. -/
theorem riemannHypothesis_of_everyCompletedSameCurrentPositiveGreen
    (hgreen :
      EveryNativeXiZeroHasCompletedSameCurrentPositiveGreenIdentity) :
    RiemannHypothesis :=
  NativeRiemannReduction.riemannHypothesis_of_nativeXiMellinModeSelection
    (nativeXiMellinModeSelection_of_everyCompletedSameCurrentPositiveGreen
      hgreen)

end

end NativeEulerCAPSameCurrentPositiveGreen
end AnalyticEEP
end HatHull
end EEPRH
