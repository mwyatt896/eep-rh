import EEPRH.AnalyticEEP.NativeEulerCAPFoldTangent
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# The augmented signed Green identity of the Euler--CAP Fold junction

The nonlinear Euler--CAP junction has already been differentiated in
`NativeEulerCAPFoldTangent`.  This file constructs the boundary trace of that
tangent current directly from the oriented collar-to-boundary incidence.

For a tangent variation `v`, the two exterior traces are

* the boundary value `Γ₀ v = v.boundary`; and
* the outward normal flux `Γ₁ v = v.boundary - v.collar`.

The second expression is the signed incidence of the oriented edge
`collar → boundary`; it is not chosen from an energy deficit.  Passing to
incoming and outgoing boundary waves gives the exact polarization identity

`E(out) - E(in) = 2 ⟪Γ₀ v, Γ₁ v⟫`.

Consequently a conservative augmented scattering balance is equivalent to
the signed Green identity.  Reversing the orientation negates the normal
flux, and hence internal boundary terms cancel in glued CAP cells.  All
statements are parameter-free Hilbert identities or consequences of the
authenticated Fold tangent and CAP normalization.  No Xi zero, critical-line
condition, positive residual, or RH statement is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAugmentedSignedGreen

open scoped BigOperators RealInnerProductSpace
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeCriticalStripDependency
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## The oriented CAP boundary trace -/

/-- Read a tangent variation as the five native Euler--CAP roles. -/
def variationAt
    (variation : EulerCAPJunctionVariation) :
    EulerCAPCellKind → PhaseScalar :=
  ![
    variation.prime,
    variation.archimedean,
    variation.pole,
    variation.collar,
    variation.boundary
  ]

/--
The signed incidence row of the unique exterior role edge
`collar → boundary`.
-/
def outerCollarBoundaryIncidence : EulerCAPCellKind → ℝ :=
  ![0, 0, 0, -1, 1]

/-- Dirichlet trace at the exterior CAP cell. -/
def outerCAPBoundaryValue
    (variation : EulerCAPJunctionVariation) : PhaseScalar :=
  variation.boundary

/--
Neumann trace obtained by applying the oriented collar-to-boundary incidence
row to the five role amplitudes.
-/
def outerCAPNormalFlux
    (variation : EulerCAPJunctionVariation) : PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    phaseRealScale (outerCollarBoundaryIncidence kind) * variationAt variation kind

/-- The incidence definition is exactly boundary minus collar. -/
theorem outerCAPNormalFlux_eq
    (variation : EulerCAPJunctionVariation) :
    outerCAPNormalFlux variation =
      variation.boundary - variation.collar := by
  have hminus : phaseMk (-1) 0 = -(1 : PhaseScalar) := by
    simpa using (phaseMk_neg 1 0).symm
  simp [outerCAPNormalFlux, outerCollarBoundaryIncidence,
    variationAt, phaseRealScale, Fin.sum_univ_succ, hminus,
    sub_eq_add_neg]
  abel

/-- Spectral realization of one native phase trace. -/
def traceMode (value : PhaseScalar) : SpectralHatHilbert :=
  spectralHatMultiplicationOperator value xiOperatorTestState

/-- Boundary-value mode of a tangent current. -/
def outerCAPBoundaryValueMode
    (variation : EulerCAPJunctionVariation) : SpectralHatHilbert :=
  traceMode (outerCAPBoundaryValue variation)

/-- Incidence-derived normal-flux mode of a tangent current. -/
def outerCAPNormalFluxMode
    (variation : EulerCAPJunctionVariation) : SpectralHatHilbert :=
  traceMode (outerCAPNormalFlux variation)

/-! ## Signed boundary ports and their wave polarization -/

/-- A boundary value paired with its oriented outward normal flux. -/
structure SignedBoundaryPort (H : Type*) where
  value : H
  normalFlux : H

/-- Incoming boundary wave.  No square-root normalization is needed. -/
def SignedBoundaryPort.incoming
    {H : Type*} [Sub H]
    (port : SignedBoundaryPort H) : H :=
  port.value - port.normalFlux

/-- Outgoing boundary wave. -/
def SignedBoundaryPort.outgoing
    {H : Type*} [Add H]
    (port : SignedBoundaryPort H) : H :=
  port.value + port.normalFlux

/-- Reverse the boundary orientation while retaining its boundary value. -/
def SignedBoundaryPort.reverse
    {H : Type*} [Neg H]
    (port : SignedBoundaryPort H) : SignedBoundaryPort H where
  value := port.value
  normalFlux := -port.normalFlux

/-- The boundary port canonically extracted from a Fold tangent current. -/
def tangentOuterBoundaryPort
    (variation : EulerCAPJunctionVariation) :
    SignedBoundaryPort SpectralHatHilbert where
  value := outerCAPBoundaryValueMode variation
  normalFlux := outerCAPNormalFluxMode variation

/--
The same geometric interface viewed from the source reservoir.  The boundary
value is unchanged while the outward normal is reversed.
-/
def tangentSourceBoundaryPort
    (variation : EulerCAPJunctionVariation) :
    SignedBoundaryPort SpectralHatHilbert :=
  (tangentOuterBoundaryPort variation).reverse

/-- Positive energy of one incoming or outgoing boundary wave. -/
def boundaryWaveEnergy
    {H : Type*} [SeminormedAddCommGroup H]
    (wave : H) : ℝ :=
  ‖wave‖ ^ 2 / 2

/-- Signed Green flux through one oriented Hilbert boundary port. -/
def signedGreenFlux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (port : SignedBoundaryPort H) : ℝ :=
  2 * inner ℝ port.value port.normalFlux

/--
Exact incoming/outgoing polarization of the signed Green boundary form.
-/
theorem outgoingEnergy_sub_incomingEnergy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (port : SignedBoundaryPort H) :
    boundaryWaveEnergy port.outgoing -
        boundaryWaveEnergy port.incoming =
      signedGreenFlux port := by
  rw [boundaryWaveEnergy, boundaryWaveEnergy,
    SignedBoundaryPort.outgoing, SignedBoundaryPort.incoming,
    norm_add_sq_real, norm_sub_sq_real]
  unfold signedGreenFlux
  ring

/-- Reversing orientation swaps incoming and outgoing waves. -/
@[simp]
theorem incoming_reverse
    {H : Type*} [AddCommGroup H]
    (port : SignedBoundaryPort H) :
    port.reverse.incoming = port.outgoing := by
  simp [SignedBoundaryPort.reverse, SignedBoundaryPort.incoming,
    SignedBoundaryPort.outgoing, sub_eq_add_neg]

/-- Reversing orientation swaps outgoing and incoming waves. -/
@[simp]
theorem outgoing_reverse
    {H : Type*} [AddCommGroup H]
    (port : SignedBoundaryPort H) :
    port.reverse.outgoing = port.incoming := by
  simp [SignedBoundaryPort.reverse, SignedBoundaryPort.incoming,
    SignedBoundaryPort.outgoing, sub_eq_add_neg]

/-- Internal oriented boundary fluxes cancel exactly when two cells are glued. -/
@[simp]
theorem signedGreenFlux_reverse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (port : SignedBoundaryPort H) :
    signedGreenFlux port.reverse = -signedGreenFlux port := by
  simp [signedGreenFlux, SignedBoundaryPort.reverse, inner_neg_right]

/-- One glued interface contributes zero total signed flux. -/
theorem signedGreenFlux_glued_cancel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (port : SignedBoundaryPort H) :
    signedGreenFlux port + signedGreenFlux port.reverse = 0 := by
  rw [signedGreenFlux_reverse]
  ring

/-- Source-facing and exterior-facing views carry opposite signed flux. -/
theorem signedGreenFlux_tangentSourceBoundaryPort
    (variation : EulerCAPJunctionVariation) :
    signedGreenFlux (tangentSourceBoundaryPort variation) =
      -signedGreenFlux (tangentOuterBoundaryPort variation) := by
  exact signedGreenFlux_reverse _

/-! ## Conservative scattering is exactly a signed Green identity -/

/--
The augmented lossless balance.  The explicit incoming boundary reservoir is
part of the input, and the outgoing boundary reservoir is part of the output.
-/
def HasAugmentedLosslessBalance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (input visible detail : H)
    (port : SignedBoundaryPort H) : Prop :=
  ‖input‖ ^ 2 + boundaryWaveEnergy port.incoming =
    ‖visible‖ ^ 2 + ‖detail‖ ^ 2 +
      boundaryWaveEnergy port.outgoing

/--
An augmented conservative balance is equivalent to its signed Green form.
This is the exact algebraic conversion used by a boundary colligation.
-/
theorem hasAugmentedLosslessBalance_iff_signedGreen
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (input visible detail : H)
    (port : SignedBoundaryPort H) :
    HasAugmentedLosslessBalance input visible detail port ↔
      ‖input‖ ^ 2 - ‖visible‖ ^ 2 =
        ‖detail‖ ^ 2 + signedGreenFlux port := by
  rw [HasAugmentedLosslessBalance,
    ← outgoingEnergy_sub_incomingEnergy port]
  constructor <;> intro h <;> linarith

/--
When the true exterior port is closed, an augmented conservative balance
reduces to ordinary passivity.  The conclusion follows from the nonnegative
detail norm; it is not included in the definition of the port.
-/
theorem norm_visible_le_input_of_augmentedBalance_of_closedPort
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (input visible detail : H)
    (port : SignedBoundaryPort H)
    (hbalance : HasAugmentedLosslessBalance input visible detail port)
    (hvalue : port.value = 0)
    (hflux : port.normalFlux = 0) :
    ‖visible‖ ≤ ‖input‖ := by
  have hgreen :=
    (hasAugmentedLosslessBalance_iff_signedGreen
      input visible detail port).mp hbalance
  have hsigned : signedGreenFlux port = 0 := by
    simp [signedGreenFlux, hvalue, hflux]
  rw [hsigned, add_zero] at hgreen
  have hdetail : 0 ≤ ‖detail‖ ^ 2 := sq_nonneg _
  have hinput : 0 ≤ ‖input‖ := norm_nonneg _
  have hvisible : 0 ≤ ‖visible‖ := norm_nonneg _
  nlinarith

/-! ## Refinement covariance -/

/-- The full normalized CAP step preserves the incidence-derived port. -/
theorem tangentOuterBoundaryPort_normalize_refine
    (variation : EulerCAPJunctionVariation) :
    tangentOuterBoundaryPort
        (normalizeFoldTangentVariation
          (refineFoldTangentVariation variation)) =
      tangentOuterBoundaryPort variation := by
  rw [normalize_refineFoldTangentVariation]

/-- The signed boundary flux is invariant under a normalized CAP step. -/
theorem signedGreenFlux_tangent_normalize_refine
    (variation : EulerCAPJunctionVariation) :
    signedGreenFlux
        (tangentOuterBoundaryPort
          (normalizeFoldTangentVariation
            (refineFoldTangentVariation variation))) =
      signedGreenFlux (tangentOuterBoundaryPort variation) := by
  rw [tangentOuterBoundaryPort_normalize_refine]

/--
The same incidence port exists for every legal canonical Fold variation; its
legality is inherited from the differentiated Fold rather than postulated by
the boundary energy calculation.
-/
theorem canonicalFoldTangent_has_incidencePort
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
    SatisfiesFoldTangent cutoff s
        (canonicalFoldTangent cutoff s
          deltaPrime deltaArchimedean deltaPole) ∧
      outerCAPNormalFlux
          (canonicalFoldTangent cutoff s
            deltaPrime deltaArchimedean deltaPole) =
        (canonicalFoldTangent cutoff s
            deltaPrime deltaArchimedean deltaPole).boundary -
          (canonicalFoldTangent cutoff s
            deltaPrime deltaArchimedean deltaPole).collar := by
  exact ⟨canonicalFoldTangent_legal cutoff s
      deltaPrime deltaArchimedean deltaPole,
    outerCAPNormalFlux_eq _⟩

/-! ## The multiplicative Euler boundary variation -/

/--
Inject the existing pole factor multiplicatively while keeping the prime and
Archimedean factors fixed.  The Fold chain rule then transports the input to
the product of all three factors, namely the finite Euler boundary response.
-/
def multiplicativeEulerBoundaryTangent
    (cutoff : ℕ) (s : ℂ) : EulerCAPJunctionVariation :=
  canonicalFoldTangent cutoff s 0 0 (junctionPoleSource cutoff s)

@[simp]
theorem multiplicativeEulerBoundaryTangent_collar
    (cutoff : ℕ) (s : ℂ) :
    (multiplicativeEulerBoundaryTangent cutoff s).collar = 0 := by
  simp [multiplicativeEulerBoundaryTangent]

/-- Its exterior variation is exactly the source-derived Euler boundary. -/
theorem multiplicativeEulerBoundaryTangent_boundary
    (cutoff : ℕ) (s : ℂ) :
    (multiplicativeEulerBoundaryTangent cutoff s).boundary =
      junctionBoundarySource cutoff s := by
  simp [multiplicativeEulerBoundaryTangent,
    junctionBoundarySource]
  ring

/-- The Dirichlet trace is exactly the finite Euler boundary response. -/
theorem outerCAPBoundaryValue_multiplicativeEulerBoundaryTangent
    (cutoff : ℕ) (s : ℂ) :
    outerCAPBoundaryValue
        (multiplicativeEulerBoundaryTangent cutoff s) =
      junctionBoundarySource cutoff s := by
  exact multiplicativeEulerBoundaryTangent_boundary cutoff s

/-- The incidence normal trace is the same response on this input route. -/
theorem outerCAPNormalFlux_multiplicativeEulerBoundaryTangent
    (cutoff : ℕ) (s : ℂ) :
    outerCAPNormalFlux
        (multiplicativeEulerBoundaryTangent cutoff s) =
    junctionBoundarySource cutoff s := by
  rw [outerCAPNormalFlux_eq,
    multiplicativeEulerBoundaryTangent_boundary,
    multiplicativeEulerBoundaryTangent_collar, sub_zero]

/-- Both Hilbert traces of the multiplicative route are the same Euler mode. -/
theorem tangentOuterBoundaryPort_multiplicative_traces
    (cutoff : ℕ) (s : ℂ) :
    (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff s)).value =
        traceMode (junctionBoundarySource cutoff s) ∧
      (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff s)).normalFlux =
        traceMode (junctionBoundarySource cutoff s) := by
  constructor
  · simp [tangentOuterBoundaryPort, outerCAPBoundaryValueMode,
      outerCAPBoundaryValue_multiplicativeEulerBoundaryTangent]
  · simp [tangentOuterBoundaryPort, outerCAPNormalFluxMode,
      outerCAPNormalFlux_multiplicativeEulerBoundaryTangent]

/-- The exterior-facing multiplicative port has nonnegative signed flux. -/
theorem signedGreenFlux_multiplicative_nonnegative
    (cutoff : ℕ) (s : ℂ) :
    0 ≤ signedGreenFlux
      (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff s)) := by
  obtain ⟨hvalue, hflux⟩ :=
    tangentOuterBoundaryPort_multiplicative_traces cutoff s
  rw [signedGreenFlux, hvalue, hflux,
    real_inner_self_eq_norm_sq]
  positivity

/-- The source-facing view has the opposite, nonpositive signed flux. -/
theorem signedGreenFlux_multiplicative_source_nonpositive
    (cutoff : ℕ) (s : ℂ) :
    signedGreenFlux
        (tangentSourceBoundaryPort
          (multiplicativeEulerBoundaryTangent cutoff s)) ≤ 0 := by
  rw [signedGreenFlux_tangentSourceBoundaryPort]
  exact neg_nonpos.mpr
    (signedGreenFlux_multiplicative_nonnegative cutoff s)

/--
Consequently an actual zero of the finite Euler boundary closes both traces
of the multiplicative tangent port.
-/
theorem multiplicativeEulerBoundaryPort_closed_of_boundary_zero
    {cutoff : ℕ} {s : ℂ}
    (hzero : junctionBoundarySource cutoff s = 0) :
    (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff s)).value = 0 ∧
      (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff s)).normalFlux = 0 := by
  constructor
  · simp [tangentOuterBoundaryPort, outerCAPBoundaryValueMode,
      traceMode, outerCAPBoundaryValue_multiplicativeEulerBoundaryTangent,
      hzero, spectralHatMultiplicationOperator_zero]
  · simp [tangentOuterBoundaryPort, outerCAPNormalFluxMode,
      traceMode, outerCAPNormalFlux_multiplicativeEulerBoundaryTangent,
      hzero, spectralHatMultiplicationOperator_zero]

/-- A closed multiplicative Euler boundary carries zero signed Green flux. -/
theorem signedGreenFlux_multiplicativeEulerBoundaryTangent_zero
    {cutoff : ℕ} {s : ℂ}
    (hzero : junctionBoundarySource cutoff s = 0) :
    signedGreenFlux
        (tangentOuterBoundaryPort
          (multiplicativeEulerBoundaryTangent cutoff s)) = 0 := by
  obtain ⟨hvalue, hflux⟩ :=
    multiplicativeEulerBoundaryPort_closed_of_boundary_zero hzero
  simp [signedGreenFlux, hvalue, hflux]

/--
If the finite Euler boundary closes and its incidence-derived augmented
colligation is conservative, the parameter-weighted visible route is forced
to be contractive.  This records exactly how the signed full-plane Green
identity specializes to the half-plane inequality at a zero.
-/
theorem leftHalfPlane_of_multiplicativeBoundaryBalance
    (cutoff : ℕ) (point : SpectralPoint)
    (state detail : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      ((point.1 : ℂ) + (point.2 : ℂ) * Complex.I) = 0)
    (hbalance :
      HasAugmentedLosslessBalance
        state
        (spectralForwardHierarchyTransfer point state)
        detail
        (tangentOuterBoundaryPort
          (multiplicativeEulerBoundaryTangent cutoff
            ((point.1 : ℂ) + (point.2 : ℂ) * Complex.I)))) :
    point.1 ≤ (1 / 2 : ℝ) := by
  obtain ⟨hvalue, hflux⟩ :=
    multiplicativeEulerBoundaryPort_closed_of_boundary_zero hzero
  have hcontractive :
      ‖spectralForwardHierarchyTransfer point state‖ ≤ ‖state‖ :=
    norm_visible_le_input_of_augmentedBalance_of_closedPort
      state (spectralForwardHierarchyTransfer point state) detail
      (tangentOuterBoundaryPort
        (multiplicativeEulerBoundaryTangent cutoff
          ((point.1 : ℂ) + (point.2 : ℂ) * Complex.I)))
      hbalance hvalue hflux
  exact (norm_spectralForwardHierarchyTransfer_le_iff
    point hstate).mp hcontractive

/--
The multiplicative boundary tangent remains Fold-legal; the Euler boundary
meaning is therefore inherited from the junction rather than appended as an
external scalar readout.
-/
theorem multiplicativeEulerBoundaryTangent_legal
    (cutoff : ℕ) (s : ℂ) :
    SatisfiesFoldTangent cutoff s
      (multiplicativeEulerBoundaryTangent cutoff s) := by
  exact canonicalFoldTangent_legal cutoff s 0 0
    (junctionPoleSource cutoff s)

end

end NativeEulerCAPAugmentedSignedGreen
end AnalyticEEP
end HatHull
end EEPRH
