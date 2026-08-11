import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelEnergyK63
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction

/-!
# Gate K6.4: mixed-metric incidence and continuous Duhamel completion

The K6.3 port defect and the affine theta source are different coordinates
of one fused current.  This file first records their already authenticated
interaction in the positive chiral CAP metric.  The resulting finite law is
not an identification of the fixed source with the parameter-dependent
defect: it is the exact positive Gram polarization whose cross term is the
concrete cross-role CAP Green integral.

After that finite gate is closed, the existing strong Duhamel convergence
and endpoint-collar decay are transported through the bounded K6.2 analysis
map.  The recovered collared current converges in the existing positive
`L²` occurrence carrier and its two-ended energies converge to the
nonnegative completed bulk.

The affine source has a different clock from the Duhamel cutoff.  A
nonconstant translated source is not asserted to converge strongly.
Instead, the source is retained projectively: on every fixed positive
logarithmic window it is a constant, nonzero second coordinate of the
completed current.  This is the exact source-retention statement needed by
the fused carrier and avoids erasing the affine port at a native-Xi zero.

No admission, critical-line, or RH premise occurs.  A native-Xi-zero witness
is used only for the already proved whole-line Duhamel completion and
endpoint decay.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64

open Filter Topology
open NativeCanonicalEulerCollaredAPDuhamelEnergyK63
open NativeCanonicalEulerCollaredAPDuhamelOrbitK62
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff

noncomputable section

/-! ## The finite mixed-metric physical-incidence law -/

/-- Canonical source-aware two-ended energy in the positive chiral CAP
metric.  The operator is fixed; only the fused three-port current depends on
the spectral parameters. -/
def canonicalK64MixedMetricPhysicalEnergy
    (sigma tau : ℝ) (radius : ℕ) : ℝ :=
  let cutoff := canonicalFusedHodgeThetaCutoffNat sigma tau radius
  physicalRoleScaleIncidenceEnergy
    (fusedPositiveCrossRoleThetaSourceIncidenceCurrent cutoff
      fusedCanonicalPhysicalScaleStep
      (fusedCanonicalPhysicalMellinMultiplier cutoff))

/-- The affine source occurrence appearing in the same mixed-metric row. -/
def canonicalK64PositiveThetaSourceOccurrence
    (sigma tau : ℝ) (radius : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)

/-- Exact mixed-metric polarization on the canonical fused carrier.  The
first term is precisely the K6.3 Duhamel port energy; the remaining source
norm and correlation are retained rather than silently discarded. -/
theorem canonicalK64MixedMetricPhysicalEnergy_expansion
    (sigma tau : ℝ) (radius : ℕ) :
    canonicalK64MixedMetricPhysicalEnergy sigma tau radius =
      canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau radius +
        2 * ‖canonicalK64PositiveThetaSourceOccurrence
          sigma tau radius‖ ^ 2 -
        fusedPositiveCrossRoleThetaSourceNormalCorrelation
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
          fusedCanonicalPhysicalScaleStep
          (fusedCanonicalPhysicalMellinMultiplier
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)) := by
  unfold canonicalK64MixedMetricPhysicalEnergy
    canonicalK64PositiveThetaSourceOccurrence
  rw [physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_expansion]
  rw [canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_two_norm_sq]
  rfl

/-- The retained source/defect cross term is not an abstract pairing: it is
exactly the concrete finite CAP Green integral. -/
theorem canonicalK64MixedMetricCorrelation_eq_greenIntegral
    (sigma tau : ℝ) (radius : ℕ) :
    fusedPositiveCrossRoleThetaSourceNormalCorrelation
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
        fusedCanonicalPhysicalScaleStep
        (fusedCanonicalPhysicalMellinMultiplier
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)) =
      4 *
        NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen.stationaryHSourceIncidenceCoefficient *
        fusedCrossRoleThetaGreenIntegral
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
          fusedCanonicalPhysicalScaleStep
          (fusedCanonicalPhysicalMellinMultiplier
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)) := by
  exact
    fusedPositiveCrossRoleThetaSourceNormalCorrelation_eq_greenIntegral
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
      fusedCanonicalPhysicalScaleStep
      (fusedCanonicalPhysicalMellinMultiplier
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius))

/-- The source coordinate of the mixed metric is fixed before the spectral
parameter is inspected. -/
theorem canonicalK64PositiveThetaSourceOccurrence_parameter_independent
    (sigma tau sigma' tau' : ℝ) (radius : ℕ) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau radius =
      canonicalK64PositiveThetaSourceOccurrence sigma' tau' radius := by
  rfl

/-- The mixed-metric energy is positive because it is the norm-square of
the complete source-aware boundary difference. -/
theorem canonicalK64MixedMetricPhysicalEnergy_nonnegative
    (sigma tau : ℝ) (radius : ℕ) :
    0 ≤ canonicalK64MixedMetricPhysicalEnergy sigma tau radius := by
  unfold canonicalK64MixedMetricPhysicalEnergy
  exact physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_nonnegative
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius))

/-! ## Strong completion of the recovered collared Duhamel current -/

/-- Put radius and collared depth on the diagonal and recover the physical
positive occurrence current through the authenticated K6.2 analysis. -/
def canonicalK64RecoveredPhysicalCurrent
    (sigma tau : ℝ) (n : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  collaredOrbitPositiveDuhamelAnalysis n
    (canonicalK63CollaredDefect sigma tau n n)

theorem canonicalK64RecoveredPhysicalCurrent_eq_finite
    (sigma tau : ℝ) (n : ℕ) :
    canonicalK64RecoveredPhysicalCurrent sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n := by
  exact collaredOrbitPositiveDuhamelAnalysis_canonicalDefect
    sigma tau n n

/-- The zero-free finite defect is the same object as the older
zero-specialized notation; the zero witness is not used in its definition. -/
theorem canonicalFusedThetaDuhamelFinitePositiveScaleDefect_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
      canonicalFusedThetaDuhamelPositiveScaleDefect n hzero := by
  rfl

/-- Strong norm convergence of the physical collared current in the
existing completed positive occurrence Hilbert space. -/
theorem canonicalK64RecoveredPhysicalCurrent_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (canonicalK64RecoveredPhysicalCurrent sigma tau)
      atTop
      (nhds
        (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
          hzero)) := by
  have hinterior :=
    canonicalFusedThetaDuhamelPositiveInteriorOccurrence_tendsto hzero
  have hendpoint :=
    canonicalFusedThetaDuhamelPositiveEndpointOccurrence_tendsto_zero hzero
  have hsum := hinterior.add hendpoint
  have hsum' : Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero +
          canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)
      atTop
      (nhds
        (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
          hzero)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards with n
  symm
  rw [canonicalK64RecoveredPhysicalCurrent_eq_finite,
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect_eq_old n hzero,
    canonicalFusedThetaDuhamelPositiveScaleDefect_eq_interior_add_endpoint]

/-- The completed energy is the positive Duhamel bulk already present in
the repository's `L²/PiLp` completion. -/
def canonicalK64CompletedPhysicalEnergy
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  2 *
    ‖canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
      hzero‖ ^ 2

theorem canonicalK64CompletedPhysicalEnergy_nonnegative
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ canonicalK64CompletedPhysicalEnergy hzero := by
  unfold canonicalK64CompletedPhysicalEnergy
  positivity

/-- Exact convergence of the K6.3 recovered two-ended energies. -/
theorem canonicalK64RecoveredPhysicalEnergy_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        collaredOrbitRecoveredDuhamelEnergy n
          (canonicalK63CollaredDefect sigma tau n n))
      atTop
      (nhds (canonicalK64CompletedPhysicalEnergy hzero)) := by
  have hnormsq :=
    (canonicalK64RecoveredPhysicalCurrent_tendsto hzero).norm.pow 2
  have henergy := Filter.Tendsto.const_mul 2 hnormsq
  simpa [canonicalK64RecoveredPhysicalCurrent,
    collaredOrbitRecoveredDuhamelEnergy,
    canonicalK64CompletedPhysicalEnergy] using henergy

/-- The only disappearing finite component is the exposed endpoint collar,
whose decay was independently proved from the theta-Duhamel completion. -/
theorem canonicalK64EndpointCollar_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)
      atTop (nhds 0) :=
  canonicalFusedThetaDuhamelPositiveEndpointOccurrence_tendsto_zero hzero

/-! ## Projective persistence of the affine theta-source port -/

/-- A completed current observed on one fixed positive logarithmic source
window.  The first coordinate is the varying physical Duhamel current; the
second is the stationary affine source boundary condition. -/
abbrev K64WindowedFusedCarrier :=
  PositiveThetaProfileOccurrenceHilbert 0 ×
    ContinuousThetaCAPCoefficientHilbert

/-- Use window `sourceWindow + 1`, so the retained affine source is
genuinely nonzero for every natural window index. -/
def canonicalK64WindowedPhysicalCurrent
    (sigma tau : ℝ) (sourceWindow n : ℕ) : K64WindowedFusedCarrier :=
  (canonicalK64RecoveredPhysicalCurrent sigma tau n,
    thetaKernelSourceCutoffProfile (sourceWindow + 1 : ℝ))

def canonicalK64WindowedLimit
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (sourceWindow : ℕ) : K64WindowedFusedCarrier :=
  (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero,
    thetaKernelSourceCutoffProfile (sourceWindow + 1 : ℝ))

/-- Strong convergence of every fixed-window observation of the complete
two-port state. -/
theorem canonicalK64WindowedPhysicalCurrent_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (sourceWindow : ℕ) :
    Tendsto
      (canonicalK64WindowedPhysicalCurrent sigma tau sourceWindow)
      atTop
      (nhds (canonicalK64WindowedLimit hzero sourceWindow)) := by
  have hsource : Tendsto
      (fun _ : ℕ =>
        thetaKernelSourceCutoffProfile (sourceWindow + 1 : ℝ))
      atTop
      (nhds
        (thetaKernelSourceCutoffProfile (sourceWindow + 1 : ℝ))) :=
    tendsto_const_nhds
  exact
    (canonicalK64RecoveredPhysicalCurrent_tendsto hzero).prodMk_nhds
      hsource

@[simp]
theorem canonicalK64WindowedLimit_sourcePort
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (sourceWindow : ℕ) :
    (canonicalK64WindowedLimit hzero sourceWindow).2 =
      thetaKernelSourceCutoffProfile (sourceWindow + 1 : ℝ) := by
  rfl

/-- The affine source cannot disappear in the completed current on any
positive finite window. -/
theorem canonicalK64WindowedLimit_sourcePort_ne_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (sourceWindow : ℕ) :
    (canonicalK64WindowedLimit hzero sourceWindow).2 ≠ 0 := by
  rw [canonicalK64WindowedLimit_sourcePort]
  apply thetaKernelSourceCutoffProfile_ne_zero
  exact_mod_cast Nat.zero_lt_succ sourceWindow

/-! ## Bundled K6.4 checkpoint -/

structure K64ContinuousCompletionCertificate : Prop where
  mixedMetric :
    ∀ sigma tau radius,
      canonicalK64MixedMetricPhysicalEnergy sigma tau radius =
        canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau radius +
          2 * ‖canonicalK64PositiveThetaSourceOccurrence
            sigma tau radius‖ ^ 2 -
          fusedPositiveCrossRoleThetaSourceNormalCorrelation
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
            fusedCanonicalPhysicalScaleStep
            (fusedCanonicalPhysicalMellinMultiplier
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius))
  mixedPositive :
    ∀ sigma tau radius,
      0 ≤ canonicalK64MixedMetricPhysicalEnergy sigma tau radius
  strongCurrent :
    ∀ {sigma tau : ℝ}, ∀ hzero : nativeXiEEP sigma tau = 0,
      Tendsto (canonicalK64RecoveredPhysicalCurrent sigma tau) atTop
        (nhds
          (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
            hzero))
  energyLimit :
    ∀ {sigma tau : ℝ}, ∀ hzero : nativeXiEEP sigma tau = 0,
      Tendsto
        (fun n : ℕ =>
          collaredOrbitRecoveredDuhamelEnergy n
            (canonicalK63CollaredDefect sigma tau n n))
        atTop (nhds (canonicalK64CompletedPhysicalEnergy hzero))
  sourcePersists :
    ∀ {sigma tau : ℝ}, ∀ hzero : nativeXiEEP sigma tau = 0,
      ∀ sourceWindow : ℕ,
        (canonicalK64WindowedLimit hzero sourceWindow).2 ≠ 0
  endpointVanishes :
    ∀ {sigma tau : ℝ}, ∀ hzero : nativeXiEEP sigma tau = 0,
      Tendsto
        (fun n : ℕ =>
          canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)
        atTop (nhds 0)

theorem k64ContinuousCompletionCertificate :
    K64ContinuousCompletionCertificate where
  mixedMetric := canonicalK64MixedMetricPhysicalEnergy_expansion
  mixedPositive := canonicalK64MixedMetricPhysicalEnergy_nonnegative
  strongCurrent := canonicalK64RecoveredPhysicalCurrent_tendsto
  energyLimit := canonicalK64RecoveredPhysicalEnergy_tendsto
  sourcePersists := canonicalK64WindowedLimit_sourcePort_ne_zero
  endpointVanishes := canonicalK64EndpointCollar_tendsto_zero

end

end NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
end AnalyticEEP
end HatHull
end EEPRH
