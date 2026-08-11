import EEPRH.AnalyticEEP.NativePhaseRationalReservoir
import EEPRH.AnalyticEEP.NativeSplitMellinContinuation

/-!
# The intrinsic completed one-channel EEP function

The reciprocal theta split gives a pole-free completed expression without
leaving the native two-coordinate phase carrier.  Write

`P(s) = s (s - 1)`

and let `J(s)` be the paired large-time theta integral.  We define

`Xi_EEP(s) = 1/2 + 1/4 P(s) J(s)`.

The constant `1/2` is the exactly cancelled neutral theta reservoir.  Since
both `P(s)` and `J(s)` are invariant under `s ↦ 1 - s`, the completed
expression has the exact critical reflection law at every native phase
parameter.

Away from the two removable pole locations, this definition is also proved
equal to one quarter of `P(s)` times the split Mellin continuation.  A final
conditional theorem records the precise outer-half-plane agreement: whenever
the already isolated small-time integral identity and its integrability
hypotheses are supplied, `Xi_EEP` agrees with the normalized outer Mellin
object.  This file does not claim holomorphy, identify any zero, or prove RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCompletedXiEEP

open scoped BigOperators Topology QuadraticAlgebra
open MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralParameterPlane
open NativeSpectralThetaMellinBridge
open NativeSpectralGammaEEP
open NativePhaseRationalReservoir
open NativeSplitMellinContinuation
open NativeEulerLegalHierarchyState

noncomputable section

/-! ## Half normalization and the paired integral -/

/-- The scalar `1/2`, formed inside the native phase field. -/
def nativeHalf : PhaseScalar :=
  realToPhaseHom (1 / 2 : ℝ)

/-- The scalar `1/4`, formed inside the native phase field. -/
def nativeQuarter : PhaseScalar :=
  realToPhaseHom (1 / 4 : ℝ)

@[simp]
theorem nativeHalf_add_nativeHalf :
    nativeHalf + nativeHalf = 1 := by
  rw [nativeHalf, realToPhaseHom_apply,
    phaseMk_add, ← phaseMk_one]
  congr 1 <;> norm_num

@[simp]
theorem nativeQuarter_mul_two :
    nativeQuarter * (2 : PhaseScalar) = nativeHalf := by
  rw [nativeQuarter, nativeHalf,
    realToPhaseHom_apply]
  rw [← show
      realToPhaseHom (2 : ℝ) = (2 : PhaseScalar) by
        exact map_natCast realToPhaseHom 2]
  rw [realToPhaseHom_apply, phaseMk_mul]
  congr 1 <;> norm_num

@[simp]
theorem nativeHalf_mul_nativeHalf :
    nativeHalf * nativeHalf = nativeQuarter := by
  rw [nativeQuarter, nativeHalf,
    realToPhaseHom_apply, phaseMk_mul]
  congr 1 <;> norm_num

/--
The paired large-time theta integral.  The underlying arithmetic theta
remainder counts the positive and negative Gaussian modes separately, so the
completed function below applies the exact outer factor `1/4`.
-/
def pairedMellinIntegral
    (σ τ : ℝ) : PhaseScalar :=
  ∫ scale : ℝ in Ioi 1,
    pairedLargeTimeDensity σ τ scale

/--
The defining paired integral is genuine for every native spectral parameter:
both its direct and reflected large-time theta channels are Bochner
integrable after the self-dual scale.
-/
theorem pairedMellinIntegral_integrable
    (σ τ : ℝ) :
    IntegrableOn
      (pairedLargeTimeDensity σ τ)
      (Ioi 1) :=
  pairedLargeTimeDensity_integrableOn σ τ

/--
Consequently `nativeXiEEP` is defined by an everywhere-integrable
large-time channel, rather than by Mathlib's default value for a
nonintegrable integral.
-/
theorem nativeXiEEP_definingIntegral_is_genuine
    (σ τ : ℝ) :
    IntegrableOn
      (pairedLargeTimeDensity σ τ)
      (Ioi 1) :=
  pairedMellinIntegral_integrable σ τ

/-- The paired integral is fixed by critical reflection. -/
theorem pairedMellinIntegral_reflection
    (σ τ : ℝ) :
    pairedMellinIntegral
        (reflectedSigma σ) (-τ) =
      pairedMellinIntegral σ τ := by
  unfold pairedMellinIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro scale _
  exact pairedLargeTimeDensity_reflection σ τ scale

/-! ## The intrinsic completed one-channel function -/

/--
The intrinsic half-normalized completed one-channel EEP function:

`Xi_EEP(s) = 1/2 + 1/4 s(s-1) J(s)`.

Here `J` is the full paired large-time integral above.  The coefficient
`1/4` is forced because the renormalized arithmetic theta is
`2 * ∑_{n≥1} exp(-πn²a)`.
-/
def nativeXiEEP
    (σ τ : ℝ) : PhaseScalar :=
  nativeHalf +
    nativeQuarter *
      (nativeS σ τ * nativeSSubOne σ τ) *
      pairedMellinIntegral σ τ

/-- `Xi_EEP` has the exact native critical reflection `s ↦ 1 - s`. -/
theorem nativeXiEEP_reflection
    (σ τ : ℝ) :
    nativeXiEEP (reflectedSigma σ) (-τ) =
      nativeXiEEP σ τ := by
  unfold nativeXiEEP
  rw [pairedMellinIntegral_reflection]
  rw [show reflectedSigma σ = 1 - σ by rfl]
  rw [nativePoleProduct_reflect]

/-! ## Relation to the split Mellin continuation -/

/--
The neutral reservoir in the split formula is exactly cancelled by the pole
product away from its two removable singular locations.
-/
theorem nativePoleProduct_mul_neutralPoleReservoir
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0)
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    (nativeS σ τ * nativeSSubOne σ τ) *
        neutralPoleReservoir σ τ =
      (2 : PhaseScalar) := by
  unfold neutralPoleReservoir
  exact
    nativePoleProduct_mul_rawNeutralReservoir
      hzero hone

/--
Away from the two removable pole locations, the pole-free definition is
exactly one quarter of the pole product times the split continuation.
-/
theorem nativeXiEEP_eq_quarter_mul_split
    {σ τ : ℝ}
    (hzero : σ ≠ 0 ∨ τ ≠ 0)
    (hone : σ ≠ 1 ∨ τ ≠ 0) :
    nativeXiEEP σ τ =
      nativeQuarter *
        (nativeS σ τ * nativeSSubOne σ τ) *
        splitMellinContinuation σ τ := by
  let integralValue : PhaseScalar :=
    pairedMellinIntegral σ τ
  have hcancel :=
    nativePoleProduct_mul_neutralPoleReservoir
      hzero hone
  calc
    nativeXiEEP σ τ =
        nativeHalf +
          nativeQuarter *
            (nativeS σ τ * nativeSSubOne σ τ) *
            integralValue := by
      rfl
    _ =
        nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          integralValue +
        nativeQuarter *
          ((nativeS σ τ * nativeSSubOne σ τ) *
            neutralPoleReservoir σ τ) := by
      rw [hcancel, nativeQuarter_mul_two]
      ring
    _ =
        nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          (integralValue + neutralPoleReservoir σ τ) := by
      ring
    _ =
        nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          splitMellinContinuation σ τ := by
      rfl

/-! ## Exact outer-half-plane agreement -/

/--
The normalized outer Mellin completion.  This is deliberately phrased as the
normalized theta integral itself; the separate Gamma--Euler bridge may then
be composed after the exact `t = πa` change of variables is available.
-/
def nativeOuterMellinCompletion
    (σ τ : ℝ) : PhaseScalar :=
  nativeQuarter *
    (nativeS σ τ * nativeSSubOne σ τ) *
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale)

/--
On the outer half-plane, the completed split expression agrees with the
normalized outer Mellin object as soon as the exact small-time split identity
and its three integrability obligations are supplied.
-/
theorem nativeXiEEP_eq_nativeOuterMellinCompletion
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (hsmallIntegrable :
      IntegrableOn
        (normalizedThetaMellinDensity σ τ)
        (Ioc 0 1))
    (hlarge :
      IntegrableOn
        (normalizedThetaMellinDensity σ τ)
        (Ioi 1))
    (hreflected :
      IntegrableOn
        (normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ))
        (Ioi 1))
    (hsmall :
      (∫ scale : ℝ in Ioc 0 1,
        normalizedThetaMellinDensity σ τ scale) =
        (∫ scale : ℝ in Ioi 1,
          normalizedThetaMellinDensity
            (reflectedSigma σ) (-τ) scale) +
          neutralPoleReservoir σ τ) :
    nativeXiEEP σ τ =
      nativeOuterMellinCompletion σ τ := by
  have hzero : σ ≠ 0 ∨ τ ≠ 0 :=
    Or.inl (by linarith)
  have hone : σ ≠ 1 ∨ τ ≠ 0 :=
    Or.inl (by linarith)
  rw [nativeXiEEP_eq_quarter_mul_split hzero hone]
  unfold nativeOuterMellinCompletion
  rw [outerMellin_eq_split_of_small_time_identity
    hsmallIntegrable hlarge hreflected hsmall]

/-!
The normalized scale `a` is related to the original heat time by `t = πa`.
The next two definitions record the exact native phase normalization and the
corresponding outer Gamma--Euler expression.  Their agreement theorem keeps
the change-of-variables identity explicit rather than silently importing it.
-/

/-- Native value of `π⁻ˢ⸍²` at `s = σ + τι`. -/
def nativePiHalfPowerInverse
    (σ τ : ℝ) : PhaseScalar :=
  realToPhaseHom (Real.pi ^ (-σ / 2)) *
    nativePhaseRotation
      (-((τ / 2) * Real.log Real.pi))

/--
The half-normalized outer Gamma--Euler object

`1/2 · s(s-1) · π⁻ˢ⸍² · Γ_EEP(s/2) · ζ_EEP(s)`.
-/
def nativeOuterGammaEulerCompletion
    (σ τ : ℝ) : PhaseScalar :=
  nativeHalf *
    (nativeS σ τ * nativeSSubOne σ τ) *
    nativePiHalfPowerInverse σ τ *
    nativeSpectralGamma (σ / 2) (τ / 2) *
    spectralAllNaturalValue σ τ

/--
Once the exact native `t = πa` integral identity is supplied, outer Mellin
agreement composes with the already proved phase-aware Gamma--Euler theorem.
This theorem records the complete normalization, including the forced
coefficient `1/4` before the raw theta Mellin integral.
-/
theorem nativeXiEEP_eq_nativeOuterGammaEulerCompletion
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (hsmallIntegrable :
      IntegrableOn
        (normalizedThetaMellinDensity σ τ)
        (Ioc 0 1))
    (hlarge :
      IntegrableOn
        (normalizedThetaMellinDensity σ τ)
        (Ioi 1))
    (hreflected :
      IntegrableOn
        (normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ))
        (Ioi 1))
    (hsmall :
      (∫ scale : ℝ in Ioc 0 1,
        normalizedThetaMellinDensity σ τ scale) =
        (∫ scale : ℝ in Ioi 1,
          normalizedThetaMellinDensity
            (reflectedSigma σ) (-τ) scale) +
          neutralPoleReservoir σ τ)
    (hnormalize :
      (∫ scale : ℝ in Ioi 0,
        normalizedThetaMellinDensity σ τ scale) =
        nativePiHalfPowerInverse σ τ *
          (∫ time : ℝ in Ioi 0,
            renormalizedSpectralThetaMellin σ τ time)) :
    nativeXiEEP σ τ =
      nativeOuterGammaEulerCompletion σ τ := by
  rw [nativeXiEEP_eq_nativeOuterMellinCompletion
    hσ hsmallIntegrable hlarge hreflected hsmall]
  unfold nativeOuterMellinCompletion
  rw [hnormalize]
  rw [
    integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler
      hσ]
  unfold nativeOuterGammaEulerCompletion
  calc
    nativeQuarter *
        (nativeS σ τ * nativeSSubOne σ τ) *
        (nativePiHalfPowerInverse σ τ *
          ((2 : PhaseScalar) *
            nativeSpectralGamma (σ / 2) (τ / 2) *
            spectralAllNaturalValue σ τ)) =
      (nativeQuarter * (2 : PhaseScalar)) *
        (nativeS σ τ * nativeSSubOne σ τ) *
        nativePiHalfPowerInverse σ τ *
        nativeSpectralGamma (σ / 2) (τ / 2) *
        spectralAllNaturalValue σ τ := by
      ring
    _ =
      nativeHalf *
        (nativeS σ τ * nativeSSubOne σ τ) *
        nativePiHalfPowerInverse σ τ *
        nativeSpectralGamma (σ / 2) (τ / 2) *
        spectralAllNaturalValue σ τ := by
      rw [nativeQuarter_mul_two]

/-! ## EEP and legal-hierarchy realizations -/

/-- The completed one-channel value in the four-coordinate EEP carrier. -/
def nativeXiEEPCell
    (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (nativeXiEEP σ τ)

/-- Critical reflection remains exact after four-coordinate EEP transport. -/
theorem nativeXiEEPCell_reflection
    (σ τ : ℝ) :
    nativeXiEEPCell (reflectedSigma σ) (-τ) =
      nativeXiEEPCell σ τ := by
  rw [nativeXiEEPCell, nativeXiEEPCell,
    nativeXiEEP_reflection]

/-- The completed value as a legal two-channel state at a finite Hat level. -/
def nativeXiEEPStateAtLevel
    (level : ℕ)
    (σ τ : ℝ) :
    FinitePhaseHierarchyState level :=
  phaseStateAtLevel level (nativeXiEEP σ τ)

/-- Critical reflection remains exact at every finite legal Hat level. -/
theorem nativeXiEEPStateAtLevel_reflection
    (level : ℕ)
    (σ τ : ℝ) :
    nativeXiEEPStateAtLevel level
        (reflectedSigma σ) (-τ) =
      nativeXiEEPStateAtLevel level σ τ := by
  rw [nativeXiEEPStateAtLevel,
    nativeXiEEPStateAtLevel,
    nativeXiEEP_reflection]

/-- The finite `Xi_EEP` states obey every legal PF hierarchy refinement. -/
theorem nativeXiEEPStateAtLevel_refine
    {source target : ℕ}
    (h : source ≤ target)
    (σ τ : ℝ) :
    finitePhaseRefine h
        (nativeXiEEPStateAtLevel source σ τ) =
      nativeXiEEPStateAtLevel target σ τ := by
  exact phaseStateAtLevel_refine h (nativeXiEEP σ τ)

/-- The completed legal Hat state carrying the one-channel value. -/
def nativeXiEEPCompletedState
    (σ τ : ℝ) :
    CompletedPhaseHierarchyState :=
  phaseCompletedState (nativeXiEEP σ τ)

/-- Every finite representative realizes the same completed `Xi_EEP` state. -/
theorem finitePhaseToCompletion_nativeXiEEPStateAtLevel
    (level : ℕ)
    (σ τ : ℝ) :
    finitePhaseToCompletion level
        (nativeXiEEPStateAtLevel level σ τ) =
      nativeXiEEPCompletedState σ τ := by
  exact
    finitePhaseToCompletion_phaseStateAtLevel
      level (nativeXiEEP σ τ)

/-- Critical reflection remains exact in the completed legal Hat state. -/
theorem nativeXiEEPCompletedState_reflection
    (σ τ : ℝ) :
    nativeXiEEPCompletedState
        (reflectedSigma σ) (-τ) =
      nativeXiEEPCompletedState σ τ := by
  rw [nativeXiEEPCompletedState,
    nativeXiEEPCompletedState,
    nativeXiEEP_reflection]

/-- The completed value as an exact legal inverse-limit Hat hierarchy. -/
def nativeXiEEPLegalHierarchy
    (σ τ : ℝ) :
    CompletedLegalPhaseHierarchy :=
  phaseLegalHierarchy (nativeXiEEP σ τ)

@[simp]
theorem nativeXiEEPLegalHierarchy_completed
    (σ τ : ℝ) :
    (nativeXiEEPLegalHierarchy σ τ).completed =
      phaseCompletedState (nativeXiEEP σ τ) :=
  rfl

/-- Critical reflection remains exact for the completed legal hierarchy. -/
theorem nativeXiEEPLegalHierarchy_reflection
    (σ τ : ℝ) :
    nativeXiEEPLegalHierarchy
        (reflectedSigma σ) (-τ) =
      nativeXiEEPLegalHierarchy σ τ := by
  rw [nativeXiEEPLegalHierarchy,
    nativeXiEEPLegalHierarchy,
    nativeXiEEP_reflection]

end

end NativeCompletedXiEEP
end AnalyticEEP
end HatHull
end EEPRH
