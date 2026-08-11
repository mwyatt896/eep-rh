import EEPRH.AnalyticEEP.NativeBilateralThetaCAPSeam
import EEPRH.AnalyticEEP.NativeCenteredThetaGaugePencil
import EEPRH.AnalyticEEP.NativeClassicalXiGlobalAgreement

/-!
# The full-scale Euler--theta CAP pencil

This module repairs the premature root projection in
`NativeIntrinsicEulerCenteredPencil`.  The spectral mode is retained as a
function of logarithmic Hat scale before it is placed in a positive Hilbert
carrier.  Its two CAP channels are the lower and upper theta completions.

The construction has two deliberately separate layers.

1. `fullScaleEulerThetaMode` is the concrete, parameter-shaped profile.  Its
   evaluation at a scale cut is exactly the bilateral CAP seam, and the
   Hedenmalm differential pencil equation holds pointwise under the explicit
   analytic laws.
2. `FullScaleEulerThetaHilbertCompletion` completes that *same* profile into
   a positive Hilbert carrier.  The completion map is injective and the mode
   of the resulting centered pencil is defined from it; it cannot be replaced
   by the old two-scalar root amplitude.

This dependency inversion fixes the carrier error.  It does not manufacture
the remaining global Hilbert theorem: an inhabitant must still prove that the
completed gauged generator is symmetric and that no closed theta mode is
collapsed.  Those are visible fields rather than hidden assumptions.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFullScaleEulerThetaPencil

open NativeBilateralThetaCAPSeam
open NativeCenteredThetaGaugePencil
open NativeHedenmalmThetaGaugeCandidate
open NativeChiralCAPPositiveMetric
open NativeCompletedXiEEP
open NativeClassicalXiGlobalAgreement
open NativeClassicalEulerAgreement

noncomputable section

/-! ## The concrete parameter-shaped CAP profile -/

/-- One complex amplitude at every logarithmic Hat scale. -/
abbrev FullScaleThetaProfile := ℝ → ℂ

/-- The lower/upper CAP channels before any root or boundary projection. -/
abbrev FullScaleThetaCAPMode := Fin 2 → FullScaleThetaProfile

/-- Four positive chiral CAP channels, still retaining every scale. -/
abbrev FullScaleThetaPositiveProfile := Fin 4 → FullScaleThetaProfile

/--
The native full-scale Euler--theta mode.  Channel zero is propagated from
`-∞`; channel one is propagated backward from `+∞`.
-/
def fullScaleEulerThetaMode
    (sigma tau : ℝ) : FullScaleThetaCAPMode :=
  ![
    centeredThetaMode (centeredSpectralParameter sigma tau),
    centeredThetaUpperMode (centeredSpectralParameter sigma tau)
  ]

/-- Evaluation at one scale cut.  This is intentionally a projection used
only after the full profile has been constructed. -/
def fullScaleCutEvaluation
    (x : ℝ) : FullScaleThetaCAPMode →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := fun profile channel => profile channel x
  map_add' := by
    intro left right
    rfl
  map_smul' := by
    intro scalar profile
    rfl

/-- Every cut of the full profile is exactly the previously constructed
bilateral theta seam. -/
theorem fullScaleCutEvaluation_mode
    (sigma tau x : ℝ) :
    fullScaleCutEvaluation x
        (fullScaleEulerThetaMode sigma tau) =
      bilateralThetaCAPState
        (centeredSpectralParameter sigma tau) x := by
  funext channel
  fin_cases channel <;>
    rfl

/-- The positive CAP embedding applied pointwise at every logarithmic scale. -/
def fullScaleCAPPositiveEmbedding :
    FullScaleThetaCAPMode →ₗ[ℂ]
      FullScaleThetaPositiveProfile where
  toFun := fun profile channel x =>
    capPositiveEmbeddingComplex
      (fun source => profile source x) channel
  map_add' := by
    intro left right
    funext channel x
    fin_cases channel
    · change
        (left 0 x + right 0 x) +
            (left 1 x + right 1 x) =
          (left 0 x + left 1 x) +
            (right 0 x + right 1 x)
      ring
    · change
        (left 0 x + right 0 x) +
            (left 1 x + right 1 x) =
          (left 0 x + left 1 x) +
            (right 0 x + right 1 x)
      ring
    · rfl
    · rfl
  map_smul' := by
    intro scalar profile
    funext channel x
    fin_cases channel
    · change
        scalar * profile 0 x + scalar * profile 1 x =
          scalar * (profile 0 x + profile 1 x)
      ring
    · change
        scalar * profile 0 x + scalar * profile 1 x =
          scalar * (profile 0 x + profile 1 x)
      ring
    · rfl
    · rfl

/-- The full-scale positive CAP embedding loses no lower/upper profile. -/
theorem fullScaleCAPPositiveEmbedding_injective :
    Function.Injective fullScaleCAPPositiveEmbedding := by
  intro left right heq
  funext channel x
  fin_cases channel
  · have hcoordinate := congrFun (congrFun heq 2) x
    simpa [fullScaleCAPPositiveEmbedding,
      capPositiveEmbeddingComplex] using hcoordinate
  · have hcoordinate := congrFun (congrFun heq 3) x
    simpa [fullScaleCAPPositiveEmbedding,
      capPositiveEmbeddingComplex] using hcoordinate

/-- The positive four-channel representative is obtained only after the
complete lower/upper scale profile exists. -/
def fullScaleEulerThetaPositiveMode
    (sigma tau : ℝ) : FullScaleThetaPositiveProfile :=
  fullScaleCAPPositiveEmbedding
    (fullScaleEulerThetaMode sigma tau)

theorem fullScaleEulerThetaPositiveMode_apply
    (sigma tau x : ℝ) :
    (fun channel =>
      fullScaleEulerThetaPositiveMode sigma tau channel x) =
      bilateralThetaPositiveState
        (centeredSpectralParameter sigma tau) x := by
  funext channel
  fin_cases channel <;>
    simp [fullScaleEulerThetaPositiveMode,
      fullScaleCAPPositiveEmbedding,
      fullScaleEulerThetaMode,
      bilateralThetaPositiveState,
      bilateralThetaCAPState,
      capPositiveEmbeddingComplex]

/-! ## The differential Fold/gauge law holds before completion -/

/-- Apply the theta gauge independently to both full-scale CAP channels. -/
def fullScaleThetaGauge
    (profile : FullScaleThetaCAPMode) : FullScaleThetaCAPMode :=
  fun channel => centeredThetaGauge (profile channel)

/-- Apply logarithmic momentum and then the theta gauge in each channel. -/
def fullScaleThetaGaugedGenerator
    (profile : FullScaleThetaCAPMode) : FullScaleThetaCAPMode :=
  fun channel =>
    centeredThetaGauge
      (multiplicativeMomentum (profile channel))

/-- The full, unprojected profile version of the centered pencil equation. -/
def IsFullScaleCenteredThetaMode
    (alpha : ℂ)
    (profile : FullScaleThetaCAPMode) : Prop :=
  fullScaleThetaGaugedGenerator profile +
      alpha • fullScaleThetaGauge profile = 0

/-- A native Xi zero is the same centered Xi zero used by the theta profile. -/
theorem centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    centeredXiEEP (centeredSpectralParameter sigma tau) = 0 := by
  rw [centeredXiEEP_centeredSpectralParameter]
  have hnative :=
    nativeXiEEP_eq_complexToNativePhase_eepXi sigma tau
  rw [hzero] at hnative
  apply ClassicalAnalyticLegalHierarchyState.complexToNativePhase_injective
  simpa [NativeClassicalEulerAgreement.classicalSpectralPoint, mul_comm]
    using hnative.symm

/--
At a native Xi zero, the concrete lower and upper profiles coincide and both
satisfy the differential theta pencil at *every* logarithmic scale.  This is
the functional equation that the scalar-root carrier had erased.
-/
theorem fullScaleEulerThetaMode_equation
    (laws : CenteredThetaGaugeAnalyticLaws)
    (integrable : ∀ alpha : ℂ,
      CenteredThetaMellinIntegrable alpha)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    IsFullScaleCenteredThetaMode
      (centeredSpectralParameter sigma tau)
      (fullScaleEulerThetaMode sigma tau) := by
  let alpha := centeredSpectralParameter sigma tau
  have hcentered : centeredXiEEP alpha = 0 := by
    exact centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  have hclosed : ∀ x : ℝ,
      centeredThetaMode alpha x =
        centeredThetaUpperMode alpha x := by
    intro x
    exact
      (lowerMode_eq_upperMode_iff_centeredXi_eq_zero
        laws alpha (integrable alpha) x).mpr hcentered
  funext channel x
  fin_cases channel
  · exact laws.pencil_equation alpha x
  · change
      centeredThetaGauge
          (multiplicativeMomentum
            (centeredThetaUpperMode alpha)) x +
        alpha * centeredThetaGauge
          (centeredThetaUpperMode alpha) x = 0
    have hfun :
        centeredThetaUpperMode alpha =
          centeredThetaMode alpha := by
      funext y
      exact (hclosed y).symm
    rw [hfun]
    exact laws.pencil_equation alpha x

/-! ## Completion without premature boundary projection -/

/--
A positive Hilbert completion of the concrete full-scale profile.

The mode is not a field: it is definitionally the image of
`fullScaleEulerThetaMode` under the injective completion map.  The two fields
at the end are exactly the remaining global analytic statements.
-/
structure FullScaleEulerThetaHilbertCompletion where
  Domain : Type*
  addCommGroup : AddCommGroup Domain
  module : Module ℂ Domain
  Carrier : Type*
  normedAddCommGroup : NormedAddCommGroup Carrier
  innerProductSpace : InnerProductSpace ℂ Carrier
  completeProfile : FullScaleThetaCAPMode →ₗ[ℂ] Domain
  completeProfile_injective : Function.Injective completeProfile
  completePositiveProfile :
    FullScaleThetaPositiveProfile →ₗ[ℂ] Carrier
  completePositiveProfile_injective :
    Function.Injective completePositiveProfile
  gauge : Domain →ₗ[ℂ] Carrier
  gaugedGenerator : Domain →ₗ[ℂ] Carrier
  gauge_intertwines_CAP :
    gauge.comp completeProfile =
      completePositiveProfile.comp
        fullScaleCAPPositiveEmbedding
  mode_nonzero :
    ∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        fullScaleEulerThetaMode sigma tau ≠ 0
  mode_equation :
    ∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        IsCenteredPencilMode gauge gaugedGenerator
          (centeredSpectralParameter sigma tau)
          (completeProfile
            (fullScaleEulerThetaMode sigma tau))
  symmetric :
    @IsSymmetricCenteredPencil Domain Carrier
      addCommGroup module normedAddCommGroup innerProductSpace
      gauge gaugedGenerator

attribute [instance]
  FullScaleEulerThetaHilbertCompletion.addCommGroup
  FullScaleEulerThetaHilbertCompletion.module
  FullScaleEulerThetaHilbertCompletion.normedAddCommGroup
  FullScaleEulerThetaHilbertCompletion.innerProductSpace

/-- Forget only the construction history, not the scale profile, to obtain
the general centered pencil interface. -/
def FullScaleEulerThetaHilbertCompletion.toCenteredThetaCAPPencil
    (completion : FullScaleEulerThetaHilbertCompletion) :
    CenteredThetaCAPPencil where
  Domain := completion.Domain
  addCommGroup := completion.addCommGroup
  module := completion.module
  Carrier := completion.Carrier
  normedAddCommGroup := completion.normedAddCommGroup
  innerProductSpace := completion.innerProductSpace
  gauge := completion.gauge
  gaugedGenerator := completion.gaugedGenerator
  mode := fun sigma tau =>
    completion.completeProfile
      (fullScaleEulerThetaMode sigma tau)
  mode_equation := completion.mode_equation
  visible_nonzero := by
    intro sigma tau hzero hgauge
    have hintertwines := congrArg
      (fun operator =>
        operator (fullScaleEulerThetaMode sigma tau))
      completion.gauge_intertwines_CAP
    have hpositive :
        completion.completePositiveProfile
          (fullScaleCAPPositiveEmbedding
            (fullScaleEulerThetaMode sigma tau)) = 0 := by
      simpa [hgauge] using hintertwines.symm
    have hpositiveZero :
        fullScaleCAPPositiveEmbedding
          (fullScaleEulerThetaMode sigma tau) = 0 := by
      apply completion.completePositiveProfile_injective
      simpa using hpositive
    have hprofileZero :
        fullScaleEulerThetaMode sigma tau = 0 := by
      apply fullScaleCAPPositiveEmbedding_injective
      simpa using hpositiveZero
    exact completion.mode_nonzero sigma tau hzero hprofileZero
  symmetric := completion.symmetric

/-- The repaired full-profile completion implies the native critical line. -/
theorem FullScaleEulerThetaHilbertCompletion.nativeXiCriticalLine
    (completion : FullScaleEulerThetaHilbertCompletion) :
    NativeRiemannReduction.NativeXiCriticalLineLaw :=
  completion.toCenteredThetaCAPPencil.nativeXiCriticalLine

/-- The repaired full-profile completion implies Mathlib's exact RH. -/
theorem FullScaleEulerThetaHilbertCompletion.riemannHypothesis
    (completion : FullScaleEulerThetaHilbertCompletion) :
    RiemannHypothesis :=
  completion.toCenteredThetaCAPPencil.riemannHypothesis

end

end NativeFullScaleEulerThetaPencil
end AnalyticEEP
end HatHull
end EEPRH
