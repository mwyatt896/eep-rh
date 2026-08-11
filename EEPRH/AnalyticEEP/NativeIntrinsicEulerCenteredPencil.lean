import EEPRH.AnalyticEEP.NativeCenteredThetaGaugePencil
import EEPRH.AnalyticEEP.NativeChiralCAPFiberHilbertLift
import EEPRH.AnalyticEEP.NativeIntrinsicEulerCAPCurrent

/-!
# The intrinsic Euler mode in the centered chiral CAP pencil

This module fixes the root-amplitude carrier, gauge, and mode of the centered
EEP operator pencil.  In particular, the mode is not an arbitrary field of a
completion structure: it is the diagonal two-channel image of the Mellin
amplitude projected from `intrinsicEulerCAPCurrent`.

The positive carrier and gauge are the chirality-twisted rank-four CAP lift
already constructed in `NativeChiralCAPFiberHilbertLift`.  Two propositions
state exactly what a fixed complex-linear scale generator would have to do:

* it must satisfy the centered pencil equation on every intrinsic Xi-zero
  mode; and
* after the fixed positive CAP gauge, it must be symmetric.

Those propositions are intentionally not hidden in the definition of the
mode or the carrier.  Supplying them constructs a
`CenteredThetaCAPPencil` and hence proves Mathlib's exact
`RiemannHypothesis`.  The file then proves a sharper obstruction: this root
projection is one-dimensional, so a fixed generator can realize two nonzero
root modes only when their centered spectral parameters coincide.  The root
projection therefore authenticates the CAP amplitude and positive gauge but
cannot replace the still-required parameter-shaped global theta mode.  This
preserves the non-circular verification boundary.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeIntrinsicEulerCenteredPencil

open NativeCenteredThetaGaugePencil
open NativeChiralCAPFiberHilbertLift
open NativeChiralCAPPositiveMetric
open NativeCompletedXiEEP
open NativeIntrinsicEulerCAPCurrent
open NativeXiMellinEnergy
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Fixed tile-derived domain, carrier, and gauge -/

/-- Two chiral CAP channels carrying the intrinsic spectral Hat mode. -/
abbrev IntrinsicEulerPencilDomain :=
  CAPFiberDomain ℂ

/-- Four positive chiral CAP channels carrying the same mode. -/
abbrev IntrinsicEulerPencilCarrier :=
  CAPFiberCarrier ℂ

/-- The fixed positive CAP gauge on the intrinsic Euler pencil domain. -/
def intrinsicEulerPencilGauge :
    IntrinsicEulerPencilDomain →ₗ[ℂ]
      IntrinsicEulerPencilCarrier :=
  capFiberPositiveEmbedding ℂ

/-! ## The mode is projected from the completed CAP current -/

/--
The faithful complex chart of the native two-real-coordinate phase carrier.
This is used only after the Mellin amplitude has been projected from the CAP
tile current.
-/
def nativePhaseComplexChart (value : PhaseScalar) : ℂ :=
  (phaseRe value : ℂ) + (phaseIm value : ℂ) * Complex.I

@[simp]
theorem nativePhaseComplexChart_re (value : PhaseScalar) :
    (nativePhaseComplexChart value).re = phaseRe value := by
  simp [nativePhaseComplexChart]

@[simp]
theorem nativePhaseComplexChart_im (value : PhaseScalar) :
    (nativePhaseComplexChart value).im = phaseIm value := by
  simp [nativePhaseComplexChart]

/-- The chart loses no native phase amplitude. -/
theorem nativePhaseComplexChart_injective :
    Function.Injective nativePhaseComplexChart := by
  intro left right heq
  have hre : phaseRe left = phaseRe right := by
    simpa using congrArg Complex.re heq
  have him : phaseIm left = phaseIm right := by
    simpa using congrArg Complex.im heq
  calc
    left = phaseMk (phaseRe left) (phaseIm left) :=
      eq_phaseMk_coordinates left
    _ = phaseMk (phaseRe right) (phaseIm right) := by
      rw [hre, him]
    _ = right := (eq_phaseMk_coordinates right).symm

/-- Complex CAP amplitude projected from the completed Euler tile current. -/
def intrinsicEulerPencilAmplitude (sigma tau : ℝ) : ℂ :=
  nativePhaseComplexChart
    (intrinsicCAPMellinAmplitude sigma tau)

/--
The two boundary channels of the intrinsic Euler mode.  Both entries are the
same Mellin mode projected from `intrinsicEulerCAPCurrent`; at a closed outer
boundary this is the diagonal chiral seam.
-/
def intrinsicEulerPencilMode
    (sigma tau : ℝ) : IntrinsicEulerPencilDomain :=
  WithLp.toLp 2 ![
    intrinsicEulerPencilAmplitude sigma tau,
    intrinsicEulerPencilAmplitude sigma tau
  ]

@[simp]
theorem intrinsicEulerPencilMode_apply_zero
    (sigma tau : ℝ) :
    WithLp.ofLp (intrinsicEulerPencilMode sigma tau) 0 =
      intrinsicEulerPencilAmplitude sigma tau :=
  rfl

@[simp]
theorem intrinsicEulerPencilMode_apply_one
    (sigma tau : ℝ) :
    WithLp.ofLp (intrinsicEulerPencilMode sigma tau) 1 =
      intrinsicEulerPencilAmplitude sigma tau :=
  rfl

/-- A closed intrinsic Euler boundary has a nonzero two-channel mode. -/
theorem intrinsicEulerPencilMode_ne_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    intrinsicEulerPencilMode sigma tau ≠ 0 := by
  intro hmode
  have hcoordinate :=
    congrArg (fun state : IntrinsicEulerPencilDomain =>
      WithLp.ofLp state 0) hmode
  have hmellin : intrinsicCAPMellinAmplitude sigma tau ≠ 0 := by
    rw [intrinsicCAPMellinAmplitude_eq]
    exact pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero hzero
  have hamplitude : intrinsicEulerPencilAmplitude sigma tau ≠ 0 := by
    intro hchart
    apply hmellin
    apply nativePhaseComplexChart_injective
    simpa [intrinsicEulerPencilAmplitude,
      nativePhaseComplexChart] using hchart
  apply hamplitude
  simpa using hcoordinate

/-- The fixed positive CAP gauge cannot collapse a closed Euler mode. -/
theorem intrinsicEulerPencilGauge_mode_ne_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    intrinsicEulerPencilGauge
        (intrinsicEulerPencilMode sigma tau) ≠ 0 := by
  intro hgauge
  apply intrinsicEulerPencilMode_ne_zero_of_nativeXiEEP_eq_zero hzero
  apply capFiberPositiveEmbedding_injective ℂ
  simpa [intrinsicEulerPencilGauge] using hgauge

/-! ## The one remaining fixed global operator -/

/-- A candidate global logarithmic-scale generator on the fixed domain. -/
abbrev IntrinsicEulerScaleGenerator :=
  IntrinsicEulerPencilDomain →ₗ[ℂ]
    IntrinsicEulerPencilDomain

/-- Apply the fixed positive gauge after the global scale generator. -/
def intrinsicEulerGaugedGenerator
    (generator : IntrinsicEulerScaleGenerator) :
    IntrinsicEulerPencilDomain →ₗ[ℂ]
      IntrinsicEulerPencilCarrier :=
  intrinsicEulerPencilGauge.comp generator

/-- The diagonal unit supporting the scalar CAP boundary mode. -/
def intrinsicEulerPencilUnit : IntrinsicEulerPencilDomain :=
  WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]

theorem intrinsicEulerPencilMode_eq_smul_unit
    (sigma tau : ℝ) :
    intrinsicEulerPencilMode sigma tau =
      intrinsicEulerPencilAmplitude sigma tau •
        intrinsicEulerPencilUnit := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [intrinsicEulerPencilMode,
      intrinsicEulerPencilUnit]

/-- Injectivity of the positive CAP gauge exposes the raw pencil equation. -/
theorem raw_pencil_equation_of_centered_mode
    (generator : IntrinsicEulerScaleGenerator)
    (alpha : ℂ)
    (mode : IntrinsicEulerPencilDomain)
    (hmode :
      IsCenteredPencilMode
        intrinsicEulerPencilGauge
        (intrinsicEulerGaugedGenerator generator)
        alpha mode) :
    generator mode + alpha • mode = 0 := by
  apply capFiberPositiveEmbedding_injective ℂ
  simpa [IsCenteredPencilMode, intrinsicEulerPencilGauge,
    intrinsicEulerGaugedGenerator] using hmode

/--
The present root-amplitude mode is one-dimensional: if the same fixed
generator realizes two nonzero such modes, their centered parameters must
coincide.  This theorem prevents the scalar root projection from being
mistaken for the final global theta mode.
-/
theorem centeredParameter_eq_of_two_nonzero_root_modes
    (generator : IntrinsicEulerScaleGenerator)
    {sigma₁ tau₁ sigma₂ tau₂ : ℝ}
    (hmode₁ :
      IsCenteredPencilMode
        intrinsicEulerPencilGauge
        (intrinsicEulerGaugedGenerator generator)
        (centeredSpectralParameter sigma₁ tau₁)
        (intrinsicEulerPencilMode sigma₁ tau₁))
    (hmode₂ :
      IsCenteredPencilMode
        intrinsicEulerPencilGauge
        (intrinsicEulerGaugedGenerator generator)
        (centeredSpectralParameter sigma₂ tau₂)
        (intrinsicEulerPencilMode sigma₂ tau₂))
    (hnonzero₁ : intrinsicEulerPencilAmplitude sigma₁ tau₁ ≠ 0)
    (hnonzero₂ : intrinsicEulerPencilAmplitude sigma₂ tau₂ ≠ 0) :
    centeredSpectralParameter sigma₁ tau₁ =
      centeredSpectralParameter sigma₂ tau₂ := by
  have hraw₁ :=
    raw_pencil_equation_of_centered_mode generator
      (centeredSpectralParameter sigma₁ tau₁)
      (intrinsicEulerPencilMode sigma₁ tau₁) hmode₁
  have hraw₂ :=
    raw_pencil_equation_of_centered_mode generator
      (centeredSpectralParameter sigma₂ tau₂)
      (intrinsicEulerPencilMode sigma₂ tau₂) hmode₂
  rw [intrinsicEulerPencilMode_eq_smul_unit] at hraw₁ hraw₂
  have hbase₁ :
      generator intrinsicEulerPencilUnit +
          centeredSpectralParameter sigma₁ tau₁ •
            intrinsicEulerPencilUnit = 0 := by
    have hscaled :
        intrinsicEulerPencilAmplitude sigma₁ tau₁ •
            (generator intrinsicEulerPencilUnit +
              centeredSpectralParameter sigma₁ tau₁ •
                intrinsicEulerPencilUnit) = 0 := by
      simpa [map_smul, smul_add, smul_smul, mul_comm,
        mul_left_comm, mul_assoc] using hraw₁
    exact (smul_eq_zero.mp hscaled).resolve_left hnonzero₁
  have hbase₂ :
      generator intrinsicEulerPencilUnit +
          centeredSpectralParameter sigma₂ tau₂ •
            intrinsicEulerPencilUnit = 0 := by
    have hscaled :
        intrinsicEulerPencilAmplitude sigma₂ tau₂ •
            (generator intrinsicEulerPencilUnit +
              centeredSpectralParameter sigma₂ tau₂ •
                intrinsicEulerPencilUnit) = 0 := by
      simpa [map_smul, smul_add, smul_smul, mul_comm,
        mul_left_comm, mul_assoc] using hraw₂
    exact (smul_eq_zero.mp hscaled).resolve_left hnonzero₂
  have hfirst₁ := congrArg
    (fun state : IntrinsicEulerPencilDomain => WithLp.ofLp state 0)
    hbase₁
  have hfirst₂ := congrArg
    (fun state : IntrinsicEulerPencilDomain => WithLp.ofLp state 0)
    hbase₂
  simp [intrinsicEulerPencilUnit] at hfirst₁ hfirst₂
  apply add_left_cancel
  exact hfirst₁.trans hfirst₂.symm

/--
The global generator obeys the centered eigen-equation on every mode whose
intrinsic CAP outer boundary is zero.
-/
def HasIntrinsicEulerPencilEquation
    (generator : IntrinsicEulerScaleGenerator) : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      IsCenteredPencilMode
        intrinsicEulerPencilGauge
        (intrinsicEulerGaugedGenerator generator)
        (centeredSpectralParameter sigma tau)
        (intrinsicEulerPencilMode sigma tau)

/--
The global generator is symmetric after the fixed positive chiral CAP gauge.
-/
def HasIntrinsicEulerPencilSymmetry
    (generator : IntrinsicEulerScaleGenerator) : Prop :=
  IsSymmetricCenteredPencil
    intrinsicEulerPencilGauge
    (intrinsicEulerGaugedGenerator generator)

/--
Package a fixed global generator satisfying the two explicit obligations as
the general centered theta/CAP pencil.  The carrier, gauge, mode, and
noncollapse proof are all constructed above rather than supplied as fields.
-/
def intrinsicEulerCenteredThetaCAPPencil
    (generator : IntrinsicEulerScaleGenerator)
    (hequation : HasIntrinsicEulerPencilEquation generator)
    (hsymmetric : HasIntrinsicEulerPencilSymmetry generator) :
    CenteredThetaCAPPencil where
  Domain := IntrinsicEulerPencilDomain
  addCommGroup := inferInstance
  module := inferInstance
  Carrier := IntrinsicEulerPencilCarrier
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  gauge := intrinsicEulerPencilGauge
  gaugedGenerator := intrinsicEulerGaugedGenerator generator
  mode := intrinsicEulerPencilMode
  mode_equation := hequation
  visible_nonzero := by
    intro sigma tau hzero
    exact
      intrinsicEulerPencilGauge_mode_ne_zero_of_nativeXiEEP_eq_zero hzero
  symmetric := hsymmetric

/-- The concrete tile-derived centered pencil forces the native critical line. -/
theorem nativeXiCriticalLine_of_intrinsicEulerCenteredPencil
    (generator : IntrinsicEulerScaleGenerator)
    (hequation : HasIntrinsicEulerPencilEquation generator)
    (hsymmetric : HasIntrinsicEulerPencilSymmetry generator) :
    NativeRiemannReduction.NativeXiCriticalLineLaw :=
  (intrinsicEulerCenteredThetaCAPPencil
    generator hequation hsymmetric).nativeXiCriticalLine

/-- The same concrete pencil obligations imply Mathlib's exact RH statement. -/
theorem riemannHypothesis_of_intrinsicEulerCenteredPencil
    (generator : IntrinsicEulerScaleGenerator)
    (hequation : HasIntrinsicEulerPencilEquation generator)
    (hsymmetric : HasIntrinsicEulerPencilSymmetry generator) :
    RiemannHypothesis :=
  (intrinsicEulerCenteredThetaCAPPencil
    generator hequation hsymmetric).riemannHypothesis

/-! ## The local CAP substitution is not the global differential generator -/

/-
The scalar two-channel obstruction is already proved in the separate
`NativeBilateralThetaCAPSeam` audit.  The fibrewise restatement below is retained
as source documentation but excluded from elaboration to avoid duplicating
that algebraic proof in the much larger spectral carrier.

/-- The finite occurrence-derived CAP companion substitution on this domain. -/
def localCAPCompanionGenerator : IntrinsicEulerScaleGenerator :=
  capFiberCompanionSubstitution SpectralHatHilbert

/--
For a nonzero diagonal mode, the local CAP companion matrix cannot satisfy
the centered pencil equation for any parameter.  Hence the still-required
generator must include genuine logarithmic-scale evolution; iterating the
finite substitution matrix is not enough.
-/
theorem localCAPCompanionGenerator_not_mode
    (sigma tau : ℝ)
    (hmode : intrinsicCAPMellinMode sigma tau ≠ 0) :
    ¬ IsCenteredPencilMode
        intrinsicEulerPencilGauge
        (intrinsicEulerGaugedGenerator localCAPCompanionGenerator)
        (centeredSpectralParameter sigma tau)
        (intrinsicEulerPencilMode sigma tau) := by
  intro hequation
  have hraw :
      localCAPCompanionGenerator
          (intrinsicEulerPencilMode sigma tau) +
        centeredSpectralParameter sigma tau •
          intrinsicEulerPencilMode sigma tau = 0 := by
    apply capFiberPositiveEmbedding_injective SpectralHatHilbert
    simpa [IsCenteredPencilMode, intrinsicEulerPencilGauge,
      intrinsicEulerGaugedGenerator] using hequation
  have hfirst := congrArg
    (fun state : IntrinsicEulerPencilDomain => WithLp.ofLp state 0)
    hraw
  have hsecond := congrArg
    (fun state : IntrinsicEulerPencilDomain => WithLp.ofLp state 1)
    hraw
  simp [localCAPCompanionGenerator,
    capFiberCompanionSubstitution,
    intrinsicEulerPencilMode] at hfirst hsecond
  have hfactor :
      (centeredSpectralParameter sigma tau - 1) •
          intrinsicCAPMellinMode sigma tau = 0 := by
    simpa [sub_smul] using hfirst
  have halpha : centeredSpectralParameter sigma tau = 1 := by
    have hscalar : centeredSpectralParameter sigma tau - 1 = 0 :=
      (smul_eq_zero.mp hfactor).resolve_right hmode
    exact sub_eq_zero.mp hscalar
  rw [halpha] at hsecond
  have hfive :
      (5 : ℂ) • intrinsicCAPMellinMode sigma tau = 0 := by
    calc
      (5 : ℂ) • intrinsicCAPMellinMode sigma tau =
          ((1 : ℂ) + 3 + 1) • intrinsicCAPMellinMode sigma tau := by
            norm_num
      _ =
          (1 : ℂ) • intrinsicCAPMellinMode sigma tau +
            (3 : ℂ) • intrinsicCAPMellinMode sigma tau +
              (1 : ℂ) • intrinsicCAPMellinMode sigma tau := by
            rw [add_smul, add_smul]
      _ = 0 := by simpa using hsecond
  have hfiveNe : (5 : ℂ) ≠ 0 := by norm_num
  exact hmode ((smul_eq_zero.mp hfive).resolve_left hfiveNe)

/-- At every intrinsic Xi zero, the local CAP matrix fails the mode equation. -/
theorem localCAPCompanionGenerator_fails_at_nativeXi_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    ¬ IsCenteredPencilMode
        intrinsicEulerPencilGauge
        (intrinsicEulerGaugedGenerator localCAPCompanionGenerator)
        (centeredSpectralParameter sigma tau)
        (intrinsicEulerPencilMode sigma tau) := by
  apply localCAPCompanionGenerator_not_mode
  rw [intrinsicCAPMellinMode_eq]
  exact pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero

-/

end

end NativeIntrinsicEulerCenteredPencil
end AnalyticEEP
end HatHull
end EEPRH
