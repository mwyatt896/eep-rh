import EEPRH.AnalyticEEP.NativeXiMellinMultiscaleMarkedMode
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary
import EEPRH.AnalyticEEP.NativeHatThetaChannelStateStrict

/-!
# Boundary ledger for the multiscale marked Xi--Mellin mode

The depth-zero marked Mellin probe is expelled completely by one forward
scale shift.  The damped multiscale probe constructed in
`NativeXiMellinMultiscaleMarkedMode` behaves differently: its depth-zero
coefficient exits through the marked scale-`-1` boundary, while its
positive-depth tail remains in the one-sided marked carrier.

This file proves the exact decomposition, compression, orthogonality, and
Pythagorean energy ledger for that multiscale mode.  It also computes the
precise contractivity test seen after compression.  That test is controlled
by a tail-to-input norm ratio and is therefore weaker than the full
boundary-inclusive half-plane test.

No arithmetic selection premise is introduced and no Riemann-hypothesis
conclusion is asserted.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinMultiscaleBoundaryLedger

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeSpectralHatCoupling
open NativeHatThetaChannelHilbert
open NativeSpectralHatMarkedCompression
open NativeCriticalStripDependency
open NativeXiMellinEnergy
open NativeXiMellinMarkedMode
open NativeXiMellinMultiscaleMarkedMode
open NativeXiMellinSelectionBoundary
open NativeCompletedXiEEP
open NativeHatThetaChannelStateStrict

noncomputable section

/-! ## Phase action and deflation -/

/-- Exact inner product of two paired one-sided theta states. -/
theorem inner_spectralThetaMk
    (a b c d : HatThetaChannelHilbert) :
    inner ℝ
        (spectralThetaMk a b)
        (spectralThetaMk c d) =
      inner ℝ a c + inner ℝ b d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [spectralThetaMk]

/-- Exact norm-square scaling of native phase action on paired theta states. -/
theorem norm_sq_spectralThetaAction
    (value : PhaseScalar)
    (state : SpectralThetaChannelHilbert) :
    ‖spectralThetaAction value state‖ ^ 2 =
      (phaseRe value ^ 2 + phaseIm value ^ 2) *
        ‖state‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [eq_spectralThetaMk_channels state]
  simp only [spectralThetaAction,
    spectralThetaRe_mk, spectralThetaIm_mk]
  repeat rw [inner_spectralThetaMk]
  simp only [inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

/-- Exact norm scaling of native phase action on paired theta states. -/
theorem norm_spectralThetaAction
    (value : PhaseScalar)
    (state : SpectralThetaChannelHilbert) :
    ‖spectralThetaAction value state‖ =
      phaseEuclideanModulus value * ‖state‖ := by
  apply
    (sq_eq_sq₀
      (norm_nonneg _)
      (mul_nonneg
        (phaseEuclideanModulus_nonneg value)
        (norm_nonneg _))).mp
  rw [norm_sq_spectralThetaAction,
    mul_pow, phaseEuclideanModulus]
  congr 1
  exact
    (Real.sq_sqrt
      (add_nonneg
        (sq_nonneg (phaseRe value))
        (sq_nonneg (phaseIm value)))).symm

/-- Coordinatewise one-sided deflation commutes with native phase action. -/
theorem spectralThetaDeflation_spectralThetaAction
    (value : PhaseScalar)
    (state : SpectralThetaChannelHilbert) :
    spectralThetaDeflation
        (spectralThetaAction value state) =
      spectralThetaAction value
        (spectralThetaDeflation state) := by
  apply spectralTheta_ext
  · change
      hatDeflationShift
          (phaseRe value • spectralThetaRe state -
            phaseIm value • spectralThetaIm state) =
        phaseRe value •
            hatDeflationShift (spectralThetaRe state) -
          phaseIm value •
            hatDeflationShift (spectralThetaIm state)
    exact map_sub _ _ _
  · change
      hatDeflationShift
          (phaseIm value • spectralThetaRe state +
            phaseRe value • spectralThetaIm state) =
        phaseIm value •
            hatDeflationShift (spectralThetaRe state) +
          phaseRe value •
            hatDeflationShift (spectralThetaIm state)
    exact map_add _ _ _

/-- A nonzero native phase has strictly positive Euclidean modulus. -/
theorem phaseEuclideanModulus_pos_of_ne_zero
    {value : PhaseScalar}
    (hvalue : value ≠ 0) :
    0 < phaseEuclideanModulus value := by
  rw [phaseEuclideanModulus]
  apply Real.sqrt_pos.2
  by_cases hre : phaseRe value = 0
  · have him : phaseIm value ≠ 0 := by
      intro him
      apply hvalue
      rw [eq_phaseMk_coordinates value, hre, him,
        phaseMk_zero]
    nlinarith [sq_pos_of_ne_zero him]
  · nlinarith [sq_pos_of_ne_zero hre]

/-! ## Exact norms of the concrete multiscale seed -/

/-- The real-channel spectral seed has exactly the scalar theta norm. -/
theorem norm_multiscaleSpectralThetaSeed
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    ‖multiscaleSpectralThetaSeed hq hqOne htime‖ =
      ‖multiscaleThetaSeed hq hqOne htime‖ := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [multiscaleSpectralThetaSeed,
    spectralThetaMk]

/-- Deflation of the real-channel spectral seed is the deflated scalar seed. -/
theorem spectralThetaDeflation_multiscaleSpectralThetaSeed
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    spectralThetaDeflation
        (multiscaleSpectralThetaSeed
          hq hqOne htime) =
      spectralThetaMk
        (hatDeflationShift
          (multiscaleThetaSeed hq hqOne htime))
        0 := by
  apply spectralTheta_ext
  · simp [spectralThetaDeflation,
      multiscaleSpectralThetaSeed]
  · change hatDeflationShift 0 = 0
    exact map_zero hatDeflationShift

/-- The spectral retained seed has exactly the scalar deflated-tail norm. -/
theorem norm_deflation_multiscaleSpectralThetaSeed
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    ‖spectralThetaDeflation
        (multiscaleSpectralThetaSeed
          hq hqOne htime)‖ =
      ‖hatDeflationShift
        (multiscaleThetaSeed hq hqOne htime)‖ := by
  rw [
    spectralThetaDeflation_multiscaleSpectralThetaSeed,
    PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [spectralThetaMk]

/-- Exact native phase scaling of the full multiscale Mellin theta mode. -/
theorem norm_markedPairedMellinMultiscaleThetaMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ‖ =
      phaseEuclideanModulus
          (pairedMellinIntegral σ τ) *
        ‖multiscaleThetaSeed hq hqOne htime‖ := by
  rw [markedPairedMellinMultiscaleThetaMode,
    markedPairedMellinThetaTransfer,
    norm_spectralThetaAction,
    norm_multiscaleSpectralThetaSeed]

/-! ## Names for the retained and escaped pieces -/

/-- The one-sided tail retained after one forward multiscale scale step. -/
def multiscaleMellinRetainedTail
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    SpectralThetaChannelHilbert :=
  spectralThetaDeflation
    (markedPairedMellinMultiscaleThetaMode
      hq hqOne htime σ τ)

/-- The depth-zero component expelled through marked scale `-1`. -/
def multiscaleMellinEscapedBoundary
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  spectralMarkedBoundary
    (markedPairedMellinMultiscaleThetaMode
      hq hqOne htime σ τ)

/-- Exact native phase scaling of the retained multiscale Mellin tail. -/
theorem norm_multiscaleMellinRetainedTail
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖multiscaleMellinRetainedTail
        hq hqOne htime σ τ‖ =
      phaseEuclideanModulus
          (pairedMellinIntegral σ τ) *
        ‖hatDeflationShift
          (multiscaleThetaSeed hq hqOne htime)‖ := by
  rw [multiscaleMellinRetainedTail,
    markedPairedMellinMultiscaleThetaMode,
    markedPairedMellinThetaTransfer,
    spectralThetaDeflation_spectralThetaAction,
    norm_spectralThetaAction,
    norm_deflation_multiscaleSpectralThetaSeed]

/-! ## Exact forward transport -/

/--
One native forward scale shift separates the multiscale Mellin mode into
its escaped depth-zero boundary and its embedded retained tail.
-/
theorem coupledHatScaleShift_multiscaleMellinMode_eq_boundary_add_tail
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    coupledHatScaleShiftOperator
        (markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ) =
      multiscaleMellinEscapedBoundary
          hq hqOne htime σ τ +
        spectralMarkedHalfspaceEmbedding
          (multiscaleMellinRetainedTail
            hq hqOne htime σ τ) := by
  rw [
    markedPairedMellinMultiscaleHatMode_eq_embedding,
    coupledHatScaleShift_embedding_boundary]
  rfl

/--
The parameter-weighted forward transfer has the same exact separation,
with both orthogonal pieces multiplied by the hierarchy multiplier.
-/
theorem spectralForwardHierarchyTransfer_multiscaleMellinMode_eq
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    spectralForwardHierarchyTransfer (σ, τ)
        (markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ) =
      hierarchyMultiplier (σ, τ) •
          multiscaleMellinEscapedBoundary
            hq hqOne htime σ τ +
        hierarchyMultiplier (σ, τ) •
          spectralMarkedHalfspaceEmbedding
            (multiscaleMellinRetainedTail
              hq hqOne htime σ τ) := by
  rw [
    spectralForwardHierarchyTransfer_apply]
  change
    hierarchyMultiplier (σ, τ) •
        coupledHatScaleShiftOperator
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ) =
      _
  rw [
    coupledHatScaleShift_multiscaleMellinMode_eq_boundary_add_tail,
    smul_add]

/-- Compression retains exactly the multiscale tail after one forward shift. -/
@[simp]
theorem compress_shift_multiscaleMellinMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (coupledHatScaleShiftOperator
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ)) =
      multiscaleMellinRetainedTail
        hq hqOne htime σ τ := by
  rw [
    coupledHatScaleShift_multiscaleMellinMode_eq_boundary_add_tail,
    map_add,
    multiscaleMellinEscapedBoundary,
    spectralMarkedHalfspaceCompression_boundary,
    spectralMarkedHalfspaceCompression_embedding,
    zero_add]

/--
Compression of the parameter-weighted forward transfer is exactly the
hierarchy multiplier times the retained tail.
-/
@[simp]
theorem compress_spectralForwardHierarchyTransfer_multiscaleMellinMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ)) =
      hierarchyMultiplier (σ, τ) •
        multiscaleMellinRetainedTail
          hq hqOne htime σ τ := by
  rw [
    spectralForwardHierarchyTransfer_multiscaleMellinMode_eq,
    map_add, map_smul, map_smul,
    multiscaleMellinEscapedBoundary,
    spectralMarkedHalfspaceCompression_boundary,
    spectralMarkedHalfspaceCompression_embedding,
    smul_zero, zero_add]

/-! ## Orthogonality and exact energy conservation -/

/-- The escaped boundary is orthogonal to the retained embedded tail. -/
theorem multiscaleMellinEscapedBoundary_orthogonal_retainedTail
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    inner ℝ
        (multiscaleMellinEscapedBoundary
          hq hqOne htime σ τ)
        (spectralMarkedHalfspaceEmbedding
          (multiscaleMellinRetainedTail
            hq hqOne htime σ τ)) =
      0 := by
  exact
    spectralMarkedBoundary_orthogonal_embedding
      (markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ)
      (multiscaleMellinRetainedTail
        hq hqOne htime σ τ)

/--
Exact incoming-energy ledger: the multiscale mode norm-square is the sum of
the escaped-boundary and retained-tail norm-squares.
-/
theorem norm_sq_multiscaleMellinMode_eq_boundary_add_tail
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ‖ ^ 2 =
      ‖multiscaleMellinEscapedBoundary
          hq hqOne htime σ τ‖ ^ 2 +
        ‖spectralMarkedHalfspaceEmbedding
          (multiscaleMellinRetainedTail
            hq hqOne htime σ τ)‖ ^ 2 := by
  rw [
    markedPairedMellinMultiscaleHatMode_eq_embedding]
  exact
    norm_sq_embedding_eq_boundary_add_deflation
      (markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ)

/-- The unweighted bilateral shift preserves the complete multiscale norm. -/
theorem norm_shift_multiscaleMellinMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖coupledHatScaleShiftOperator
        (markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ)‖ =
      ‖markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ‖ := by
  rw [coupledHatScaleShiftOperator_apply,
    norm_coupledHatScaleShiftAction]

/-! ## Exact compressed contractivity boundary -/

/-- Exact norm of the retained parameter-weighted output. -/
theorem norm_compress_spectralForwardHierarchyTransfer_multiscaleMellinMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ))‖ =
      hierarchyMultiplier (σ, τ) *
        ‖multiscaleMellinRetainedTail
          hq hqOne htime σ τ‖ := by
  rw [
    compress_spectralForwardHierarchyTransfer_multiscaleMellinMode,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos (σ, τ))]

/-- The full mode norm is exactly the norm of its theta representative. -/
theorem norm_multiscaleMellinMode_eq_theta
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ‖ =
      ‖markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ‖ := by
  rw [
    markedPairedMellinMultiscaleHatMode_eq_embedding,
    spectralMarkedHalfspaceEmbedding.norm_map]

/--
Exact compressed criterion.  Unlike the boundary-inclusive criterion, the
multiplier is charged only against the retained tail norm.
-/
theorem compressed_forward_contractivity_iff_weighted_tail
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ))‖ ≤
        ‖markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ‖ ↔
      hierarchyMultiplier (σ, τ) *
          ‖multiscaleMellinRetainedTail
            hq hqOne htime σ τ‖ ≤
        ‖markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ‖ := by
  rw [
    norm_compress_spectralForwardHierarchyTransfer_multiscaleMellinMode,
    norm_multiscaleMellinMode_eq_theta]

/-! ## Nonvacuity at a native Xi zero -/

/-- The native phase multiplier of a native Xi-zero Mellin mode is nonzero. -/
theorem pairedMellinIntegral_ne_zero_at_nativeXi_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    pairedMellinIntegral σ τ ≠ 0 :=
  pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero hXi

/-- At a native Xi zero, the retained multiscale tail has positive norm. -/
theorem norm_multiscaleMellinRetainedTail_pos_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    0 <
      ‖multiscaleMellinRetainedTail
        hq hqOne htime σ τ‖ := by
  rw [
    norm_multiscaleMellinRetainedTail]
  exact
    mul_pos
      (phaseEuclideanModulus_pos_of_ne_zero
        (pairedMellinIntegral_ne_zero_at_nativeXi_zero hXi))
      (norm_pos_iff.mpr
        (multiscaleThetaSeed_deflation_ne_zero
          hq hqOne htime))

/-- At a native Xi zero, the complete multiscale theta mode has positive norm. -/
theorem norm_markedPairedMellinMultiscaleThetaMode_pos_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    0 <
      ‖markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ‖ := by
  rw [
    norm_markedPairedMellinMultiscaleThetaMode]
  exact
    mul_pos
      (phaseEuclideanModulus_pos_of_ne_zero
        (pairedMellinIntegral_ne_zero_at_nativeXi_zero hXi))
      (norm_pos_iff.mpr
        (multiscaleThetaSeed_ne_zero
          hq hqOne htime))

/--
At a native Xi zero, the retained tail norm is strictly smaller than the
complete theta norm.  The missing norm is exactly the nonzero escaped
depth-zero boundary energy.
-/
theorem norm_multiscaleMellinRetainedTail_lt_theta_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ‖multiscaleMellinRetainedTail
        hq hqOne htime σ τ‖ <
      ‖markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ‖ := by
  rw [
    norm_multiscaleMellinRetainedTail,
    norm_markedPairedMellinMultiscaleThetaMode]
  apply mul_lt_mul_of_pos_left
  · simpa [multiscaleThetaSeed,
      hatDeflationShift_apply] using
      norm_leftShift_dampedCenteredOrbitThetaState_lt
        hq hqOne htime
  · exact
      phaseEuclideanModulus_pos_of_ne_zero
        (pairedMellinIntegral_ne_zero_at_nativeXi_zero hXi)

/-- The escaped boundary is genuinely nonzero at every native Xi zero. -/
theorem multiscaleMellinEscapedBoundary_ne_zero_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    multiscaleMellinEscapedBoundary
        hq hqOne htime σ τ ≠
      0 := by
  intro hboundary
  have hledger :=
    norm_sq_multiscaleMellinMode_eq_boundary_add_tail
      hq hqOne htime σ τ
  rw [hboundary, norm_zero, zero_pow (by norm_num),
    zero_add,
    spectralMarkedHalfspaceEmbedding.norm_map,
    norm_multiscaleMellinMode_eq_theta] at hledger
  have heq :
      ‖multiscaleMellinRetainedTail
          hq hqOne htime σ τ‖ =
        ‖markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ‖ := by
    nlinarith [
      norm_nonneg
        (multiscaleMellinRetainedTail
          hq hqOne htime σ τ),
      norm_nonneg
        (markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ)]
  exact
    (ne_of_lt
      (norm_multiscaleMellinRetainedTail_lt_theta_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi)) heq

/-! ## Exact ratio form and strict comparison with the full ledger -/

/--
Input-to-tail allowance exposed by marked compression.  It is defined only
from norms of the native multiscale theta state and its retained tail.
-/
def multiscaleMellinInputTailRatio
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ℝ :=
  ‖markedPairedMellinMultiscaleThetaMode
      hq hqOne htime σ τ‖ /
    ‖multiscaleMellinRetainedTail
      hq hqOne htime σ τ‖

/--
At a native Xi zero, compressed contractivity is exactly the condition that
the hierarchy multiplier not exceed the input-to-tail norm ratio.
-/
theorem compressed_forward_contractivity_iff_multiplier_le_inputTailRatio
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ))‖ ≤
        ‖markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ‖ ↔
      hierarchyMultiplier (σ, τ) ≤
        multiscaleMellinInputTailRatio
          hq hqOne htime σ τ := by
  rw [
    compressed_forward_contractivity_iff_weighted_tail]
  unfold multiscaleMellinInputTailRatio
  exact
    (le_div_iff₀
      (norm_multiscaleMellinRetainedTail_pos_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi)).symm

/--
The compressed allowance is strictly larger than one.  Consequently its
multiplier threshold is strictly weaker than the full boundary-inclusive
threshold `hierarchyMultiplier ≤ 1`.
-/
theorem one_lt_multiscaleMellinInputTailRatio_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    1 <
      multiscaleMellinInputTailRatio
        hq hqOne htime σ τ := by
  unfold multiscaleMellinInputTailRatio
  exact
    (one_lt_div
      (norm_multiscaleMellinRetainedTail_pos_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi)).2
      (norm_multiscaleMellinRetainedTail_lt_theta_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi)

/--
There is a nonempty interval of scalar multipliers strictly above the full
passivity threshold but strictly below the compressed threshold.
-/
theorem exists_multiplier_between_one_and_inputTailRatio
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ∃ multiplier : ℝ,
      1 < multiplier ∧
        multiplier <
          multiscaleMellinInputTailRatio
            hq hqOne htime σ τ := by
  let ratio :=
    multiscaleMellinInputTailRatio
      hq hqOne htime σ τ
  have hratio : 1 < ratio :=
    one_lt_multiscaleMellinInputTailRatio_of_nativeXiEEP_eq_zero
      hq hqOne htime hXi
  refine ⟨(1 + ratio) / 2, ?_, ?_⟩ <;>
    dsimp [ratio] at *
  · linarith
  · linarith

/--
Full boundary-inclusive contractivity implies compressed contractivity.
The converse is not supplied: the strict ratio theorem above records the
larger scalar threshold seen after the boundary is discarded.
-/
theorem compressed_contractivity_of_full_contractivity
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hfull :
      ‖spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ)‖ ≤
        ‖markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ‖) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ))‖ ≤
      ‖markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ‖ := by
  exact
    (norm_spectralMarkedHalfspaceCompressionAction_le
      (spectralForwardHierarchyTransfer (σ, τ)
        (markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ))).trans hfull

/-! ## Boundary-inclusive and reflected orientations -/

/--
At a native Xi zero, retaining the complete forward output recovers exactly
the centered left-half-plane condition.
-/
theorem norm_forward_multiscaleMellinMode_le_iff_leftHalfPlane
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ)‖ ≤
        ‖markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ‖ ↔
      σ ≤ (1 / 2 : ℝ) := by
  exact
    norm_spectralForwardHierarchyTransfer_le_iff
      (σ, τ)
      (markedPairedMellinMultiscaleHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi)

/--
The reflected reverse orientation supplies the opposite right-half-plane
condition on the same nonzero multiscale mode.
-/
theorem norm_reflectedReverse_multiscaleMellinMode_le_iff_rightHalfPlane
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralReflectedReverseHierarchyTransfer (σ, τ)
          (markedPairedMellinMultiscaleHatMode
            hq hqOne htime σ τ)‖ ≤
        ‖markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ‖ ↔
      (1 / 2 : ℝ) ≤ σ := by
  exact
    norm_spectralReflectedReverseHierarchyTransfer_le_iff
      (σ, τ)
      (markedPairedMellinMultiscaleHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi)

end

end NativeXiMellinMultiscaleBoundaryLedger
end AnalyticEEP
end HatHull
end EEPRH
