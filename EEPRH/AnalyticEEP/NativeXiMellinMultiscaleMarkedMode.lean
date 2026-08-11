import EEPRH.AnalyticEEP.NativeHatThetaChannelState
import EEPRH.AnalyticEEP.NativeXiMellinMarkedMode

/-!
# A genuinely multiscale marked Xi--Mellin mode

The depth-zero marked Mellin test state is faithful, but one forward scale
shift expels it completely through the marked boundary.  This file replaces
that probe by the previously constructed damped centered Hat-PF theta tower

`depth ↦ q^depth * centeredDiagonalOrbitTheta depth time`.

For `0 < q < 1` and `0 < time`, every coefficient of this seed is strictly
positive.  In particular, both its base channel and its first tail channel
are nonzero, so one-sided deflation does not annihilate it.

The seed is placed in the real spectral theta channel, embedded into the
genuine nonnegative marked Hat orbit, and acted on by the native paired
Mellin transfer.  We prove exact marked representation, exact compression,
carrier membership, coefficient faithfulness, and nonvanishing at every
native Xi zero.

No arithmetic selection or scale-contractivity premise is introduced.  The
construction supplies a non-vacuous multiscale test carrier; it does not
prove that Xi zeros satisfy a critical-line selection law or imply RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinMultiscaleMarkedMode

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeCompletedXiEEP
open NativeSpectralHatCoupling
open NativeHatThetaWeightedOrbitTower
open NativeHatThetaChannelHilbert
open NativeHatThetaChannelState
open NativeSpectralHatMarkedCompression
open NativeXiMellinEnergy
open NativeXiHatOperator
open NativeXiMellinMarkedMode

noncomputable section

/-! ## The positive multiscale seed -/

/-- The concrete damped centered Hat-PF theta tower used as a real channel. -/
def multiscaleThetaSeed
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    HatThetaChannelHilbert :=
  dampedCenteredOrbitThetaState hq hqOne htime

@[simp]
theorem multiscaleThetaSeed_apply
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (depth : ℕ) :
    multiscaleThetaSeed hq hqOne htime depth =
      dampedCenteredOrbitTheta q time depth :=
  rfl

/-- Every channel of the damped multiscale seed is strictly positive. -/
theorem multiscaleThetaSeed_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (depth : ℕ) :
    0 < multiscaleThetaSeed hq hqOne htime depth := by
  change
    0 <
      q ^ depth *
        centeredDiagonalOrbitTheta depth time
  exact
    mul_pos
      (pow_pos hq depth)
      (centeredDiagonalOrbitTheta_pos depth htime)

/-- The base coefficient of the multiscale seed is positive. -/
theorem multiscaleThetaSeed_base_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 < multiscaleThetaSeed hq hqOne htime 0 :=
  multiscaleThetaSeed_pos hq hqOne htime 0

/-- The first tail coefficient of the multiscale seed is positive. -/
theorem multiscaleThetaSeed_tail_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 < multiscaleThetaSeed hq hqOne htime 1 :=
  multiscaleThetaSeed_pos hq hqOne htime 1

/-- The positive multiscale theta seed is nonzero. -/
theorem multiscaleThetaSeed_ne_zero
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    multiscaleThetaSeed hq hqOne htime ≠ 0 := by
  intro hzero
  have hcoordinate :=
    congrArg
      (fun state : HatThetaChannelHilbert =>
        state 0)
      hzero
  have hpos :=
    multiscaleThetaSeed_base_pos hq hqOne htime
  have hpos' :
      0 < dampedCenteredOrbitTheta q time 0 := by
    simpa using hpos
  simp at hcoordinate
  linarith

/-- Deflation retains a nonzero tail of the multiscale seed. -/
theorem multiscaleThetaSeed_deflation_ne_zero
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    hatDeflationShift
        (multiscaleThetaSeed hq hqOne htime) ≠
      0 := by
  intro hzero
  have hcoordinate :=
    congrArg
      (fun state : HatThetaChannelHilbert =>
        state 0)
      hzero
  have hpos :=
    multiscaleThetaSeed_tail_pos hq hqOne htime
  have hpos' :
      0 < dampedCenteredOrbitTheta q time 1 := by
    simpa using hpos
  simp [hatDeflationShift_apply,
    leftShift_apply] at hcoordinate
  linarith

/-! ## Paired marked carrier realization -/

/-- Put the damped multiscale seed in the real theta channel. -/
def multiscaleSpectralThetaSeed
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    SpectralThetaChannelHilbert :=
  spectralThetaMk
    (multiscaleThetaSeed hq hqOne htime) 0

/-- Embed the paired multiscale theta seed into the genuine marked Hat orbit. -/
def multiscaleMarkedHatTestState
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    SpectralHatHilbert :=
  spectralMarkedHalfspaceEmbedding
    (multiscaleSpectralThetaSeed hq hqOne htime)

/-- The paired multiscale theta test state is nonzero. -/
theorem multiscaleSpectralThetaSeed_ne_zero
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    multiscaleSpectralThetaSeed hq hqOne htime ≠ 0 := by
  intro hzero
  apply multiscaleThetaSeed_ne_zero hq hqOne htime
  have hreal :=
    congrArg spectralThetaRe hzero
  simpa [multiscaleSpectralThetaSeed] using hreal

/-- The embedded multiscale marked-Hat test state is nonzero. -/
theorem multiscaleMarkedHatTestState_ne_zero
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    multiscaleMarkedHatTestState hq hqOne htime ≠
      0 := by
  intro hzero
  apply multiscaleSpectralThetaSeed_ne_zero
    hq hqOne htime
  apply spectralMarkedHalfspaceEmbedding.injective
  have heq :
      spectralMarkedHalfspaceEmbedding
          (multiscaleSpectralThetaSeed
            hq hqOne htime) =
        spectralMarkedHalfspaceEmbedding 0 := by
    rw [map_zero]
    exact hzero
  exact heq

/-! ## Multiscale paired Mellin transfer and mode -/

/-- Theta-channel representative of the Mellin transfer on the multiscale seed. -/
def markedPairedMellinMultiscaleThetaMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    SpectralThetaChannelHilbert :=
  markedPairedMellinThetaTransfer σ τ
    (multiscaleSpectralThetaSeed hq hqOne htime)

/-- Full marked-Hat Mellin mode generated from the multiscale seed. -/
def markedPairedMellinMultiscaleHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  pairedMellinHatTransfer σ τ
    (multiscaleMarkedHatTestState hq hqOne htime)

/-- The multiscale Mellin Hat mode has its exact marked theta representative. -/
theorem markedPairedMellinMultiscaleHatMode_eq_embedding
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ =
      spectralMarkedHalfspaceEmbedding
        (markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ) := by
  exact
    pairedMellinHatTransfer_marked_embedding
      σ τ
      (multiscaleSpectralThetaSeed
        hq hqOne htime)

/-- Compression recovers the exact multiscale theta Mellin mode. -/
@[simp]
theorem compress_markedPairedMellinMultiscaleHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (markedPairedMellinMultiscaleHatMode
          hq hqOne htime σ τ) =
      markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ := by
  rw [markedPairedMellinMultiscaleHatMode_eq_embedding,
    spectralMarkedHalfspaceCompression_embedding]

/-- The multiscale Mellin mode lies in the genuine marked spectral carrier. -/
theorem markedPairedMellinMultiscaleHatMode_mem
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ ∈
      spectralMarkedThetaHalfspace := by
  exact
    ⟨markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ,
      (markedPairedMellinMultiscaleHatMode_eq_embedding
        hq hqOne htime σ τ).symm⟩

/-! ## Faithfulness -/

/--
The nonzero real-channel multiscale test state faithfully detects a native
phase coefficient.
-/
theorem spectralHatMultiplication_multiscaleTest_eq_zero_iff
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (value : PhaseScalar) :
    spectralHatMultiplicationOperator value
        (multiscaleMarkedHatTestState
          hq hqOne htime) =
        0 ↔
      value = 0 := by
  constructor
  · intro hzero
    have htheta :
        spectralThetaAction value
            (multiscaleSpectralThetaSeed
              hq hqOne htime) =
          0 := by
      apply spectralMarkedHalfspaceEmbedding.injective
      rw [map_zero,
        ← spectralHatMultiplication_marked_embedding]
      exact hzero
    have hreal :=
      congrArg spectralThetaRe htheta
    have himag :=
      congrArg spectralThetaIm htheta
    have hseed :
        multiscaleThetaSeed hq hqOne htime ≠ 0 :=
      multiscaleThetaSeed_ne_zero hq hqOne htime
    have hre : phaseRe value = 0 := by
      have hsmul :
          phaseRe value •
              multiscaleThetaSeed hq hqOne htime =
            0 := by
        simpa [spectralThetaAction,
          multiscaleSpectralThetaSeed] using hreal
      exact
        (smul_eq_zero.mp hsmul).resolve_right hseed
    have him : phaseIm value = 0 := by
      have hsmul :
          phaseIm value •
              multiscaleThetaSeed hq hqOne htime =
            0 := by
        simpa [spectralThetaAction,
          multiscaleSpectralThetaSeed] using himag
      exact
        (smul_eq_zero.mp hsmul).resolve_right hseed
    rw [eq_phaseMk_coordinates value, hre, him]
    exact phaseMk_zero
  · intro hvalue
    rw [hvalue, spectralHatMultiplicationOperator_zero]
    simp

/-- The multiscale marked Mellin mode is faithful to its Mellin coefficient. -/
theorem markedPairedMellinMultiscaleHatMode_eq_zero_iff
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ = 0 ↔
      pairedMellinIntegral σ τ = 0 := by
  exact
    spectralHatMultiplication_multiscaleTest_eq_zero_iff
      hq hqOne htime
      (pairedMellinIntegral σ τ)

/-- At every native Xi zero, the multiscale marked Mellin mode is nonzero. -/
theorem markedPairedMellinMultiscaleHatMode_ne_zero_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ ≠ 0 := by
  rw [ne_eq,
    markedPairedMellinMultiscaleHatMode_eq_zero_iff]
  exact
    pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero
      hXi

end

end NativeXiMellinMultiscaleMarkedMode
end AnalyticEEP
end HatHull
end EEPRH
