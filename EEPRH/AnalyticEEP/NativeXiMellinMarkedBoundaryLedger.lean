import EEPRH.AnalyticEEP.NativeXiMellinMarkedMode

/-!
# The exact boundary ledger of the marked Xi--Mellin test mode

The marked Xi--Mellin test mode is supported entirely at one-sided theta
depth zero.  This file follows that state through one native forward Hat
scale shift.

The answer is exact: the whole state exits the nonnegative marked halfspace
and appears at marked scale `-1`.  Its deflated one-sided representative and
its marked compression are both zero, while its full bilateral Hilbert norm
is preserved in the escaped boundary channel.

Thus the norm decrease seen after marked compression is not arithmetic
damping.  It is total boundary loss caused by the chosen depth-zero test
state.  No Xi-zero selection, critical-line law, or RH conclusion follows
from this contraction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinMarkedBoundaryLedger

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeSpectralHatCoupling
open NativeCompletedXiEEP
open NativeHatThetaChannelHilbert
open NativeSpectralHatMarkedCompression
open NativeXiMellinEnergy
open NativeXiMellinMarkedMode

noncomputable section

@[simp]
theorem spectralHatMk_zero :
    spectralHatMk 0 0 = 0 := by
  apply spectralHat_ext <;> simp

@[simp]
theorem spectralThetaMk_zero :
    spectralThetaMk 0 0 = 0 := by
  apply spectralTheta_ext <;> simp

/-! ## The marked Mellin mode is purely depth zero -/

/-- Explicit two-channel depth-zero form of the marked theta Mellin mode. -/
theorem markedPairedMellinThetaMode_eq_depthZero
    (σ τ : ℝ) :
    markedPairedMellinThetaMode σ τ =
      spectralThetaMk
        (lp.single 2 0
          (phaseRe (pairedMellinIntegral σ τ)))
        (lp.single 2 0
          (phaseIm (pairedMellinIntegral σ τ))) := by
  apply spectralTheta_ext
  · simp [markedPairedMellinThetaMode,
      markedPairedMellinThetaTransfer,
      spectralThetaAction,
      markedXiOperatorThetaTestState,
      markedThetaDeltaZero]
    apply lp.ext
    funext depth
    by_cases hdepth : depth = 0
    · subst depth
      simp
    · simp [lp.single_apply, hdepth]
  · simp [markedPairedMellinThetaMode,
      markedPairedMellinThetaTransfer,
      spectralThetaAction,
      markedXiOperatorThetaTestState,
      markedThetaDeltaZero]
    apply lp.ext
    funext depth
    by_cases hdepth : depth = 0
    · subst depth
      simp
    · simp [lp.single_apply, hdepth]

/-- One-sided deflation expels the entire marked depth-zero Mellin mode. -/
@[simp]
theorem spectralThetaDeflation_markedPairedMellinThetaMode
    (σ τ : ℝ) :
    spectralThetaDeflation
        (markedPairedMellinThetaMode σ τ) =
      0 := by
  rw [markedPairedMellinThetaMode_eq_depthZero]
  apply spectralTheta_ext
  · apply lp.ext
    funext depth
    simp [spectralThetaDeflation,
      hatDeflationShift_apply, leftShift_apply,
      lp.single_apply]
  · apply lp.ext
    funext depth
    simp [spectralThetaDeflation,
      hatDeflationShift_apply, leftShift_apply,
      lp.single_apply]

/-! ## Exact one-step boundary transport -/

/--
One forward native Hat scale shift transports the entire marked Mellin mode
to the escaped scale-`-1` boundary channel.
-/
theorem coupledHatScaleShift_markedPairedMellinHatMode
    (σ τ : ℝ) :
    coupledHatScaleShiftOperator
        (markedPairedMellinHatMode σ τ) =
      spectralMarkedBoundary
        (markedPairedMellinThetaMode σ τ) := by
  rw [markedPairedMellinHatMode_eq_embedding,
    coupledHatScaleShift_embedding_boundary,
    spectralThetaDeflation_markedPairedMellinThetaMode]
  rw [map_zero, add_zero]

/-- Compression after one forward shift is exactly zero. -/
@[simp]
theorem compress_shift_markedPairedMellinHatMode
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (coupledHatScaleShiftOperator
          (markedPairedMellinHatMode σ τ)) =
      0 := by
  rw [coupledHatScaleShift_markedPairedMellinHatMode,
    spectralMarkedHalfspaceCompression_boundary]

/--
Equivalent one-sided statement: after exact compression, forward scale
evolution is the zero deflated state.
-/
theorem compress_shift_eq_deflated_markedMellinMode
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (coupledHatScaleShiftOperator
          (markedPairedMellinHatMode σ τ)) =
      spectralThetaDeflation
        (markedPairedMellinThetaMode σ τ) := by
  rw [compress_shift_markedPairedMellinHatMode,
    spectralThetaDeflation_markedPairedMellinThetaMode]

/-! ## Exact energy accounting -/

/-- The theta representative has the Euclidean squared phase energy. -/
theorem norm_sq_markedPairedMellinThetaMode
    (σ τ : ℝ) :
    ‖markedPairedMellinThetaMode σ τ‖ ^ 2 =
      phaseRe (pairedMellinIntegral σ τ) ^ 2 +
        phaseIm (pairedMellinIntegral σ τ) ^ 2 := by
  rw [markedPairedMellinThetaMode_eq_depthZero,
    PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [spectralThetaMk, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [lp.norm_single (by norm_num),
    lp.norm_single (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt]
  exact
    add_nonneg
      (sq_nonneg
        (phaseRe (pairedMellinIntegral σ τ)))
      (sq_nonneg
        (phaseIm (pairedMellinIntegral σ τ)))

/--
The escaped boundary carries exactly the entire incoming marked Mellin
energy.
-/
theorem norm_sq_boundary_markedPairedMellinThetaMode
    (σ τ : ℝ) :
    ‖spectralMarkedBoundary
        (markedPairedMellinThetaMode σ τ)‖ ^ 2 =
      phaseRe (pairedMellinIntegral σ τ) ^ 2 +
        phaseIm (pairedMellinIntegral σ τ) ^ 2 := by
  have hledger :=
    norm_sq_embedding_eq_boundary_add_deflation
      (markedPairedMellinThetaMode σ τ)
  rw [spectralThetaDeflation_markedPairedMellinThetaMode,
    map_zero, norm_zero, zero_pow (by norm_num),
    add_zero,
    spectralMarkedHalfspaceEmbedding.norm_map,
    norm_sq_markedPairedMellinThetaMode] at hledger
  exact hledger.symm

/-- The boundary norm is the native Euclidean modulus of the Mellin value. -/
theorem norm_boundary_markedPairedMellinThetaMode
    (σ τ : ℝ) :
    ‖spectralMarkedBoundary
        (markedPairedMellinThetaMode σ τ)‖ =
      phaseEuclideanModulus
        (pairedMellinIntegral σ τ) := by
  apply
    (sq_eq_sq₀
      (norm_nonneg _)
      (phaseEuclideanModulus_nonneg _)).mp
  rw [norm_sq_boundary_markedPairedMellinThetaMode,
    phaseEuclideanModulus]
  exact
    (Real.sq_sqrt
      (add_nonneg
        (sq_nonneg
          (phaseRe (pairedMellinIntegral σ τ)))
        (sq_nonneg
          (phaseIm (pairedMellinIntegral σ τ))))).symm

/-- The bilateral shifted mode has the same exact Euclidean phase norm. -/
theorem norm_shift_markedPairedMellinHatMode
    (σ τ : ℝ) :
    ‖coupledHatScaleShiftOperator
        (markedPairedMellinHatMode σ τ)‖ =
      phaseEuclideanModulus
        (pairedMellinIntegral σ τ) := by
  rw [coupledHatScaleShift_markedPairedMellinHatMode,
    norm_boundary_markedPairedMellinThetaMode]

/--
At a native Xi zero the shifted state is nonzero, despite its compressed
state being zero.  This records formally that the apparent contraction is
purely an expelled boundary mode.
-/
theorem shifted_markedPairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    coupledHatScaleShiftOperator
        (markedPairedMellinHatMode σ τ) ≠
      0 := by
  intro hzero
  apply
    markedPairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
      hXi
  apply norm_eq_zero.mp
  have hnorm := congrArg norm hzero
  rw [coupledHatScaleShiftOperator_apply,
    norm_coupledHatScaleShiftAction,
    norm_zero] at hnorm
  exact hnorm

end

end NativeXiMellinMarkedBoundaryLedger
end AnalyticEEP
end HatHull
end EEPRH
