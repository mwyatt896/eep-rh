import EEPRH.AnalyticEEP.NativeXiMellinMultiscaleMarkedMode
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Lossless compressed selection on an inflated multiscale Xi--Mellin probe

The positive multiscale theta probe has a nonzero base channel.  A native
forward scale shift therefore splits its energy between the escaped marked
boundary and its retained tail.  Here we apply one native unilateral Hat
inflation before embedding the probe.

That one inflation is enough to remove the boundary loss in the next forward
step:

* unilateral deflation after unilateral inflation is exactly the identity;
* unilateral inflation preserves the norm;
* marked compression after the native bilateral forward shift therefore
  recovers the original multiscale Mellin representative with exactly the
  same norm.

Consequently compressed parameter-weighted passivity of this once-inflated
nonzero probe is exactly the centered half-plane inequality.  Repeating the
same test at the reflected point supplies the opposite half-plane, and their
intersection is exactly `σ = 1/2`.

This is an assumption-free sharpening of the *carrier-side test*.  It does
not assert that native Xi zeros satisfy the test.  The final predicate below
is deliberately left uninhabited and is proved equivalent to the native
critical-line zero law.  Supplying it would therefore be an RH-strength
arithmetic selection theorem, not a consequence of Hilbert-space compression
or Hat scale covariance alone.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinInflatedMultiscaleSelectionBoundary

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeSplitMellinContinuation
open NativeSpectralHatCoupling
open NativeHatThetaChannelHilbert
open NativeSpectralHatMarkedCompression
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeXiMellinMultiscaleMarkedMode

noncomputable section

/-! ## Exact paired inflation laws -/

/-- Coordinatewise theta deflation exactly cancels coordinatewise inflation. -/
@[simp]
theorem spectralThetaDeflation_inflation
    (state : SpectralThetaChannelHilbert) :
    spectralThetaDeflation
        (spectralThetaInflation state) =
      state := by
  apply spectralTheta_ext
  · change
      hatDeflationShift
          (hatInflationShift
            (spectralThetaRe state)) =
        spectralThetaRe state
    exact
      hatDeflation_comp_hatInflation
        (spectralThetaRe state)
  · change
      hatDeflationShift
          (hatInflationShift
            (spectralThetaIm state)) =
        spectralThetaIm state
    exact
      hatDeflation_comp_hatInflation
        (spectralThetaIm state)

/-- Coordinatewise theta inflation is an exact isometry. -/
theorem norm_spectralThetaInflation
    (state : SpectralThetaChannelHilbert) :
    ‖spectralThetaInflation state‖ = ‖state‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  repeat rw [Fin.sum_univ_two]
  simp only [spectralThetaInflation, spectralThetaMk,
    WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hatInflationShift.norm_map,
    hatInflationShift.norm_map]
  rfl

/-! ## The once-inflated multiscale Mellin mode -/

/-- One native inflation of the multiscale Mellin theta representative. -/
def onceInflatedMultiscaleMellinThetaMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    SpectralThetaChannelHilbert :=
  spectralThetaInflation
    (markedPairedMellinMultiscaleThetaMode
      hq hqOne htime σ τ)

/-- The once-inflated representative embedded in the genuine marked orbit. -/
def onceInflatedMultiscaleMellinHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  spectralMarkedHalfspaceEmbedding
    (onceInflatedMultiscaleMellinThetaMode
      hq hqOne htime σ τ)

/--
One native forward bilateral shift followed by marked compression exactly
recovers the original, uninflated multiscale Mellin representative.
-/
@[simp]
theorem compress_shift_onceInflatedMultiscaleMellinHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (coupledHatScaleShiftOperator
          (onceInflatedMultiscaleMellinHatMode
            hq hqOne htime σ τ)) =
      markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ := by
  rw [onceInflatedMultiscaleMellinHatMode,
    compress_coupledHatScaleShift_embedding,
    onceInflatedMultiscaleMellinThetaMode,
    spectralThetaDeflation_inflation]

/-- The once-inflated theta representative has the original exact norm. -/
theorem norm_onceInflatedMultiscaleMellinThetaMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖onceInflatedMultiscaleMellinThetaMode
        hq hqOne htime σ τ‖ =
      ‖markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ‖ := by
  exact
    norm_spectralThetaInflation
      (markedPairedMellinMultiscaleThetaMode
        hq hqOne htime σ τ)

/-- The embedded once-inflated mode has the original full marked-mode norm. -/
theorem norm_onceInflatedMultiscaleMellinHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖onceInflatedMultiscaleMellinHatMode
        hq hqOne htime σ τ‖ =
      ‖markedPairedMellinMultiscaleHatMode
        hq hqOne htime σ τ‖ := by
  rw [onceInflatedMultiscaleMellinHatMode,
    spectralMarkedHalfspaceEmbedding.norm_map,
    norm_onceInflatedMultiscaleMellinThetaMode,
    markedPairedMellinMultiscaleHatMode_eq_embedding,
    spectralMarkedHalfspaceEmbedding.norm_map]

/-- At every native Xi zero, the once-inflated marked mode is nonzero. -/
theorem onceInflatedMultiscaleMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    onceInflatedMultiscaleMellinHatMode
        hq hqOne htime σ τ ≠
      0 := by
  intro hzero
  have hnorm := congrArg norm hzero
  rw [norm_onceInflatedMultiscaleMellinHatMode,
    norm_zero] at hnorm
  exact
    markedPairedMellinMultiscaleHatMode_ne_zero_of_nativeXiEEP_eq_zero
      hq hqOne htime hXi
      (norm_eq_zero.mp hnorm)

/-! ## Exact compressed parameter-weighted transport -/

/--
Compression of the parameter-weighted forward transfer is the hierarchy
multiplier times the original multiscale theta representative.
-/
@[simp]
theorem compress_spectralForward_onceInflatedMultiscaleMellinHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (onceInflatedMultiscaleMellinHatMode
            hq hqOne htime σ τ)) =
      hierarchyMultiplier (σ, τ) •
        markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ := by
  rw [spectralForwardHierarchyTransfer_apply,
    map_smul]
  change
    hierarchyMultiplier (σ, τ) •
        spectralMarkedHalfspaceCompression
          (coupledHatScaleShiftOperator
            (onceInflatedMultiscaleMellinHatMode
              hq hqOne htime σ τ)) =
      _
  rw [compress_shift_onceInflatedMultiscaleMellinHatMode]

/-- Exact norm of the compressed parameter-weighted output. -/
theorem norm_compress_spectralForward_onceInflatedMultiscaleMellinHatMode
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (σ τ : ℝ) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (onceInflatedMultiscaleMellinHatMode
            hq hqOne htime σ τ))‖ =
      hierarchyMultiplier (σ, τ) *
        ‖markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ‖ := by
  rw [
    compress_spectralForward_onceInflatedMultiscaleMellinHatMode,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos (σ, τ))]

/--
At a native Xi zero, compressed forward passivity of the once-inflated
probe is exactly the centered left-half-plane condition.
-/
theorem compressed_forward_onceInflated_contractivity_iff_leftHalfPlane
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (onceInflatedMultiscaleMellinHatMode
            hq hqOne htime σ τ))‖ ≤
        ‖onceInflatedMultiscaleMellinHatMode
          hq hqOne htime σ τ‖ ↔
      σ ≤ (1 / 2 : ℝ) := by
  rw [
    norm_compress_spectralForward_onceInflatedMultiscaleMellinHatMode,
    onceInflatedMultiscaleMellinHatMode,
    spectralMarkedHalfspaceEmbedding.norm_map,
    norm_onceInflatedMultiscaleMellinThetaMode,
    ← hierarchyMultiplier_le_one_iff (σ, τ)]
  have htheta :
      markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ ≠
        0 := by
    intro hzero
    apply
      markedPairedMellinMultiscaleHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi
    rw [markedPairedMellinMultiscaleHatMode_eq_embedding,
      hzero, map_zero]
  have hnorm :
      0 <
        ‖markedPairedMellinMultiscaleThetaMode
          hq hqOne htime σ τ‖ :=
    norm_pos_iff.mpr htheta
  constructor <;> intro h <;> nlinarith

/-! ## Reflected point and exact centered intersection -/

/--
The same compressed-forward test at the reflected native Xi zero is exactly
the opposite centered half-plane condition.
-/
theorem compressed_forward_reflected_onceInflated_contractivity_iff_rightHalfPlane
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer
          (criticalReflect (σ, τ))
          (onceInflatedMultiscaleMellinHatMode
            hq hqOne htime
            (reflectedSigma σ) (-τ)))‖ ≤
        ‖onceInflatedMultiscaleMellinHatMode
          hq hqOne htime
          (reflectedSigma σ) (-τ)‖ ↔
      (1 / 2 : ℝ) ≤ σ := by
  have hXiReflect :
      nativeXiEEP (reflectedSigma σ) (-τ) = 0 := by
    rw [nativeXiEEP_reflection]
    exact hXi
  have hreflected :=
    compressed_forward_onceInflated_contractivity_iff_leftHalfPlane
      hq hqOne htime hXiReflect
  change
    (‖spectralMarkedHalfspaceCompression
          (spectralForwardHierarchyTransfer
            (reflectedSigma σ, -τ)
            (onceInflatedMultiscaleMellinHatMode
              hq hqOne htime
              (reflectedSigma σ) (-τ)))‖ ≤
        ‖onceInflatedMultiscaleMellinHatMode
          hq hqOne htime
          (reflectedSigma σ) (-τ)‖) ↔
      (1 / 2 : ℝ) ≤ σ
  constructor
  · intro h
    have hleft := hreflected.mp h
    change 1 - σ ≤ (1 / 2 : ℝ) at hleft
    linarith
  · intro h
    apply hreflected.mpr
    change 1 - σ ≤ (1 / 2 : ℝ)
    linarith

/--
Bidirectional compressed passivity of the once-inflated probe is exactly the
critical line.  This is a pointwise equivalence; it does not prove that
native Xi zeros satisfy either passivity premise.
-/
theorem bidirectional_compressed_onceInflated_contractivity_iff_centered
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (hXi : nativeXiEEP σ τ = 0) :
    (‖spectralMarkedHalfspaceCompression
          (spectralForwardHierarchyTransfer (σ, τ)
            (onceInflatedMultiscaleMellinHatMode
              hq hqOne htime σ τ))‖ ≤
        ‖onceInflatedMultiscaleMellinHatMode
          hq hqOne htime σ τ‖ ∧
      ‖spectralMarkedHalfspaceCompression
          (spectralForwardHierarchyTransfer
            (criticalReflect (σ, τ))
            (onceInflatedMultiscaleMellinHatMode
              hq hqOne htime
              (reflectedSigma σ) (-τ)))‖ ≤
        ‖onceInflatedMultiscaleMellinHatMode
          hq hqOne htime
          (reflectedSigma σ) (-τ)‖) ↔
      σ = (1 / 2 : ℝ) := by
  rw [
    compressed_forward_onceInflated_contractivity_iff_leftHalfPlane
      hq hqOne htime hXi,
    compressed_forward_reflected_onceInflated_contractivity_iff_rightHalfPlane
      hq hqOne htime hXi]
  constructor
  · rintro ⟨hleft, hright⟩
    exact le_antisymm hleft hright
  · intro hcenter
    exact ⟨hcenter.le, hcenter.ge⟩

/-! ## The deliberately unproved arithmetic selection predicate -/

/--
Every native Xi zero passes the compressed once-inflated forward test.

No theorem in this file constructs this predicate.  The equivalence below
shows why: together with exact Xi reflection, it is precisely the native
critical-line zero law.
-/
def NativeXiInflatedMultiscaleCompressedSelection
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    Prop :=
  ∀ σ τ : ℝ,
    nativeXiEEP σ τ = 0 →
      ‖spectralMarkedHalfspaceCompression
          (spectralForwardHierarchyTransfer (σ, τ)
            (onceInflatedMultiscaleMellinHatMode
              hq hqOne htime σ τ))‖ ≤
        ‖onceInflatedMultiscaleMellinHatMode
          hq hqOne htime σ τ‖

/--
The unproved arithmetic selection predicate is equivalent to the native
critical-line zero law.  Hat covariance makes the test sharp, but does not
supply this RH-strength premise.
-/
theorem nativeXiInflatedMultiscaleCompressedSelection_iff_criticalLine
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    NativeXiInflatedMultiscaleCompressedSelection
        hq hqOne htime ↔
      ∀ σ τ : ℝ,
        nativeXiEEP σ τ = 0 →
          σ = (1 / 2 : ℝ) := by
  constructor
  · intro hselection σ τ hXi
    have hleft :
        σ ≤ (1 / 2 : ℝ) :=
      (compressed_forward_onceInflated_contractivity_iff_leftHalfPlane
        hq hqOne htime hXi).mp
        (hselection σ τ hXi)
    have hXiReflect :
        nativeXiEEP (reflectedSigma σ) (-τ) = 0 := by
      rw [nativeXiEEP_reflection]
      exact hXi
    have hreflected :=
      hselection
        (reflectedSigma σ) (-τ) hXiReflect
    have hright :
        (1 / 2 : ℝ) ≤ σ := by
      have hreflectLeft :
          reflectedSigma σ ≤ (1 / 2 : ℝ) :=
        (compressed_forward_onceInflated_contractivity_iff_leftHalfPlane
          hq hqOne htime hXiReflect).mp hreflected
      simp [reflectedSigma] at hreflectLeft
      linarith
    exact le_antisymm hleft hright
  · intro hcritical σ τ hXi
    apply
      (compressed_forward_onceInflated_contractivity_iff_leftHalfPlane
        hq hqOne htime hXi).mpr
    exact (hcritical σ τ hXi).le

end

end NativeXiMellinInflatedMultiscaleSelectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
