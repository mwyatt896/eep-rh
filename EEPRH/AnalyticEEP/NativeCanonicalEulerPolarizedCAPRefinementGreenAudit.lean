import EEPRH.AnalyticEEP.NativeCanonicalEulerPolarizedCAPXiBoundary

/-!
# Refinement audit for the canonical polarized Euler--CAP boundary

The proposed finite Green route asks ordinary Hat refinement to turn the
phase-sensitive translation--Mellin boundary into a telescoping hierarchy
memory.  This file tests that proposal on the complete carrier.

The result is exact.  Both the finite cutoff current and the completed
Xi-zero current are obtained by the isometric Hat synthesis `thetaProfileHatJ`.
That synthesis commutes with logarithmic translation and preserves complex
inner products.  Consequently the complete polarized boundary is invariant
under Hat depth.  Its refinement increment is identically zero.

Thus the existing refinement channel cannot absorb the remaining boundary.
Adding the scalar Xi seam to that zero increment gives a Green factorization
at a native Xi zero if and only if the polarized boundary was already zero.
The two-sided universal factorization is therefore equivalent to the exact
closure predicate already known to imply RH.  No such factorization is
inserted as an assumption here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPolarizedCAPRefinementGreenAudit

open NativeCanonicalEulerArithmeticScaleRouting
open NativeCanonicalEulerPolarizedCAPCompletion
open NativeCanonicalEulerPolarizedCAPProjection
open NativeCanonicalEulerPolarizedCAPXiBoundary
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeEulerMellinScaleMemoryXiFactorization
open NativeFiniteThetaMellinTranslationCovariance
open NativeFullScaleEulerThetaPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction
open NativeThetaProfileScaleGreenAudit

noncomputable section

/-! ## Finite cutoff boundary is independent of Hat depth -/

/-- The full finite profile defect before insertion in a Hat cylinder. -/
def canonicalFiniteEulerProfileDefect
    (radius a : ℝ) (alpha : ℂ) :
    NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert :=
  thetaProfileLogShift a (finiteThetaEnergyProfile radius alpha) -
    centeredThetaLogMellinMultiplier alpha a •
      finiteThetaEnergyProfile radius alpha

/-- The finite Mellin reference before insertion in a Hat cylinder. -/
def canonicalFiniteEulerProfileReference
    (radius a : ℝ) (alpha : ℂ) :
    NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert :=
  centeredThetaLogMellinMultiplier alpha a •
    finiteThetaEnergyProfile radius alpha

/-- The finite parent defect is the isometric Hat synthesis of the full
profile defect. -/
theorem canonicalFiniteEulerParentDefect_eq_hatJ
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerArithmeticScaleParentDefect depth radius a alpha =
      thetaProfileHatJ depth
        (canonicalFiniteEulerProfileDefect radius a alpha) := by
  unfold canonicalFiniteEulerArithmeticScaleParentDefect
    NativeArithmeticScaleProfileColligation.thetaProfileArithmeticScaleParentDefect
    canonicalFiniteEulerThetaParent canonicalFiniteEulerProfileDefect
  rw [← thetaProfileHatJ_logShift]
  rw [← map_smul, ← map_sub]

/-- The finite Mellin reference is synthesized by the same Hat isometry. -/
theorem canonicalFiniteEulerMellinReference_eq_hatJ
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerMellinReference depth radius a alpha =
      thetaProfileHatJ depth
        (canonicalFiniteEulerProfileReference radius a alpha) := by
  unfold canonicalFiniteEulerMellinReference
    canonicalFiniteEulerThetaParent canonicalFiniteEulerProfileReference
  rw [map_smul]

/-- Depth-free value of the finite full-carrier boundary. -/
def canonicalFiniteEulerProfileBoundary
    (radius a : ℝ) (alpha : ℂ) : ℝ :=
  RCLike.re (inner ℂ
    (canonicalFiniteEulerProfileDefect radius a alpha)
    (canonicalFiniteEulerProfileReference radius a alpha))

/-- Every authenticated Hat depth carries exactly the same complete
polarized boundary.  Refinement preserves rather than dissipates it. -/
theorem canonicalFiniteEulerPolarizedCAPBoundary_eq_profileBoundary
    (depth : ℕ)
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerPolarizedCAPBoundary
        depth role radius a alpha =
      canonicalFiniteEulerProfileBoundary radius a alpha := by
  rw [canonicalFiniteEulerPolarizedCAPBoundary_eq_parent,
    canonicalFiniteEulerParentDefect_eq_hatJ,
    canonicalFiniteEulerMellinReference_eq_hatJ]
  unfold canonicalFiniteEulerProfileBoundary
  rw [(thetaProfileHatJ depth).inner_map_map]

/-- One more legal Hat refinement leaves the finite polarized boundary
unchanged. -/
theorem canonicalFiniteEulerPolarizedCAPBoundary_succ
    (depth : ℕ)
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerPolarizedCAPBoundary
        depth.succ role radius a alpha =
      canonicalFiniteEulerPolarizedCAPBoundary
        depth role radius a alpha := by
  rw [canonicalFiniteEulerPolarizedCAPBoundary_eq_profileBoundary,
    canonicalFiniteEulerPolarizedCAPBoundary_eq_profileBoundary]

/-- The only hierarchy-memory increment supplied by ordinary isometric Hat
refinement for this boundary. -/
def finitePrimitiveRefinementGreenIncrement
    (depth : ℕ)
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) : ℝ :=
  canonicalFiniteEulerPolarizedCAPBoundary
      depth.succ role radius a alpha -
    canonicalFiniteEulerPolarizedCAPBoundary
      depth role radius a alpha

/-- Ordinary refinement contributes no telescoping Green memory. -/
@[simp] theorem finitePrimitiveRefinementGreenIncrement_zero
    (depth : ℕ)
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    finitePrimitiveRefinementGreenIncrement
        depth role radius a alpha = 0 := by
  unfold finitePrimitiveRefinementGreenIncrement
  rw [canonicalFiniteEulerPolarizedCAPBoundary_succ]
  ring

/-! ## The same obstruction survives analytic completion -/

/-- Depth-free value of the completed full-carrier boundary. -/
def completedCanonicalEulerProfileBoundary
    (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) : ℝ :=
  RCLike.re (inner ℂ
    (thetaProfileLogShift a
        (canonicalThetaCoefficientProfile alpha hzero) -
      centeredThetaLogMellinMultiplier alpha a •
        canonicalThetaCoefficientProfile alpha hzero)
    (centeredThetaLogMellinMultiplier alpha a •
      canonicalThetaCoefficientProfile alpha hzero))

/-- Completion does not change the depth-invariance: the completed boundary
is the same profile correlation at every Hat cylinder level. -/
theorem completedCanonicalEulerPolarizedCAPBoundary_eq_profileBoundary
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    completedCanonicalEulerPolarizedCAPBoundary depth a alpha hzero =
      completedCanonicalEulerProfileBoundary a alpha hzero := by
  unfold completedCanonicalEulerPolarizedCAPBoundary
    completedCanonicalEulerScaleDefect
    completedCanonicalEulerTranslatedCurrent
    completedCanonicalEulerMellinReference
    completedCanonicalEulerThetaParent
    completedCanonicalEulerProfileBoundary
  rw [← thetaProfileHatJ_logShift]
  rw [← map_smul, ← map_sub]
  rw [(thetaProfileHatJ depth).inner_map_map]

/-- Completed polarized boundary is unchanged by one legal refinement. -/
theorem completedCanonicalEulerPolarizedCAPBoundary_succ
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    completedCanonicalEulerPolarizedCAPBoundary
        depth.succ a alpha hzero =
      completedCanonicalEulerPolarizedCAPBoundary
        depth a alpha hzero := by
  rw [completedCanonicalEulerPolarizedCAPBoundary_eq_profileBoundary,
    completedCanonicalEulerPolarizedCAPBoundary_eq_profileBoundary]

/-- Completed hierarchy increment furnished by ordinary refinement. -/
def completedPrimitiveRefinementGreenIncrement
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) : ℝ :=
  completedCanonicalEulerPolarizedCAPBoundary
      depth.succ a alpha hzero -
    completedCanonicalEulerPolarizedCAPBoundary
      depth a alpha hzero

/-- The completed primitive refinement increment is identically zero. -/
@[simp] theorem completedPrimitiveRefinementGreenIncrement_zero
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    completedPrimitiveRefinementGreenIncrement
        depth a alpha hzero = 0 := by
  unfold completedPrimitiveRefinementGreenIncrement
  rw [completedCanonicalEulerPolarizedCAPBoundary_succ]
  ring

/-! ## Audit of the proposed Xi-seam Green factorization -/

/-- The strongest Green factorization produced by the *existing* ordinary
refinement channel: full boundary equals its refinement increment plus the
authenticated scalar Xi seam energy. -/
def PrimitiveRefinementXiGreenFactorization
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0)
    (sigma tau : ℝ) (nativeZero : nativeXiEEP sigma tau = 0)
    (analyticDepth : ℕ) : Prop :=
  completedCanonicalEulerPolarizedCAPBoundary depth a alpha hzero =
    completedPrimitiveRefinementGreenIncrement depth a alpha hzero +
      ‖finiteCanonicalEulerXiSeam sigma tau analyticDepth‖ ^ 2

/-- At an authenticated Xi zero, the primitive refinement factorization is
equivalent to the missing full-carrier boundary closure. -/
theorem primitiveRefinementXiGreenFactorization_iff_boundary_zero
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0)
    (sigma tau : ℝ) (nativeZero : nativeXiEEP sigma tau = 0)
    (analyticDepth : ℕ) :
    PrimitiveRefinementXiGreenFactorization depth a alpha hzero
        sigma tau nativeZero analyticDepth ↔
      completedCanonicalEulerPolarizedCAPBoundary
        depth a alpha hzero = 0 := by
  unfold PrimitiveRefinementXiGreenFactorization
  rw [completedPrimitiveRefinementGreenIncrement_zero]
  rw [finiteCanonicalEulerXiSeam_eq_zero_of_nativeXiEEP_eq_zero
    nativeZero analyticDepth]
  simp

/-- Universal two-sided primitive-refinement factorization at native Xi
zeros.  This is stated separately so its logical strength can be audited. -/
def EveryNativeXiZeroHasTwoSidedPrimitiveRefinementGreenFactorization : Prop :=
  ∀ sigma tau : ℝ, ∀ nativeZero : nativeXiEEP sigma tau = 0,
    let alpha := centeredSpectralParameter sigma tau
    let hcentered :=
      centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero nativeZero
    PrimitiveRefinementXiGreenFactorization
        0 1 alpha hcentered sigma tau nativeZero 0 ∧
      PrimitiveRefinementXiGreenFactorization
        0 (-1) alpha hcentered sigma tau nativeZero 0

/-- The proposed factorization using only ordinary Hat refinement and the
already closed scalar Xi seam is exactly the previously isolated two-sided
polarized closure predicate. -/
theorem everyNativeXiZero_twoSidedPrimitiveFactorization_iff_closure :
    EveryNativeXiZeroHasTwoSidedPrimitiveRefinementGreenFactorization ↔
      EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure := by
  constructor
  · intro hfactor sigma tau nativeZero
    have h := hfactor sigma tau nativeZero
    dsimp only at h ⊢
    constructor
    · exact (primitiveRefinementXiGreenFactorization_iff_boundary_zero
        0 1 (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero nativeZero)
        sigma tau nativeZero 0).mp h.1
    · exact (primitiveRefinementXiGreenFactorization_iff_boundary_zero
        0 (-1) (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero nativeZero)
        sigma tau nativeZero 0).mp h.2
  · intro hclosure sigma tau nativeZero
    have h := hclosure sigma tau nativeZero
    dsimp only at h ⊢
    constructor
    · exact (primitiveRefinementXiGreenFactorization_iff_boundary_zero
        0 1 (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero nativeZero)
        sigma tau nativeZero 0).mpr h.1
    · exact (primitiveRefinementXiGreenFactorization_iff_boundary_zero
        0 (-1) (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero nativeZero)
        sigma tau nativeZero 0).mpr h.2

/-- Consequently, an inhabitant of the universal primitive-refinement
factorization would prove Mathlib's RH, but ordinary refinement supplies no
independent memory increment from which to construct that inhabitant. -/
theorem riemannHypothesis_of_twoSidedPrimitiveRefinementGreenFactorization
    (hfactor :
      EveryNativeXiZeroHasTwoSidedPrimitiveRefinementGreenFactorization) :
    RiemannHypothesis :=
  riemannHypothesis_of_twoSidedCompletedPolarizedCAPClosure
    (everyNativeXiZero_twoSidedPrimitiveFactorization_iff_closure.mp hfactor)

end

end NativeCanonicalEulerPolarizedCAPRefinementGreenAudit
end AnalyticEEP
end HatHull
end EEPRH
