import EEPRH.AnalyticEEP.NativeEulerCAPRoleScaleConnectionExecution
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission

/-!
# The authenticated role--scale program: completed finite part and exact boundary

This file consolidates two previously separate constructions.

* `NativeEulerCAPRoleScaleConnectionExecution` constructs the natural
  authenticated role--scale diagonal directly from CAP occurrences, Fold,
  hierarchy depth, role, and chirality.  It proves that the resulting
  plaquette is flat, its closed theta exterior is zero, and ordinary
  refinement has zero Green increment.
* `NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission` constructs the
  fixed positive source-aware colligation, the full multichannel hierarchy
  unitary, canonical marked theta packets, their exact two-collar residual,
  and their endpoint energy.

The purpose of this integration file is to state the remaining endpoint in
the same vocabulary as the proposed ``additional authenticated role--scale
primitive''.  It proves two facts without adding an axiom or an admission
hypothesis:

1. the natural authenticated CAP/Fold plaquette cannot supply a nonzero
   closed exterior curvature; and
2. asking the completed source-aware role--scale packet to close at every
   native Xi zero is exactly the native critical-line theorem.

Thus the finite plumbing has been constructed.  A further primitive would
have to derive the second statement from genuinely new authenticated data;
declaring its Xi-controlled closure as a field would insert the remaining
zero-location theorem rather than prove it.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPRoleScaleProgramBoundary

open NativeEulerCAPRoleScaleConnectionExecution
open NativeArithmeticScaleIncidenceCell
open NativeCanonicalEulerPolarizedCAPRefinementGreenAudit
open NativeCriticalStripDependency
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPThetaTailGluing
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
open NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
open NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeCenteredThetaGaugePencil
open NativeFullScaleEulerThetaPencil
open NativeCompletedXiEEP
open NativeRiemannReduction

noncomputable section

/-! ## The natural authenticated plaquette is flat -/

/-- The strongest finite statement supplied by the natural authenticated
role--scale plaquette at a closed theta annulus.  The three coordinates are,
respectively, its cellular coboundary, exterior role current, and refinement
Green increment. -/
def NaturalAuthenticatedRoleScalePlaquetteIsFlat
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) : Prop :=
  arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (authenticatedCanonicalRoleScaleConnection cutoff
          (spectralPointComplex point)
          ((thetaPrimitiveRoleVariation cutoff point annulus) .prime)
          ((thetaPrimitiveRoleVariation cutoff point annulus) .archimedean)
          ((thetaPrimitiveRoleVariation cutoff point annulus) .pole)) = 0 ∧
    roleScaleConnectionCurrent
        (canonicalEEPRoleState cutoff (spectralPointComplex point))
        (thetaPrimitiveRoleVariation cutoff point annulus) (.boundary) = 0 ∧
    finitePrimitiveRefinementGreenIncrement depth role radius a alpha = 0

/-- Primitive CAP incidence proves the complete finite flatness statement.
No Xi value, spectral selection, or passivity premise is used. -/
theorem naturalAuthenticatedRoleScalePlaquette_isFlat
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) (hclosed : annulus.netBoundary = 0)
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    NaturalAuthenticatedRoleScalePlaquetteIsFlat
      cutoff point annulus depth role radius a alpha := by
  exact naturalRoleScaleConnectionExecution cutoff point annulus hclosed
    depth role radius a alpha

/-- In particular, the natural authenticated role--scale diagonal cannot
simultaneously be a closed theta plaquette and carry nonzero exterior
curvature.  This is the finite no-go theorem that motivates a genuinely new
primitive rather than another composition of Fold and refinement. -/
theorem naturalAuthenticatedRoleScalePlaquette_not_nonzeroExterior
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) (hclosed : annulus.netBoundary = 0) :
    ¬ roleScaleConnectionCurrent
        (canonicalEEPRoleState cutoff (spectralPointComplex point))
        (thetaPrimitiveRoleVariation cutoff point annulus) (.boundary) ≠ 0 := by
  intro hnonzero
  exact hnonzero
    (roleScaleConnection_theta_boundary_zero cutoff point annulus hclosed)

/-! ## The completed source-aware endpoint -/

/-- Pointwise completed role--scale closure.  This is expressed on the full
source-aware local Hat/CAP carrier; the scalar is only the Cayley eigenphase
of the complete multichannel packet. -/
def CanonicalXiRoleScaleEndpointAt
    (base : SourceAwareLocalCarrier) (sigma tau : ℝ) : Prop :=
  SourceAwareMarkedEndpointAdmission
    (sourceAwareCayleyPhase
      (centeredSpectralParameter sigma tau)) base

/-- The exact pointwise audit: completed role--scale endpoint closure is
equivalent to centeredness.  The forward direction is the unitary
two-collar lower bound; the reverse direction is the already-constructed
marked-packet endpoint limit. -/
theorem canonicalXiRoleScaleEndpointAt_iff_centered
    (base : SourceAwareLocalCarrier) (hbase : base ≠ 0)
    (sigma tau : ℝ) :
    CanonicalXiRoleScaleEndpointAt base sigma tau ↔
      sigma = (1 / 2 : ℝ) := by
  unfold CanonicalXiRoleScaleEndpointAt
  rw [canonical_endpointAdmission_iff_im_eq_zero
      (centeredSpectralParameter sigma tau) hbase,
    centeredSpectralParameter_im_eq_zero_iff]

/-- Universal Xi-controlled role--scale closure, now stated as the exact
success condition for an additional authenticated primitive. -/
def EveryNativeXiZeroHasAuthenticatedRoleScaleClosure : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∃ base : SourceAwareLocalCarrier,
        base ≠ 0 ∧ CanonicalXiRoleScaleEndpointAt base sigma tau

/-- The proposed universal role--scale closure is definitionally the
already-isolated source-aware endpoint admission predicate. -/
theorem authenticatedRoleScaleClosure_iff_sourceAwareEndpointAdmission :
    EveryNativeXiZeroHasAuthenticatedRoleScaleClosure ↔
      EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission := by
  rfl

/-- Consequently, the completed role--scale success condition is exactly
the native critical-line theorem.  This is the formal non-circularity
boundary of the approved construction plan. -/
theorem everyNativeXiZero_authenticatedRoleScaleClosure_iff_criticalLine :
    EveryNativeXiZeroHasAuthenticatedRoleScaleClosure ↔
      NativeXiCriticalLineLaw := by
  rw [authenticatedRoleScaleClosure_iff_sourceAwareEndpointAdmission]
  exact everyNativeXiZero_endpointAdmission_iff_criticalLine

/-- Conditional endpoint into Mathlib's exact Riemann-hypothesis statement.
No inhabitant of the universal closure predicate is introduced here. -/
theorem riemannHypothesis_of_authenticatedRoleScaleClosure
    (hclosure : EveryNativeXiZeroHasAuthenticatedRoleScaleClosure) :
    RiemannHypothesis :=
  riemannHypothesis_of_sourceAwareMarkedEndpointAdmission
    (authenticatedRoleScaleClosure_iff_sourceAwareEndpointAdmission.mp
      hclosure)

end

end NativeEulerCAPRoleScaleProgramBoundary
end AnalyticEEP
end HatHull
end EEPRH
