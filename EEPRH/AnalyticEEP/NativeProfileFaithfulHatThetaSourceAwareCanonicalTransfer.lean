import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCanonicalSourceCutoff

/-!
# Canonical theta source in the fixed source-aware Hat transfer

This file instantiates the marked multichannel transfer with the actual
finite centered-theta source profile.  Thus the packet base is no longer an
arbitrary local vector: it is the authenticated stationary-`H` occurrence of
the canonical source cutoff.

The resulting finite identity is still independent of a Xi zero.  It shows
exactly what the fixed transfer contributes and exactly what remains at the
two scale endpoints.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer

open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
open NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets

noncomputable section

/-- The actual finite centered-theta source, normalized by its proved Hat
incidence energy and placed in the source-memory role. -/
def canonicalThetaSourceLocalBase (radius : ℝ) :
    SourceAwareLocalCarrier :=
  normalizedThetaSourceMemoryInjection
    (thetaKernelSourceCutoffProfile radius)

/-- Coherent marked-scale packet generated from the actual theta source. -/
def canonicalThetaSourceMarkedPacket
    (alpha : ℂ) (radius : ℝ) (length : ℕ) :
    ThetaSourceAwareTwoSidedScaleHilbert :=
  sourceAwareMarkedCayleyPacket
    (sourceAwareCayleyPhase alpha)
    (canonicalThetaSourceLocalBase radius)
    length

/-- Away from the projective Cayley pole, the actual finite theta-source
packet obeys the fixed full-carrier equation in every interior collar.  The
right side contains only the two scale endpoints. -/
theorem canonicalThetaSourceMarkedPacket_residual
    (alpha : ℂ) (radius : ℝ) (length : ℕ)
    (halpha : alpha + Complex.I ≠ 0) :
    (alpha + Complex.I) • thetaSourceAwareScaleUnitary
        (canonicalThetaSourceMarkedPacket alpha radius (length + 1)) -
        (alpha - Complex.I) •
          canonicalThetaSourceMarkedPacket alpha radius (length + 1) =
      (alpha + Complex.I) •
        (sourceAwareMarkedScaleInsertion (-1)
            (NativeProfileFaithfulHatThetaScaleMemoryUnitary.thetaProfileScaleMemoryUnitary
              0 (canonicalThetaSourceLocalBase radius)) -
          sourceAwareCayleyPhase alpha •
            sourceAwareMarkedScaleInsertion (length : ℤ)
              (sourceAwareCayleyCoefficient
                (sourceAwareCayleyPhase alpha)
                (canonicalThetaSourceLocalBase radius) length)) := by
  exact sourceAwareCayleyEigenEquation_packet_residual
    alpha (sourceAwareCayleyPhase alpha)
    (canonicalThetaSourceLocalBase radius) length
    (sourceAwareCayleyPhase_identity_of_ne halpha)

/-- On the real centered axis the actual theta packet transports with a
unit-modulus phase, so no local profile energy is gained or lost from collar
to collar. -/
theorem norm_canonicalThetaSourceCoefficient
    {alpha : ℂ} (halpha : alpha.im = 0)
    (radius : ℝ) (depth : ℕ) :
    ‖sourceAwareCayleyCoefficient
        (sourceAwareCayleyPhase alpha)
        (canonicalThetaSourceLocalBase radius) depth‖ =
      ‖thetaKernelSourceCutoffProfile radius‖ := by
  calc
    ‖sourceAwareCayleyCoefficient
        (sourceAwareCayleyPhase alpha)
        (canonicalThetaSourceLocalBase radius) depth‖ =
      ‖canonicalThetaSourceLocalBase radius‖ :=
        norm_sourceAwareCayleyCoefficient_canonical
          halpha (canonicalThetaSourceLocalBase radius) depth
    _ = ‖thetaKernelSourceCutoffProfile radius‖ :=
      normalizedThetaSourceMemoryInjection.norm_map _

end

end NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer
end AnalyticEEP
end HatHull
end EEPRH
