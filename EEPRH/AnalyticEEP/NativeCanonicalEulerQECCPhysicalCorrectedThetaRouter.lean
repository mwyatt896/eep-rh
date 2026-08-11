import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceBalance
import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier

/-!
# Corrected-carrier theta source on the physical QECC hierarchy

The older authenticated theta router is based on the finite multiplicative
Euler junction.  The corrected all-strip carrier instead has

`C = W * M`, `B = 1/2 + C`,

with `M` the paired theta--Mellin current.  This file constructs the hierarchy
source potential directly from that corrected carrier and proves that its
phase-valued arithmetic trace and Hilbert-valued physical trace commute.

The construction supplies exact finite collar telescoping and an Xi exterior
channel on the same carrier.  It deliberately does not assert decay of the
outer source trace or the Dirichlet-to-Neumann dominance estimate isolated in
`NativeCanonicalEulerQECCPhysicalThetaSourceBalance`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter

open scoped BigOperators RealInnerProductSpace
open NativeCanonicalEulerCAPCoordinates
open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPTileFirstLedger
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling

noncomputable section

/-! The corrected carrier chart and the older spectral ledger expose the
same real-line embedding under two qualified names.  Keep the crosswalk
explicit so that the arithmetic/physical commuting square never depends on
namespace resolution. -/

@[simp]
theorem canonicalPhaseRealScale_eq_intrinsicPhaseRealScale
    (scale : ℝ) :
    NativeCanonicalEulerCAPCoordinates.phaseRealScale scale =
      NativeIntrinsicEulerCAPCurrent.phaseRealScale scale :=
  rfl

/-! ## Corrected phase-valued hierarchy channels -/

/-- Corrected theta--Mellin collar transported to one natural hierarchy
level by the multiplier owned by the carrier. -/
def carrierCorrectedThetaCollarPotential
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) : PhaseScalar :=
  phaseRealScale (carrierHierarchyMultiplier carrier ^ level) *
    carrierCollarSource carrier

/-- Corrected completed-boundary return transported on the same hierarchy. -/
def carrierCorrectedThetaExteriorPotential
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) : PhaseScalar :=
  phaseRealScale (carrierHierarchyMultiplier carrier ^ level) *
    carrierBoundarySource carrier

/-- Inward-oriented finite collar seam. -/
def carrierCorrectedThetaCollarSeam
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) : PhaseScalar :=
  carrierCorrectedThetaCollarPotential carrier level -
    carrierCorrectedThetaCollarPotential carrier (level + 1)

@[simp]
theorem carrierCorrectedThetaCollarPotential_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierCorrectedThetaCollarPotential carrier 0 =
      carrierCollarSource carrier := by
  simp [carrierCorrectedThetaCollarPotential, phaseRealScale]

@[simp]
theorem carrierCorrectedThetaExteriorPotential_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierCorrectedThetaExteriorPotential carrier 0 =
      carrierBoundarySource carrier := by
  simp [carrierCorrectedThetaExteriorPotential, phaseRealScale]

/-- The corrected collar seam is exactly the carrier-owned scale finite
difference at every natural depth. -/
theorem carrierCorrectedThetaCollarSeam_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) :
    carrierCorrectedThetaCollarSeam carrier level =
      phaseRealScale
          (carrierHierarchyMultiplier carrier ^ level -
            carrierHierarchyMultiplier carrier ^ (level + 1)) *
        carrierCollarSource carrier := by
  unfold carrierCorrectedThetaCollarSeam
    carrierCorrectedThetaCollarPotential
  rw [← sub_mul]
  simp only [phaseRealScale, map_sub]

/-- Exact finite cancellation of all internal corrected collar seams. -/
theorem finiteCarrierCorrectedThetaCollarSeam_telescopes
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (length : ℕ) :
    ∑ level ∈ Finset.range length,
        carrierCorrectedThetaCollarSeam carrier level =
      carrierCorrectedThetaCollarPotential carrier 0 -
        carrierCorrectedThetaCollarPotential carrier length := by
  unfold carrierCorrectedThetaCollarSeam
  simpa using Finset.sum_range_sub'
    (f := carrierCorrectedThetaCollarPotential carrier) length

/-- The exterior channel closes at every hierarchy level when the same
carrier's native Xi boundary is zero. -/
theorem carrierCorrectedThetaExteriorPotential_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierCorrectedThetaExteriorPotential carrier level = 0 := by
  rw [carrierCorrectedThetaExteriorPotential,
    carrierBoundarySource_eq_nativeXiEEP, hzero, mul_zero]

/-! ## The phase-to-physical commuting square -/

/-- Hilbert readout of the corrected phase collar. -/
def carrierCorrectedThetaCollarMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) : SpectralHatHilbert :=
  traceMode (carrierCorrectedThetaCollarPotential carrier level)

/-- Hilbert readout of the corrected inward seam. -/
def carrierCorrectedThetaCollarSeamMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) : SpectralHatHilbert :=
  traceMode (carrierCorrectedThetaCollarSeam carrier level)

/-- Reading after arithmetic scale transport equals transporting the same
readout in the physical QECC hierarchy. -/
theorem carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) :
    carrierCorrectedThetaCollarMode carrier level =
      carrierPhysicalHierarchyPotential carrier level := by
  unfold carrierCorrectedThetaCollarMode
    carrierCorrectedThetaCollarPotential
    carrierPhysicalHierarchyPotential carrierCollarMode traceMode
  exact spectralHatMultiplication_phaseRealScale
    (carrierHierarchyMultiplier carrier ^ level)
    (carrierCollarSource carrier)

/-- The phase seam and the physical inward differential are the same
same-current object. -/
theorem carrierCorrectedThetaCollarSeamMode_eq_physicalInwardDifferential
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℕ) :
    carrierCorrectedThetaCollarSeamMode carrier level =
      physicalHierarchyInwardDifferential
        (carrierPhysicalHierarchyPotential carrier) level := by
  rw [carrierCorrectedThetaCollarSeamMode,
    carrierCorrectedThetaCollarSeam_eq]
  unfold traceMode
  rw [canonicalPhaseRealScale_eq_intrinsicPhaseRealScale]
  rw [spectralHatMultiplication_phaseRealScale]
  change
    (carrierHierarchyMultiplier carrier ^ level -
        carrierHierarchyMultiplier carrier ^ (level + 1)) •
        carrierCollarMode carrier =
      carrierHierarchyMultiplier carrier ^ level •
          carrierCollarMode carrier -
        carrierHierarchyMultiplier carrier ^ (level + 1) •
          carrierCollarMode carrier
  exact sub_smul _ _ _

/-- The root/source trace in the finite Green law is the pairing of the
corrected theta collar with its first corrected theta seam. -/
theorem carrierPhysicalHierarchyRootSourceTrace_eq_correctedThetaPairing
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierPhysicalHierarchyRootSourceTrace carrier =
      2 * inner ℝ
        (carrierCorrectedThetaCollarMode carrier 0)
        (carrierCorrectedThetaCollarSeamMode carrier 0) := by
  rw [carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential,
    carrierCorrectedThetaCollarSeamMode_eq_physicalInwardDifferential]
  rfl

/-! ## All-depth tile-native provenance -/

/-- The corrected router reads the same normalized source at every finite
tile depth before applying its hierarchy-scale transport. -/
theorem carrierCorrectedThetaCollarPotential_from_normalizedSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (tileDepth level : ℕ) :
    carrierCorrectedThetaCollarPotential carrier level =
      phaseRealScale (carrierHierarchyMultiplier carrier ^ level) *
        normalizedSourceAt carrier tileDepth
          NativeEulerCAPTileFirst.collarCell 1 := by
  rw [normalizedSourceAt_eq_rootSource]
  unfold carrierCorrectedThetaCollarPotential carrierCollarSource
  simp only [canonicalPhaseRealScale_eq_intrinsicPhaseRealScale]

/-- Closed certificate for the corrected arithmetic/physical commuting
square.  It contains no decay, dominance, or zero-selection field. -/
structure QECCPhysicalCorrectedThetaRouterCertificate : Prop where
  allDepth :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau)
      (tileDepth level : ℕ),
      carrierCorrectedThetaCollarPotential carrier level =
        phaseRealScale (carrierHierarchyMultiplier carrier ^ level) *
          normalizedSourceAt carrier tileDepth
            NativeEulerCAPTileFirst.collarCell 1
  physicalRead :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau)
      (level : ℕ),
      carrierCorrectedThetaCollarMode carrier level =
        carrierPhysicalHierarchyPotential carrier level
  telescope :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau)
      (length : ℕ),
      ∑ level ∈ Finset.range length,
          carrierCorrectedThetaCollarSeam carrier level =
        carrierCorrectedThetaCollarPotential carrier 0 -
          carrierCorrectedThetaCollarPotential carrier length

theorem qecCPhysicalCorrectedThetaRouterCertificate :
    QECCPhysicalCorrectedThetaRouterCertificate where
  allDepth := carrierCorrectedThetaCollarPotential_from_normalizedSource
  physicalRead :=
    carrierCorrectedThetaCollarMode_eq_physicalHierarchyPotential
  telescope := finiteCarrierCorrectedThetaCollarSeam_telescopes

end

end NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter
end AnalyticEEP
end HatHull
end EEPRH
