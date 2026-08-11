import EEPRH.AnalyticEEP.NativeEulerMellinScaleMemoryColligation
import EEPRH.AnalyticEEP.NativeEulerMellinFiniteFactorization

/-!
# The finite Euler--Mellin Xi certificate in the scale-memory colligation

This file joins two constructions which were previously proved separately:

* the incidence-derived positive scale-memory colligation on the actual
  Mellin/CAP occurrence carrier;
* the exact finite collar/tail factorization of the native EEP Xi boundary.

At each analytic cutoff, the canonical visible collar is routed through the
fixed colligation.  Its occurrence memory is the authenticated role-separated
CAP detail, its coarsened visible output is the parameter-weighted Mellin
transfer, and the omitted analytic boundary mode tends to zero.  In parallel,
the finite native Xi readout plus its independently constructed outer defect
is exactly the completed native Xi value.

No Xi-zero, half-plane, passivity, or RH premise occurs in these
constructions.  The final zero corollary only rewrites the already proved
factorization under an explicitly supplied native Xi-zero hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinScaleMemoryXiFactorization

open scoped Topology RealInnerProductSpace
open Filter
open NativeCriticalStripDependency
open NativeSpectralHatCoupling
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeSpectralEulerHalfPlane
open NativeEulerMellinCellwiseEmbedding
open NativeEulerCAPSourceOccurrenceBlock
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerMellinCAPAnalyticCompletion
open NativeEulerMellinFiniteFactorization
open NativeEulerMellinFiniteHatModeFactorization
open NativeEulerMellinScaleMemoryColligation

noncomputable section

/-! ## Canonical finite input and output -/

/-- The canonical finite collar, refined into authenticated occurrences and
equipped with empty incoming scale memory. -/
def finiteCanonicalEulerScaleMemoryInput
    (sourceCutoff : ℕ) (sigma tau : ℝ) (analyticDepth : ℕ) :
    MellinScaleMemoryState 0 :=
  canonicalEulerScaleMemoryInput sourceCutoff (sigma, tau)
    (finiteVisibleMellinHatMode sigma tau analyticDepth)

/-- Output of the fixed incidence colligation on the canonical finite
Euler--Mellin collar. -/
def finiteCanonicalEulerScaleMemoryOutput
    (sourceCutoff : ℕ) (sigma tau : ℝ) (analyticDepth : ℕ) :
    MellinScaleMemoryState 0 :=
  canonicalEulerScaleMemoryOutput sourceCutoff (sigma, tau)
    (finiteVisibleMellinHatMode sigma tau analyticDepth)

/-- The finite output memory is the canonical ten-slot occurrence detail,
not a residual chosen from a desired norm inequality. -/
theorem finiteCanonicalEulerScaleMemoryOutput_memory
    (sourceCutoff : ℕ) (sigma tau : ℝ) (analyticDepth : ℕ) :
    (finiteCanonicalEulerScaleMemoryOutput
        sourceCutoff sigma tau analyticDepth).memory =
      roleSeparatedEulerSourceDetail sourceCutoff (sigma, tau) := by
  exact canonicalEulerScaleMemoryOutput_memory
    sourceCutoff (sigma, tau)
      (finiteVisibleMellinHatMode sigma tau analyticDepth)

/-- Coarsening the finite visible output gives exactly the weighted Mellin
transport of the finite Hat collar. -/
theorem finiteCanonicalEulerScaleMemoryOutput_visible_coarsening
    (sourceCutoff : ℕ) (sigma tau : ℝ) (analyticDepth : ℕ) :
    mellinOccurrenceP 0
        (finiteCanonicalEulerScaleMemoryOutput
          sourceCutoff sigma tau analyticDepth).visible =
      mellinCAPJ 0
        (spectralForwardHierarchyTransfer (sigma, tau)
          (finiteVisibleMellinHatMode sigma tau analyticDepth)) := by
  exact canonicalEulerScaleMemoryOutput_visible_coarsening
    sourceCutoff (sigma, tau)
      (finiteVisibleMellinHatMode sigma tau analyticDepth)

/-- The fixed colligation redistributes the finite authenticated occurrence
energy exactly between its visible and memory ports. -/
theorem finiteCanonicalEulerScaleMemoryOutput_energy
    (sourceCutoff : ℕ) (sigma tau : ℝ) (analyticDepth : ℕ) :
    MellinScaleMemoryState.energy
        (finiteCanonicalEulerScaleMemoryOutput
          sourceCutoff sigma tau analyticDepth) =
      ‖roleSeparatedEulerOccurrenceCandidate sourceCutoff (sigma, tau)
          (finiteVisibleMellinHatMode sigma tau analyticDepth)‖ ^ 2 := by
  exact canonicalEulerScaleMemoryOutput_energy
    sourceCutoff (sigma, tau)
      (finiteVisibleMellinHatMode sigma tau analyticDepth)

/-! ## The analytic boundary port -/

/-- Coarsened hierarchy transfer of the explicit finite outer Mellin mode. -/
def finiteCanonicalEulerBoundaryTransfer
    (sigma tau : ℝ) (analyticDepth : ℕ) : MellinCAPHilbert 0 :=
  mellinCAPJ 0
    (spectralForwardHierarchyTransfer (sigma, tau)
      (finiteBoundaryMellinHatMode sigma tau analyticDepth))

/-- The full paired Mellin transport is exactly the colligation's coarsened
visible output plus the independently constructed analytic boundary port. -/
theorem finiteCanonicalEuler_visible_add_boundary
    (sourceCutoff : ℕ) (sigma tau : ℝ) (analyticDepth : ℕ) :
    mellinCAPJ 0
        (spectralForwardHierarchyTransfer (sigma, tau)
          (pairedMellinHatMode sigma tau)) =
      mellinOccurrenceP 0
          (finiteCanonicalEulerScaleMemoryOutput
            sourceCutoff sigma tau analyticDepth).visible +
        finiteCanonicalEulerBoundaryTransfer sigma tau analyticDepth := by
  rw [spectralForwardHierarchyTransfer_finite_factorization]
  rw [map_add]
  rw [finiteCanonicalEulerScaleMemoryOutput_visible_coarsening]
  rfl

/-- The coarsened analytic boundary port vanishes under Hat refinement. -/
theorem finiteCanonicalEulerBoundaryTransfer_tendsto_zero
    (sigma tau : ℝ) :
    Tendsto (finiteCanonicalEulerBoundaryTransfer sigma tau)
      atTop (nhds 0) := by
  change
    Tendsto
      ((mellinCAPJ 0) ∘
        (fun analyticDepth =>
          spectralForwardHierarchyTransfer (sigma, tau)
            (finiteBoundaryMellinHatMode sigma tau analyticDepth)))
      atTop (nhds 0)
  simpa only [map_zero] using
    ((mellinCAPJ 0).continuous.tendsto 0).comp
      (spectralForwardHierarchyTransfer_boundary_tendsto_zero sigma tau)

/-! ## Exact finite native Xi seam -/

/-- The native scalar seam retained by the finite collar and its outer port. -/
def finiteCanonicalEulerXiSeam
    (sigma tau : ℝ) (analyticDepth : ℕ) : PhaseScalar :=
  finiteHatNativeXiReadout sigma tau analyticDepth +
    finiteHatNativeXiBoundaryDefect sigma tau analyticDepth

/-- The finite seam is exactly the completed native EEP Xi value. -/
theorem finiteCanonicalEulerXiSeam_eq_nativeXiEEP
    (sigma tau : ℝ) (analyticDepth : ℕ) :
    finiteCanonicalEulerXiSeam sigma tau analyticDepth =
      NativeCompletedXiEEP.nativeXiEEP sigma tau := by
  exact finiteHatNativeXiReadout_add_boundaryDefect
    sigma tau analyticDepth

/-- At a completed native Xi zero, the *combined* finite seam closes.  The
visible finite readout is not incorrectly asserted to vanish separately. -/
theorem finiteCanonicalEulerXiSeam_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0)
    (analyticDepth : ℕ) :
    finiteCanonicalEulerXiSeam sigma tau analyticDepth = 0 := by
  rw [finiteCanonicalEulerXiSeam_eq_nativeXiEEP, hzero]

/-- The finite visible Xi readout is balanced exactly by the explicit outer
defect at every completed native Xi zero. -/
theorem finiteHatNativeXiReadout_eq_neg_boundaryDefect_of_zero
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0)
    (analyticDepth : ℕ) :
    finiteHatNativeXiReadout sigma tau analyticDepth =
      -finiteHatNativeXiBoundaryDefect sigma tau analyticDepth := by
  apply eq_neg_of_add_eq_zero_left
  exact finiteCanonicalEulerXiSeam_eq_zero_of_nativeXiEEP_eq_zero
    hzero analyticDepth

end

end NativeEulerMellinScaleMemoryXiFactorization
end AnalyticEEP
end HatHull
end EEPRH
