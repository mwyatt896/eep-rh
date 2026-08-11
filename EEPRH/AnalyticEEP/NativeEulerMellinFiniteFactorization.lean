import EEPRH.AnalyticEEP.NativeEulerCAPOccurrencePorts
import EEPRH.AnalyticEEP.NativeEulerMellinCAPAnalyticCompletion

/-!
# Exact finite Euler--Mellin CAP factorization

This file packages the finite positive factorization that is already present
in the completed weighted Mellin carrier and keeps its boundary defect
explicit.  At Hat depth `n`, the complete state splits into the visible
collar and the unmatched outer tail.  Their supports are disjoint, so this is
an exact Pythagorean factorization rather than a scalar residual definition.

The bounded Mellin readout then splits the finite Xi response into a visible
finite term and a boundary defect.  The defect is constructed from the tail
port itself and tends to zero under Hat inflation.  It is never defined as
`full - visible`; that equality is proved from the port decomposition.

Together with `NativeEulerCAPOccurrencePorts`, this separates the two finite
lossless mechanisms:

* source-authenticated Hat substitution is lossless when occurrence/detail
  labels are retained;
* analytic completion is lossless when the outer scale-tail port is retained.

No zero-location, passivity, or critical-line assumption is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinFiniteFactorization

open scoped Topology
open Filter MeasureTheory
open NativeEulerMellinCAPAnalyticCompletion
open NativePhaseHolomorphy
open NativeSplitMellinContinuation
open NativeXiHolomorphy
open NativeXiMellinWeightedReadout
open NativeSpectralEulerHalfPlane

noncomputable section

/--
One finite lossless Euler--Mellin state factorization.  The visible and
boundary ports live in the same fixed positive Hilbert carrier.
-/
structure FiniteEulerMellinCAPFactorization
    (sigma tau : ℝ) (depth : ℕ) where
  /-- Completed input state. -/
  source : Lp EuclideanPhase 2 weightedLargeTimeMeasure
  /-- State visible inside the finite Hat collar. -/
  visible : Lp EuclideanPhase 2 weightedLargeTimeMeasure
  /-- Unmatched outer boundary port. -/
  boundary : Lp EuclideanPhase 2 weightedLargeTimeMeasure
  /-- Finite gluing reconstructs the completed state. -/
  reconstruct : visible + boundary = source
  /-- The two ports are orthogonal. -/
  orthogonal : inner ℝ visible boundary = 0

/-- Canonical factorization at one genuine Hat inflation cutoff. -/
def finiteEulerMellinCAPFactorization
    (sigma tau : ℝ) (depth : ℕ) :
    FiniteEulerMellinCAPFactorization sigma tau depth where
  source := weightedPairedMellinL2State sigma tau
  visible := finiteHatMellinCollarState sigma tau depth
  boundary := finiteHatMellinTailState sigma tau depth
  reconstruct := finiteHatMellinCollar_add_tail sigma tau depth
  orthogonal := finiteHatMellinCollar_orthogonal_tail sigma tau depth

/-- The finite factorization has the exact positive energy ledger. -/
theorem FiniteEulerMellinCAPFactorization.energy
    {sigma tau : ℝ} {depth : ℕ}
    (factorization :
      FiniteEulerMellinCAPFactorization sigma tau depth) :
    ‖factorization.source‖ ^ 2 =
      ‖factorization.visible‖ ^ 2 +
        ‖factorization.boundary‖ ^ 2 := by
  rw [← factorization.reconstruct]
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      factorization.visible factorization.boundary
      factorization.orthogonal

/-- Scalar multiplier applied to both the visible and boundary readouts. -/
def finiteXiMellinMultiplier
    (sigma tau : ℝ) : EuclideanPhase :=
  euclideanQuarter *
    (euclideanMk sigma tau * (euclideanMk sigma tau - 1))

/--
The actual unmatched finite Xi boundary port.  It is read directly from the
outer Mellin tail and is not introduced as a difference of scalar answers.
-/
def finiteHatEuclideanXiBoundaryDefect
    (sigma tau : ℝ) (depth : ℕ) : EuclideanPhase :=
  finiteXiMellinMultiplier sigma tau *
    weightedMellinReadout
      (finiteHatMellinTailState sigma tau depth)

/--
Exact finite scalar factorization: visible finite Xi response plus the
unmatched boundary port equals the completed intrinsic Xi response.
-/
theorem finiteHatEuclideanXiReadout_add_boundaryDefect
    (sigma tau : ℝ) (depth : ℕ) :
    finiteHatEuclideanXiReadout sigma tau depth +
        finiteHatEuclideanXiBoundaryDefect sigma tau depth =
      euclideanXiEEP (euclideanMk sigma tau) := by
  unfold finiteHatEuclideanXiReadout
    finiteHatEuclideanXiBoundaryDefect
    finiteXiMellinMultiplier
    euclideanXiEEP
  rw [← weightedMellinReadout_weightedState sigma tau]
  have hreadout :
      weightedMellinReadout
          (finiteHatMellinCollarState sigma tau depth) +
        weightedMellinReadout
          (finiteHatMellinTailState sigma tau depth) =
      weightedMellinReadout
        (weightedPairedMellinL2State sigma tau) := by
    rw [← map_add, finiteHatMellinCollar_add_tail]
  rw [← hreadout]
  ring

/-- The boundary defect is fixed by critical reflection at every depth. -/
theorem finiteHatEuclideanXiBoundaryDefect_reflection
    (sigma tau : ℝ) (depth : ℕ) :
    finiteHatEuclideanXiBoundaryDefect
        (reflectedSigma sigma) (-tau) depth =
      finiteHatEuclideanXiBoundaryDefect sigma tau depth := by
  unfold finiteHatEuclideanXiBoundaryDefect
    finiteXiMellinMultiplier
  rw [finiteHatMellinTailState_reflection]
  have hpoint :
      euclideanMk (reflectedSigma sigma) (-tau) =
        1 - euclideanMk sigma tau := by
    rw [← euclideanMk_one, euclideanMk_sub]
    simp [reflectedSigma]
  rw [hpoint]
  ring

/-- The explicit outer boundary port vanishes under analytic completion. -/
theorem finiteHatEuclideanXiBoundaryDefect_tendsto_zero
    (sigma tau : ℝ) :
    Tendsto (finiteHatEuclideanXiBoundaryDefect sigma tau)
      atTop (nhds 0) := by
  have htail := finiteHatMellinTailState_tendsto_zero sigma tau
  have hreadout :
      Tendsto
        (fun depth =>
          weightedMellinReadout
            (finiteHatMellinTailState sigma tau depth))
        atTop (nhds 0) := by
    change
      Tendsto
        (weightedMellinReadout ∘
          finiteHatMellinTailState sigma tau)
        atTop (nhds 0)
    simpa using
      (weightedMellinReadout.continuous.tendsto 0).comp htail
  unfold finiteHatEuclideanXiBoundaryDefect
  simpa using
    (tendsto_const_nhds.mul hreadout)

/-- The finite visible response converges because its explicit defect dies. -/
theorem finiteHatEuclideanXiReadout_tendsto_via_factorization
    (sigma tau : ℝ) :
    Tendsto (finiteHatEuclideanXiReadout sigma tau) atTop
      (nhds (euclideanXiEEP (euclideanMk sigma tau))) := by
  have hsum :
      (fun depth =>
          finiteHatEuclideanXiReadout sigma tau depth +
            finiteHatEuclideanXiBoundaryDefect sigma tau depth) =
        fun _depth => euclideanXiEEP (euclideanMk sigma tau) := by
    funext depth
    exact
      finiteHatEuclideanXiReadout_add_boundaryDefect
        sigma tau depth
  have hdefect :=
    finiteHatEuclideanXiBoundaryDefect_tendsto_zero sigma tau
  have hconstant :
      Tendsto
        (fun _depth : ℕ => euclideanXiEEP (euclideanMk sigma tau))
        atTop
        (nhds (euclideanXiEEP (euclideanMk sigma tau))) :=
    tendsto_const_nhds
  have hdifference := hconstant.sub hdefect
  convert hdifference using 1
  · funext depth
    have hfactor :=
      finiteHatEuclideanXiReadout_add_boundaryDefect
        sigma tau depth
    apply eq_sub_of_add_eq
    exact hfactor
  · simp

/--
At a completed intrinsic zero, the finite visible response is exactly the
negative outer boundary defect.  No finite stage is incorrectly asserted to
vanish on its own.
-/
theorem finiteHatEuclideanXiReadout_eq_neg_boundaryDefect_of_zero
    {sigma tau : ℝ}
    (hzero : euclideanXiEEP (euclideanMk sigma tau) = 0)
    (depth : ℕ) :
    finiteHatEuclideanXiReadout sigma tau depth =
      -finiteHatEuclideanXiBoundaryDefect sigma tau depth := by
  apply eq_neg_of_add_eq_zero_left
  rw [finiteHatEuclideanXiReadout_add_boundaryDefect,
    hzero]

/-- Native EEP transport of the explicit finite boundary defect. -/
def finiteHatNativeXiBoundaryDefect
    (sigma tau : ℝ) (depth : ℕ) : PhaseScalar :=
  euclideanToPhase
    (finiteHatEuclideanXiBoundaryDefect sigma tau depth)

/-- The same exact factorization in the native two-coordinate EEP phase. -/
theorem finiteHatNativeXiReadout_add_boundaryDefect
    (sigma tau : ℝ) (depth : ℕ) :
    finiteHatNativeXiReadout sigma tau depth +
        finiteHatNativeXiBoundaryDefect sigma tau depth =
      NativeCompletedXiEEP.nativeXiEEP sigma tau := by
  unfold finiteHatNativeXiReadout
    finiteHatNativeXiBoundaryDefect
  change
    euclideanPhaseRingEquiv
          (finiteHatEuclideanXiReadout sigma tau depth) +
        euclideanPhaseRingEquiv
          (finiteHatEuclideanXiBoundaryDefect sigma tau depth) =
      NativeCompletedXiEEP.nativeXiEEP sigma tau
  rw [← euclideanPhaseRingEquiv.map_add,
    finiteHatEuclideanXiReadout_add_boundaryDefect]
  exact euclideanToPhase_xiEEP sigma tau

end

end NativeEulerMellinFiniteFactorization
end AnalyticEEP
end HatHull
end EEPRH
