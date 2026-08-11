import EEPRH.AnalyticEEP.NativeEulerMellinFiniteFactorization
import EEPRH.AnalyticEEP.NativeXiMellinBoundedSynthesis
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Finite factorization of the actual Hat-valued Mellin mode

The positive collar/tail factorization is transported through the already
constructed bounded Mellin-to-Hat synthesis.  This gives two concrete states
of `SpectralHatHilbert`: the finite visible Hat mode and its outer boundary
mode.  Their sum is exactly the distinguished paired Mellin Hat mode, and the
boundary mode converges to zero.

Because the parameter-weighted hierarchy transfer is linear, it also splits
exactly over these two finite ports.  This is the analytic `T = T_visible +
T_boundary` portion of the intended colligation.  It deliberately does not
claim that the visible term is the projection of the occurrence colligation;
that final arithmetic--geometric identification must be proved rather than
inserted as a definition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinFiniteHatModeFactorization

open scoped Topology RealInnerProductSpace
open Filter
open NativeEulerMellinCAPAnalyticCompletion
open NativeXiMellinBoundedSynthesis
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeXiMellinWeightedReadout
open NativeSpectralHatCoupling

noncomputable section

/-- Hat-valued Mellin mode visible inside the finite inflation collar. -/
def finiteVisibleMellinHatMode
    (sigma tau : ℝ) (depth : ℕ) : SpectralHatHilbert :=
  weightedMellinHatSynthesis
    (finiteHatMellinCollarState sigma tau depth)

/-- Hat-valued outer boundary mode beyond the finite inflation collar. -/
def finiteBoundaryMellinHatMode
    (sigma tau : ℝ) (depth : ℕ) : SpectralHatHilbert :=
  weightedMellinHatSynthesis
    (finiteHatMellinTailState sigma tau depth)

/-- Exact finite reconstruction of the distinguished paired Mellin mode. -/
theorem finiteVisibleMellinHatMode_add_boundary
    (sigma tau : ℝ) (depth : ℕ) :
    finiteVisibleMellinHatMode sigma tau depth +
        finiteBoundaryMellinHatMode sigma tau depth =
      pairedMellinHatMode sigma tau := by
  rw [finiteVisibleMellinHatMode,
    finiteBoundaryMellinHatMode,
    ← map_add,
    finiteHatMellinCollar_add_tail,
    weightedMellinHatSynthesis_weightedState]

/-- The synthesized finite boundary mode vanishes in the Hat Hilbert norm. -/
theorem finiteBoundaryMellinHatMode_tendsto_zero
    (sigma tau : ℝ) :
    Tendsto (finiteBoundaryMellinHatMode sigma tau)
      atTop (nhds 0) := by
  unfold finiteBoundaryMellinHatMode
  change
    Tendsto
      (weightedMellinHatSynthesis ∘
        finiteHatMellinTailState sigma tau)
      atTop (nhds 0)
  simpa only [map_zero] using
    (weightedMellinHatSynthesis.continuous.tendsto 0).comp
      (finiteHatMellinTailState_tendsto_zero sigma tau)

/-- The finite visible Hat modes converge to the complete Mellin Hat mode. -/
theorem finiteVisibleMellinHatMode_tendsto
    (sigma tau : ℝ) :
    Tendsto (finiteVisibleMellinHatMode sigma tau)
      atTop (nhds (pairedMellinHatMode sigma tau)) := by
  unfold finiteVisibleMellinHatMode
  have hmap :=
    (weightedMellinHatSynthesis.continuous.tendsto
      (weightedPairedMellinL2State sigma tau)).comp
        (finiteHatMellinCollarState_tendsto sigma tau)
  change
    Tendsto
      (weightedMellinHatSynthesis ∘
        finiteHatMellinCollarState sigma tau)
      atTop (nhds (pairedMellinHatMode sigma tau))
  simpa only [Function.comp_apply,
    weightedMellinHatSynthesis_weightedState] using hmap

/--
Exact finite factorization of the parameter-weighted hierarchy transfer on
the actual paired Mellin Hat mode.
-/
theorem spectralForwardHierarchyTransfer_finite_factorization
    (sigma tau : ℝ) (depth : ℕ) :
    spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau) =
      spectralForwardHierarchyTransfer (sigma, tau)
          (finiteVisibleMellinHatMode sigma tau depth) +
        spectralForwardHierarchyTransfer (sigma, tau)
          (finiteBoundaryMellinHatMode sigma tau depth) := by
  rw [← finiteVisibleMellinHatMode_add_boundary]
  exact map_add _ _ _

/-- The transferred finite boundary mode also vanishes in the limit. -/
theorem spectralForwardHierarchyTransfer_boundary_tendsto_zero
    (sigma tau : ℝ) :
    Tendsto
      (fun depth =>
        spectralForwardHierarchyTransfer (sigma, tau)
          (finiteBoundaryMellinHatMode sigma tau depth))
      atTop (nhds 0) := by
  change
    Tendsto
      ((spectralForwardHierarchyTransfer (sigma, tau)) ∘
        finiteBoundaryMellinHatMode sigma tau)
      atTop (nhds 0)
  simpa only [map_zero] using
    ((spectralForwardHierarchyTransfer (sigma, tau)).continuous.tendsto 0).comp
      (finiteBoundaryMellinHatMode_tendsto_zero sigma tau)

/-- The transferred finite visible modes converge to the full transfer. -/
theorem spectralForwardHierarchyTransfer_visible_tendsto
    (sigma tau : ℝ) :
    Tendsto
      (fun depth =>
        spectralForwardHierarchyTransfer (sigma, tau)
          (finiteVisibleMellinHatMode sigma tau depth))
      atTop
      (nhds
        (spectralForwardHierarchyTransfer (sigma, tau)
          (pairedMellinHatMode sigma tau))) := by
  exact
    ((spectralForwardHierarchyTransfer (sigma, tau)).continuous.tendsto
      (pairedMellinHatMode sigma tau)).comp
        (finiteVisibleMellinHatMode_tendsto sigma tau)

end

end NativeEulerMellinFiniteHatModeFactorization
end AnalyticEEP
end HatHull
end EEPRH
