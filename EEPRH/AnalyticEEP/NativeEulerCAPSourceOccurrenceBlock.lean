import EEPRH.AnalyticEEP.NativeEulerCAPSourceFacingColligation
import EEPRH.AnalyticEEP.NativeEulerMellinCellwiseEmbedding

/-!
# The source/occurrence block for one Euler--CAP cell

This file places the two already proved finite mechanisms on the same typed
carrier.

* primitive PF Hat refinement gives an isometric occurrence lift and an
  incidence-derived orthogonal detail channel;
* the multiplicative Fold tangent gives the source-facing Euler boundary
  reservoir.

The resulting one-cell theorem is exact.  If a source-coupled occurrence
state has the Euler-weighted readout as its visible coarsening and has the
norm dictated by the source reservoir, then its primitive occurrence detail
completes the augmented Green ledger.  No detail is defined from a desired
norm deficit.

The final section records the remaining construction boundary: at a closed
Euler port, existence of such an occurrence state on a nonzero mode forces
the centered left-half-plane inequality.  Thus the missing theorem is now
precisely the construction of this state from the primitive inter-role
source and CAP incidence, rather than another abstract positivity premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPSourceOccurrenceBlock

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPSourceFacingColligation
open NativeEulerMellinCellwiseEmbedding
open NativeSpectralHatCoupling
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## Positive occurrence colligation with Mellin/Hat coefficients -/

/-- Hilbert adjoint of one primitive cellwise PF refinement. -/
def mellinOccurrenceP
    (depth : ℕ) :
    MellinCAPHilbert depth.succ →L[ℝ] MellinCAPHilbert depth :=
  ContinuousLinearMap.adjoint
    (mellinCAPPureRefineIsometry depth).toContinuousLinearMap

/-- Coarsening a legal refined state recovers its parent. -/
@[simp]
theorem mellinOccurrenceP_W
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    mellinOccurrenceP depth
        (mellinCAPPureRefineIsometry depth state) = state := by
  change
    (ContinuousLinearMap.adjoint
          (mellinCAPPureRefineIsometry depth).toContinuousLinearMap ∘L
        (mellinCAPPureRefineIsometry depth).toContinuousLinearMap)
      state = state
  rw [(mellinCAPPureRefineIsometry depth).adjoint_comp_self]
  rfl

/-- The primitive coarsening is contractive. -/
theorem norm_mellinOccurrenceP_le
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    ‖mellinOccurrenceP depth state‖ ≤ ‖state‖ := by
  calc
    ‖mellinOccurrenceP depth state‖ ≤
        ‖mellinOccurrenceP depth‖ * ‖state‖ :=
      (mellinOccurrenceP depth).le_opNorm state
    _ =
        ‖(mellinCAPPureRefineIsometry depth).toContinuousLinearMap‖ *
          ‖state‖ := by
      unfold mellinOccurrenceP
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖state‖ := by
      exact mul_le_mul_of_nonneg_right
        (mellinCAPPureRefineIsometry depth).norm_toContinuousLinearMap_le
        (norm_nonneg state)
    _ = ‖state‖ := one_mul _

/-- Orthogonal visible occurrence block. -/
def mellinOccurrenceVisible
    (depth : ℕ) :
    MellinCAPHilbert depth.succ →L[ℝ] MellinCAPHilbert depth.succ :=
  (mellinCAPPureRefineIsometry depth).toContinuousLinearMap.comp
    (mellinOccurrenceP depth)

/-- Primitive occurrence remainder retained as the detail block. -/
def mellinOccurrenceDetail
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    MellinCAPHilbert depth.succ :=
  state - mellinOccurrenceVisible depth state

/-- Visible and detail occurrence blocks reconstruct the full state. -/
theorem mellinOccurrence_visible_add_detail
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinOccurrenceVisible depth state +
        mellinOccurrenceDetail depth state = state := by
  unfold mellinOccurrenceDetail
  abel

/-- The visible and detail occurrence blocks are orthogonal. -/
theorem mellinOccurrence_visible_orthogonal_detail
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    inner ℝ (mellinOccurrenceVisible depth state)
        (mellinOccurrenceDetail depth state) = 0 := by
  unfold mellinOccurrenceVisible mellinOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℝ
          ((mellinCAPPureRefineIsometry depth).toContinuousLinearMap
            (mellinOccurrenceP depth state)) state =
        inner ℝ (mellinOccurrenceP depth state)
          (mellinOccurrenceP depth state) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    (mellinCAPPureRefineIsometry depth).inner_map_map
      (mellinOccurrenceP depth state)
      (mellinOccurrenceP depth state)
  change
    inner ℝ (mellinOccurrenceP depth state)
          (mellinOccurrenceP depth state) -
        inner ℝ
          (mellinCAPPureRefineIsometry depth
            (mellinOccurrenceP depth state))
          (mellinCAPPureRefineIsometry depth
            (mellinOccurrenceP depth state)) = 0
  rw [hisometry]
  exact sub_self _

set_option maxHeartbeats 800000 in
/-- Primitive, positive, incidence-derived Pythagorean occurrence ledger. -/
theorem mellinOccurrence_energy
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    ‖state‖ ^ 2 =
      ‖mellinOccurrenceVisible depth state‖ ^ 2 +
        ‖mellinOccurrenceDetail depth state‖ ^ 2 := by
  calc
    ‖state‖ ^ 2 =
        ‖mellinOccurrenceVisible depth state +
          mellinOccurrenceDetail depth state‖ ^ 2 := by
      rw [mellinOccurrence_visible_add_detail]
    _ = ‖mellinOccurrenceVisible depth state‖ ^ 2 +
          ‖mellinOccurrenceDetail depth state‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (mellinOccurrenceVisible depth state)
          (mellinOccurrenceDetail depth state)
          (mellinOccurrence_visible_orthogonal_detail depth state)

/-! ## The exact source-to-occurrence construction target -/

/--
A finite occurrence state realizes the Euler source block when its visible
coarsening is exactly the weighted Mellin readout and its total occurrence
energy is the parent energy charged against the oriented source flux.
-/
structure EulerSourceOccurrenceRealization
    (cutoff : ℕ) (point : SpectralPoint)
    (depth : ℕ) (state : SpectralHatHilbert) where
  occurrence : MellinCAPHilbert depth.succ
  visible_coarsening :
    mellinOccurrenceP depth occurrence =
      mellinCAPJ depth
        (spectralForwardHierarchyTransfer point state)
  source_energy :
    ‖occurrence‖ ^ 2 =
      ‖mellinCAPJ depth state‖ ^ 2 -
        signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- The visible occurrence norm is exactly the weighted Mellin norm. -/
theorem realization_visible_norm
    {cutoff : ℕ} {point : SpectralPoint}
    {depth : ℕ} {state : SpectralHatHilbert}
    (realization :
      EulerSourceOccurrenceRealization cutoff point depth state) :
    ‖mellinOccurrenceVisible depth realization.occurrence‖ =
      ‖spectralForwardHierarchyTransfer point state‖ := by
  unfold mellinOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply,
    realization.visible_coarsening]
  change
    ‖mellinCAPPureRefineIsometry depth
        (mellinCAPJ depth
          (spectralForwardHierarchyTransfer point state))‖ = _
  rw [(mellinCAPPureRefineIsometry depth).norm_map,
    norm_mellinCAPJ]

/--
The promised one-cell Green identity.  Its detail is the primitive occurrence
remainder; its source term is the oriented CAP boundary flux.
-/
theorem realization_oneCell_signedGreen
    {cutoff : ℕ} {point : SpectralPoint}
    {depth : ℕ} {state : SpectralHatHilbert}
    (realization :
      EulerSourceOccurrenceRealization cutoff point depth state) :
    ‖state‖ ^ 2 -
        ‖spectralForwardHierarchyTransfer point state‖ ^ 2 =
      ‖mellinOccurrenceDetail depth realization.occurrence‖ ^ 2 +
        signedGreenFlux (canonicalEulerSourcePort cutoff point) := by
  have hoccurrence :=
    mellinOccurrence_energy depth realization.occurrence
  have hvisible := realization_visible_norm realization
  have hinput := norm_mellinCAPJ depth state
  have hsource := realization.source_energy
  rw [hvisible] at hoccurrence
  rw [hinput] at hsource
  nlinarith

/-- Wave-polarized form of the same local conservative ledger. -/
theorem realization_oneCell_wave_ledger
    {cutoff : ℕ} {point : SpectralPoint}
    {depth : ℕ} {state : SpectralHatHilbert}
    (realization :
      EulerSourceOccurrenceRealization cutoff point depth state) :
    ‖state‖ ^ 2 +
        boundaryWaveEnergy
          (canonicalEulerSourcePort cutoff point).incoming =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        ‖mellinOccurrenceDetail depth realization.occurrence‖ ^ 2 +
        boundaryWaveEnergy
          (canonicalEulerSourcePort cutoff point).outgoing := by
  have hgreen := realization_oneCell_signedGreen realization
  have hpolarized :=
    outgoingEnergy_sub_incomingEnergy
      (canonicalEulerSourcePort cutoff point)
  linarith

/-! ## Closed-port consequence and the exact remaining theorem -/

/--
At a closed Euler boundary, any primitive source/occurrence realization on a
nonzero mode forces the centered left-half-plane inequality.
-/
theorem leftHalfPlane_of_sourceOccurrenceRealization
    (cutoff : ℕ) (point : SpectralPoint)
    (depth : ℕ) (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (realization :
      EulerSourceOccurrenceRealization cutoff point depth state) :
    point.1 ≤ (1 / 2 : ℝ) := by
  have hclosed :=
    canonicalEulerSourcePort_closed_of_boundary_zero hzero
  have hflux :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
    rcases hclosed with ⟨hvalue, hnormal⟩
    simp [signedGreenFlux, hvalue, hnormal]
  have hoccNormSq :
      ‖realization.occurrence‖ ^ 2 = ‖state‖ ^ 2 := by
    rw [realization.source_energy, norm_mellinCAPJ, hflux, sub_zero]
  have hprojection :=
    norm_mellinOccurrenceP_le depth realization.occurrence
  rw [realization.visible_coarsening, norm_mellinCAPJ] at hprojection
  have hoccNonneg : 0 ≤ ‖realization.occurrence‖ := norm_nonneg _
  have hstateNonneg : 0 ≤ ‖state‖ := norm_nonneg _
  have hoccNorm : ‖realization.occurrence‖ = ‖state‖ := by
    nlinarith
  rw [hoccNorm] at hprojection
  exact
    (norm_spectralForwardHierarchyTransfer_le_iff point hstate).mp
      hprojection

/--
The unweighted primitive occurrence lift realizes the unit geometric shift,
not the parameter-weighted Euler transfer.
-/
def primitiveUnweightedOccurrence
    (depth : ℕ) (state : SpectralHatHilbert) :
    MellinCAPHilbert depth.succ :=
  mellinCAPPureRefineIsometry depth (mellinCAPJ depth state)

@[simp]
theorem primitiveUnweightedOccurrence_coarsening
    (depth : ℕ) (state : SpectralHatHilbert) :
    mellinOccurrenceP depth
        (primitiveUnweightedOccurrence depth state) =
      mellinCAPJ depth state := by
  simp [primitiveUnweightedOccurrence]

/--
The primitive occurrence lift has no orthogonal occurrence detail.  It is
exactly the visible PF-refinement range.
-/
@[simp]
theorem primitiveUnweightedOccurrence_detail
    (depth : ℕ) (state : SpectralHatHilbert) :
    mellinOccurrenceDetail depth
        (primitiveUnweightedOccurrence depth state) = 0 := by
  unfold mellinOccurrenceDetail mellinOccurrenceVisible
    primitiveUnweightedOccurrence
  rw [ContinuousLinearMap.comp_apply, mellinOccurrenceP_W]
  simp

/--
Consequently bare primitive refinement cannot secretly implement the
parameter-weighted Euler transfer away from the centered exponent.  If a
source/occurrence realization uses only the unweighted legal refinement,
its visible-coarsening equation forces `Re(s) = 1/2` on every nonzero mode.
-/
theorem centered_of_primitiveUnweightedOccurrence_realization
    {cutoff : ℕ} {point : SpectralPoint}
    {depth : ℕ} {state : SpectralHatHilbert}
    (hstate : state ≠ 0)
    (realization :
      EulerSourceOccurrenceRealization cutoff point depth state)
    (hprimitive :
      realization.occurrence =
        primitiveUnweightedOccurrence depth state) :
    point.1 = (1 / 2 : ℝ) := by
  have hcoarsening := realization.visible_coarsening
  rw [hprimitive, primitiveUnweightedOccurrence_coarsening] at hcoarsening
  have hnorm := congrArg norm hcoarsening
  rw [norm_mellinCAPJ, norm_mellinCAPJ,
    norm_spectralForwardHierarchyTransfer] at hnorm
  have hnormPos : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hmultiplier : hierarchyMultiplier point = 1 := by
    have hnonneg : 0 ≤ hierarchyMultiplier point :=
      (hierarchyMultiplier_pos point).le
    nlinarith
  exact
    (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
      point).mp hmultiplier

/-- Strict-right Euler weighting is impossible on the bare primitive lift. -/
theorem no_primitiveUnweightedOccurrence_realization_of_strictRight
    {cutoff : ℕ} {point : SpectralPoint}
    {depth : ℕ} {state : SpectralHatHilbert}
    (hstate : state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ ∃ realization :
        EulerSourceOccurrenceRealization cutoff point depth state,
      realization.occurrence =
        primitiveUnweightedOccurrence depth state := by
  rintro ⟨realization, hprimitive⟩
  have hcenter :=
    centered_of_primitiveUnweightedOccurrence_realization
      hstate realization hprimitive
  linarith

end

end NativeEulerCAPSourceOccurrenceBlock
end AnalyticEEP
end HatHull
end EEPRH
