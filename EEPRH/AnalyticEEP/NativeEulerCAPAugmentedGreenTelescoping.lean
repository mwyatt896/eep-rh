import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedSignedGreen

/-!
# Finite telescoping of the augmented Euler--CAP Green flux

This file glues the local signed Green ports constructed in
`NativeEulerCAPAugmentedSignedGreen`.  A cell between two oriented interfaces
sees the left interface with reversed orientation and the right interface
with forward orientation.  Its net signed flux is therefore

`flux(right) - flux(left)`.

Summing over a finite CAP chain cancels every internal interface exactly and
leaves only the terminal flux minus the initial flux.  The same cancellation
holds after any normalized refinement because the Fold tangent port itself is
refinement invariant.

This is the finite-cell telescoping part of the augmented Green route.  It
does not assert that the parameter-weighted Mellin transfer is the visible
block of the resulting colligation; that identification is audited
separately.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAugmentedGreenTelescoping

open scoped BigOperators RealInnerProductSpace
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFoldTangent
open NativeSpectralHatCoupling

noncomputable section

/--
Net signed flux of a cell bounded by a left and right interface.  The left
interface is viewed with reversed orientation by this cell.
-/
def cellNetSignedFlux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : SignedBoundaryPort H) : ℝ :=
  signedGreenFlux left.reverse + signedGreenFlux right

/-- A cell flux is terminal flux minus initial flux. -/
theorem cellNetSignedFlux_eq_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (left right : SignedBoundaryPort H) :
    cellNetSignedFlux left right =
      signedGreenFlux right - signedGreenFlux left := by
  rw [cellNetSignedFlux, signedGreenFlux_reverse]
  ring

/-- Sum of all oriented cell fluxes in a finite interface chain. -/
def finiteChainSignedFlux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (interfaces : ℕ → SignedBoundaryPort H)
    (length : ℕ) : ℝ :=
  ∑ index ∈ Finset.range length,
    cellNetSignedFlux (interfaces index) (interfaces (index + 1))

/--
Finite CAP Green telescoping: all internal interfaces cancel and only the two
external reservoirs remain.
-/
theorem finiteChainSignedFlux_eq_boundary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (interfaces : ℕ → SignedBoundaryPort H)
    (length : ℕ) :
    finiteChainSignedFlux interfaces length =
      signedGreenFlux (interfaces length) -
        signedGreenFlux (interfaces 0) := by
  simp_rw [finiteChainSignedFlux, cellNetSignedFlux_eq_sub]
  exact Finset.sum_range_sub (fun index =>
    signedGreenFlux (interfaces index)) length

/-- A closed interface chain has zero total signed boundary flux. -/
theorem finiteChainSignedFlux_closed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (interfaces : ℕ → SignedBoundaryPort H)
    (length : ℕ)
    (hclosed : interfaces length = interfaces 0) :
    finiteChainSignedFlux interfaces length = 0 := by
  rw [finiteChainSignedFlux_eq_boundary, hclosed, sub_self]

/-! ## Telescoping of augmented local balances -/

/-- A local cell with an explicit left and right boundary reservoir. -/
structure AugmentedGreenCell (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  input : H
  visible : H
  detail : H
  left : SignedBoundaryPort H
  right : SignedBoundaryPort H

/--
Local signed Green balance of a two-boundary cell.  Both boundary terms are
incidence traces; no positive residual is manufactured from the defect.
-/
def AugmentedGreenCell.IsConservative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (cell : AugmentedGreenCell H) : Prop :=
  ‖cell.input‖ ^ 2 - ‖cell.visible‖ ^ 2 =
    ‖cell.detail‖ ^ 2 +
      cellNetSignedFlux cell.left cell.right

/--
Sum of conservative local ledgers.  The right-hand boundary part is left in
cell form here; `finiteChainSignedFlux_eq_boundary` removes all internal
interfaces when the cells come from one shared interface chain.
-/
theorem sum_conservative_cells
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {count : ℕ}
    (cells : Fin count → AugmentedGreenCell H)
    (hconservative : ∀ index, (cells index).IsConservative) :
    (∑ index, (‖(cells index).input‖ ^ 2 -
      ‖(cells index).visible‖ ^ 2)) =
      (∑ index, ‖(cells index).detail‖ ^ 2) +
        ∑ index,
          cellNetSignedFlux (cells index).left (cells index).right := by
  calc
    (∑ index, (‖(cells index).input‖ ^ 2 -
        ‖(cells index).visible‖ ^ 2)) =
        ∑ index,
          (‖(cells index).detail‖ ^ 2 +
            cellNetSignedFlux (cells index).left (cells index).right) := by
              apply Finset.sum_congr rfl
              intro index _
              exact hconservative index
    _ = (∑ index, ‖(cells index).detail‖ ^ 2) +
          ∑ index,
            cellNetSignedFlux (cells index).left (cells index).right := by
              rw [Finset.sum_add_distrib]

/-! ## Refinement covariance of the complete finite chain -/

/-- Normalize one refinement step at every tangent interface. -/
def normalizedRefinedTangentInterfaces
    (interfaces : ℕ → EulerCAPJunctionVariation) :
    ℕ → SignedBoundaryPort SpectralHatHilbert :=
  fun index =>
    tangentOuterBoundaryPort
      (normalizeFoldTangentVariation
        (refineFoldTangentVariation (interfaces index)))

/-- The normalized refined interface chain is pointwise the original chain. -/
theorem normalizedRefinedTangentInterfaces_eq
    (interfaces : ℕ → EulerCAPJunctionVariation) :
    normalizedRefinedTangentInterfaces interfaces =
      fun index => tangentOuterBoundaryPort (interfaces index) := by
  funext index
  exact tangentOuterBoundaryPort_normalize_refine (interfaces index)

/-- Finite telescoped flux is invariant under normalized CAP refinement. -/
theorem finiteChainSignedFlux_normalized_refine
    (interfaces : ℕ → EulerCAPJunctionVariation)
    (length : ℕ) :
    finiteChainSignedFlux
        (normalizedRefinedTangentInterfaces interfaces) length =
      finiteChainSignedFlux
        (fun index => tangentOuterBoundaryPort (interfaces index)) length := by
  rw [normalizedRefinedTangentInterfaces_eq]

end

end NativeEulerCAPAugmentedGreenTelescoping
end AnalyticEEP
end HatHull
end EEPRH
