import EEPRH.AnalyticEEP.NativeParameterizedHierarchyTransfer
import EEPRH.AnalyticEEP.NativeXiMellinEnergy
import EEPRH.AnalyticEEP.NativeXiScaleCyclicSector

/-!
# Concrete native Xi Mellin-mode selection boundary

The parameter-sensitive hierarchy transfer was first constructed on the
one-channel Hat scale carrier, while the paired Mellin zero-mode is a
concrete state of the two-channel carrier.  This file closes that type gap.

For a native spectral point `p`, define the two-channel transfer

`Tₚ = η₊ ^ (p.re - 1/2) • U₂`,

where `U₂` is the diagonal unitary Hat inflation shift.  Its exact norm law
shows that it is contractive on any nonzero two-channel state exactly when
`p.re ≤ 1/2`.

The paired Mellin mode is already proved nonzero at every native Xi zero.
We therefore define the concrete arithmetic selection statement saying that
every such mode is forward contractive.  Exact Xi reflection then proves
that this selection statement is equivalent to the native critical-line
law.

No inhabitant of the selection statement is constructed here.  The result
does not prove RH; it replaces the former abstract passivity premise with a
fully concrete operator statement about an explicitly constructed mode.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinSelectionBoundary

open scoped Classical RealInnerProductSpace
open NativeCriticalStripDependency
open NativeParameterizedHierarchyTransfer
open NativeSpectralHatCoupling
open NativeXiCyclic
open NativeXiMellinEnergy
open NativeCompletedXiEEP
open NativeSplitMellinContinuation

noncomputable section

/-! ## Two-channel parameter-sensitive hierarchy transfer -/

/-- Parameter-weighted diagonal Hat inflation on the two-channel carrier. -/
def spectralForwardHierarchyTransfer
    (point : SpectralPoint) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  hierarchyMultiplier point • coupledHatScaleShiftCLM

/-- Reflected parameter-weighted deflation on the two-channel carrier. -/
def spectralReflectedReverseHierarchyTransfer
    (point : SpectralPoint) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  hierarchyMultiplier (criticalReflect point) •
    coupledHatScaleUnshiftCLM

@[simp]
theorem spectralForwardHierarchyTransfer_apply
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    spectralForwardHierarchyTransfer point state =
      hierarchyMultiplier point •
        coupledHatScaleShiftEquiv state :=
  rfl

@[simp]
theorem spectralReflectedReverseHierarchyTransfer_apply
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    spectralReflectedReverseHierarchyTransfer point state =
      hierarchyMultiplier (criticalReflect point) •
        coupledHatScaleShiftEquiv.symm state :=
  rfl

/-- Exact norm scaling of the two-channel forward hierarchy transfer. -/
theorem norm_spectralForwardHierarchyTransfer
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    ‖spectralForwardHierarchyTransfer point state‖ =
      hierarchyMultiplier point * ‖state‖ := by
  rw [spectralForwardHierarchyTransfer_apply,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point),
    coupledHatScaleShiftEquiv.norm_map]

/-- Exact norm scaling of the two-channel reflected reverse transfer. -/
theorem norm_spectralReflectedReverseHierarchyTransfer
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    ‖spectralReflectedReverseHierarchyTransfer point state‖ =
      hierarchyMultiplier (criticalReflect point) *
        ‖state‖ := by
  rw [spectralReflectedReverseHierarchyTransfer_apply,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos
      (hierarchyMultiplier_pos (criticalReflect point)),
    coupledHatScaleShiftEquiv.symm.norm_map]

/--
The two-channel forward transfer is contractive on a nonzero state exactly
on the centered left half-plane.
-/
theorem norm_spectralForwardHierarchyTransfer_le_iff
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0) :
    ‖spectralForwardHierarchyTransfer point state‖ ≤
        ‖state‖ ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  rw [norm_spectralForwardHierarchyTransfer,
    ← hierarchyMultiplier_le_one_iff point]
  have hnorm : 0 < ‖state‖ :=
    norm_pos_iff.mpr hstate
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/--
The two-channel reflected reverse transfer is contractive on a nonzero state
exactly on the centered right half-plane.
-/
theorem norm_spectralReflectedReverseHierarchyTransfer_le_iff
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0) :
    ‖spectralReflectedReverseHierarchyTransfer point state‖ ≤
        ‖state‖ ↔
      (1 / 2 : ℝ) ≤ point.1 := by
  rw [norm_spectralReflectedReverseHierarchyTransfer,
    ← hierarchyMultiplier_reflect_le_one_iff point]
  have hnorm : 0 < ‖state‖ :=
    norm_pos_iff.mpr hstate
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Bidirectional two-channel contractivity is exactly centered. -/
theorem spectral_bidirectional_contractivity_iff_centered
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0) :
    (‖spectralForwardHierarchyTransfer point state‖ ≤
          ‖state‖ ∧
        ‖spectralReflectedReverseHierarchyTransfer point state‖ ≤
          ‖state‖) ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [
    norm_spectralForwardHierarchyTransfer_le_iff point hstate,
    norm_spectralReflectedReverseHierarchyTransfer_le_iff
      point hstate]
  constructor
  · rintro ⟨hupper, hlower⟩
    exact le_antisymm hupper hlower
  · intro hcenter
    exact ⟨hcenter.le, hcenter.ge⟩

/-! ## Concrete Mellin-mode selection -/

/--
Every native Xi zero selects the forward-contractive direction for its
explicit nonzero paired Mellin Hat mode.
-/
def NativeXiMellinModeSelection : Prop :=
  ∀ σ τ : ℝ,
    nativeXiEEP σ τ = 0 →
      ‖spectralForwardHierarchyTransfer (σ, τ)
          (pairedMellinHatMode σ τ)‖ ≤
        ‖pairedMellinHatMode σ τ‖

/-- Direct centered zero location supplies concrete Mellin-mode selection. -/
theorem nativeXiMellinModeSelection_of_criticalLine
    (hcritical :
      ∀ σ τ : ℝ,
        nativeXiEEP σ τ = 0 →
          σ = (1 / 2 : ℝ)) :
    NativeXiMellinModeSelection := by
  intro σ τ hXi
  rw [
    norm_spectralForwardHierarchyTransfer_le_iff
      (σ, τ)
      (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hXi)]
  exact (hcritical σ τ hXi).le

/--
At a native Xi zero, concrete forward selection and exact reflection make
the same nonzero paired Mellin mode contractive in both legal hierarchy
directions.
-/
theorem selected_nativeXi_zero_mode_bidirectional_contractivity
    (hselection : NativeXiMellinModeSelection)
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralForwardHierarchyTransfer (σ, τ)
          (pairedMellinHatMode σ τ)‖ ≤
        ‖pairedMellinHatMode σ τ‖ ∧
      ‖spectralReflectedReverseHierarchyTransfer (σ, τ)
          (pairedMellinHatMode σ τ)‖ ≤
        ‖pairedMellinHatMode σ τ‖ := by
  refine ⟨hselection σ τ hXi, ?_⟩
  have hXiReflect :
      nativeXiEEP (reflectedSigma σ) (-τ) = 0 := by
    rw [nativeXiEEP_reflection]
    exact hXi
  have hreflected :=
    hselection (reflectedSigma σ) (-τ) hXiReflect
  rw [pairedMellinHatMode_reflection] at hreflected
  rw [norm_spectralForwardHierarchyTransfer] at hreflected
  rw [norm_spectralReflectedReverseHierarchyTransfer]
  exact hreflected

/--
Concrete Mellin-mode selection plus exact Xi reflection forces centered zero
location.
-/
theorem criticalLine_of_nativeXiMellinModeSelection
    (hselection : NativeXiMellinModeSelection) :
    ∀ σ τ : ℝ,
      nativeXiEEP σ τ = 0 →
        σ = (1 / 2 : ℝ) := by
  intro σ τ hXi
  exact
    (spectral_bidirectional_contractivity_iff_centered
      (σ, τ)
      (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hXi)).mp
      (selected_nativeXi_zero_mode_bidirectional_contractivity
        hselection hXi)

/--
The concrete operator selection statement has exactly the native Xi
critical-line content.
-/
theorem nativeXiMellinModeSelection_iff_criticalLine :
    NativeXiMellinModeSelection ↔
      (∀ σ τ : ℝ,
        nativeXiEEP σ τ = 0 →
          σ = (1 / 2 : ℝ)) :=
  ⟨criticalLine_of_nativeXiMellinModeSelection,
    nativeXiMellinModeSelection_of_criticalLine⟩

end

end NativeXiMellinSelectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
