import EEPRH.AnalyticEEP.NativeCriticalStripDependency
import EEPRH.AnalyticEEP.NativeScaleOperator

/-!
# Native parameter-sensitive hierarchy transfer

The critical-strip dependency isolates the positive Hat hierarchy multiplier

`η₊ ^ (σ - 1 / 2)`.

This module realizes that scalar as an actual bounded transfer on the genuine
two-sided Hat hierarchy Hilbert carrier.  At a native spectral point `p`, the
forward transfer is

`Tₚ = hierarchyMultiplier p • scaleShiftCLM`.

The reflected reverse transfer uses the reciprocal multiplier and one
deflation step.  We prove:

* exact output norms and quadratic energy scaling;
* forward contractivity on every nonzero state exactly when `σ ≤ 1 / 2`;
* the reflected reverse transfer is an exact two-sided inverse;
* the product of forward and reflected-reverse energies is exactly conserved.

Every statement is independent of Xi, zero sets, and critical-line
assumptions.  It supplies the strongest parameter-sensitive transfer forced by
the existing Hat scale geometry.  It does **not** prove that native Xi zero
modes must choose the contractive direction; that selection law is the
remaining arithmetic input.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeParameterizedHierarchyTransfer

open NativeCriticalStripDependency

noncomputable section

/-! ## Forward and reflected-reverse transfers -/

/--
One parameter-weighted forward Hat inflation step.

The phase coordinate does not affect its size; the real spectral coordinate
controls the exact hierarchy amplitude.
-/
def forwardHierarchyTransfer
    (point : SpectralPoint) :
    TwoSidedScaleHilbert →L[ℝ] TwoSidedScaleHilbert :=
  hierarchyMultiplier point • scaleShiftCLM

/--
The reflected reverse transfer: one Hat deflation step weighted by the
critical reflection of the forward multiplier.
-/
def reflectedReverseHierarchyTransfer
    (point : SpectralPoint) :
    TwoSidedScaleHilbert →L[ℝ] TwoSidedScaleHilbert :=
  hierarchyMultiplier (criticalReflect point) •
    scaleUnshiftCLM

@[simp]
theorem forwardHierarchyTransfer_apply
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    forwardHierarchyTransfer point state =
      hierarchyMultiplier point •
        scaleShiftCLM state :=
  rfl

@[simp]
theorem reflectedReverseHierarchyTransfer_apply
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    reflectedReverseHierarchyTransfer point state =
      hierarchyMultiplier (criticalReflect point) •
        scaleUnshiftCLM state :=
  rfl

/-! ## Exact norm and energy laws -/

/-- Exact norm scaling of the parameter-weighted forward transfer. -/
theorem norm_forwardHierarchyTransfer
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    ‖forwardHierarchyTransfer point state‖ =
      hierarchyMultiplier point * ‖state‖ := by
  rw [forwardHierarchyTransfer_apply, norm_smul,
    Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point),
    norm_scaleShiftCLM]

/-- Exact norm scaling of the reflected reverse transfer. -/
theorem norm_reflectedReverseHierarchyTransfer
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    ‖reflectedReverseHierarchyTransfer point state‖ =
      hierarchyMultiplier (criticalReflect point) *
        ‖state‖ := by
  rw [reflectedReverseHierarchyTransfer_apply, norm_smul,
    Real.norm_eq_abs,
    abs_of_pos
      (hierarchyMultiplier_pos (criticalReflect point)),
    norm_scaleUnshiftCLM]

/-- Intrinsic quadratic energy of a two-sided Hat hierarchy state. -/
def hierarchyStateEnergy
    (state : TwoSidedScaleHilbert) :
    ℝ :=
  ‖state‖ ^ 2

/-- Exact forward energy scaling by the square hierarchy multiplier. -/
theorem hierarchyStateEnergy_forward
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    hierarchyStateEnergy
        (forwardHierarchyTransfer point state) =
      hierarchyMultiplier point ^ 2 *
        hierarchyStateEnergy state := by
  rw [hierarchyStateEnergy, hierarchyStateEnergy,
    norm_forwardHierarchyTransfer]
  ring

/-- Exact reflected-reverse energy scaling. -/
theorem hierarchyStateEnergy_reflectedReverse
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    hierarchyStateEnergy
        (reflectedReverseHierarchyTransfer point state) =
      hierarchyMultiplier (criticalReflect point) ^ 2 *
        hierarchyStateEnergy state := by
  rw [hierarchyStateEnergy, hierarchyStateEnergy,
    norm_reflectedReverseHierarchyTransfer]
  ring

/-! ## Sharp half-plane contractivity -/

/--
On every nonzero hierarchy state, forward transfer is contractive exactly on
the closed left half of the centered native spectral plane.
-/
theorem norm_forwardHierarchyTransfer_le_iff
    (point : SpectralPoint)
    {state : TwoSidedScaleHilbert}
    (hstate : state ≠ 0) :
    ‖forwardHierarchyTransfer point state‖ ≤ ‖state‖ ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  rw [norm_forwardHierarchyTransfer,
    ← hierarchyMultiplier_le_one_iff point]
  have hnorm : 0 < ‖state‖ :=
    norm_pos_iff.mpr hstate
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/--
On every nonzero hierarchy state, reflected-reverse transfer is contractive
exactly on the closed right half of the centered native spectral plane.
-/
theorem norm_reflectedReverseHierarchyTransfer_le_iff
    (point : SpectralPoint)
    {state : TwoSidedScaleHilbert}
    (hstate : state ≠ 0) :
    ‖reflectedReverseHierarchyTransfer point state‖ ≤
        ‖state‖ ↔
      (1 / 2 : ℝ) ≤ point.1 := by
  rw [norm_reflectedReverseHierarchyTransfer,
    ← hierarchyMultiplier_reflect_le_one_iff point]
  have hnorm : 0 < ‖state‖ :=
    norm_pos_iff.mpr hstate
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-!
Simultaneous passivity in both legal hierarchy directions is now a theorem
about every nonzero state, with no reference to an arithmetic zero set.
-/
theorem bidirectional_contractivity_iff_centered
    (point : SpectralPoint)
    {state : TwoSidedScaleHilbert}
    (hstate : state ≠ 0) :
    (‖forwardHierarchyTransfer point state‖ ≤ ‖state‖ ∧
        ‖reflectedReverseHierarchyTransfer point state‖ ≤
          ‖state‖) ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [
    norm_forwardHierarchyTransfer_le_iff point hstate,
    norm_reflectedReverseHierarchyTransfer_le_iff point hstate]
  constructor
  · rintro ⟨hupper, hlower⟩
    exact le_antisymm hupper hlower
  · intro hcenter
    exact ⟨hcenter.le, hcenter.ge⟩

/-! ## Exact reciprocal conservation -/

/-- Critical reflection turns the hierarchy multiplier into its reciprocal. -/
theorem hierarchyMultiplier_mul_reflection
    (point : SpectralPoint) :
    hierarchyMultiplier point *
        hierarchyMultiplier (criticalReflect point) =
      1 := by
  rw [hierarchyMultiplier, hierarchyMultiplier]
  change
    etaReal ^ (point.1 - (1 / 2 : ℝ)) *
        etaReal ^ ((1 - point.1) - (1 / 2 : ℝ)) =
      1
  rw [← Real.rpow_add etaReal_pos]
  have hexponent :
      point.1 - (1 / 2 : ℝ) +
          ((1 - point.1) - (1 / 2 : ℝ)) =
        0 := by
    ring
  rw [hexponent, Real.rpow_zero]

/--
Forward inflation followed by reflected reverse deflation is exactly the
identity on the full two-sided Hat hierarchy carrier.
-/
theorem forward_comp_reflectedReverse
    (point : SpectralPoint) :
    (forwardHierarchyTransfer point).comp
        (reflectedReverseHierarchyTransfer point) =
      ContinuousLinearMap.id ℝ TwoSidedScaleHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,
    forwardHierarchyTransfer_apply,
    reflectedReverseHierarchyTransfer_apply,
    map_smul]
  rw [smul_smul, scaleShiftCLM_apply,
    scaleUnshiftCLM_apply,
    unitaryScaleShift.apply_symm_apply]
  have hmultiplier :
      hierarchyMultiplier (criticalReflect point) *
          hierarchyMultiplier point =
        1 := by
    rw [mul_comm, hierarchyMultiplier_mul_reflection]
  rw [hmultiplier, one_smul]

/--
Reflected reverse deflation followed by forward inflation is also exactly the
identity.
-/
theorem reflectedReverse_comp_forward
    (point : SpectralPoint) :
    (reflectedReverseHierarchyTransfer point).comp
        (forwardHierarchyTransfer point) =
      ContinuousLinearMap.id ℝ TwoSidedScaleHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,
    forwardHierarchyTransfer_apply,
    reflectedReverseHierarchyTransfer_apply,
    map_smul]
  rw [smul_smul, scaleShiftCLM_apply,
    scaleUnshiftCLM_apply,
    unitaryScaleShift.symm_apply_apply]
  have hmultiplier :
      hierarchyMultiplier point *
          hierarchyMultiplier (criticalReflect point) =
        1 :=
    hierarchyMultiplier_mul_reflection point
  rw [hmultiplier, one_smul]

/--
The forward and reflected-reverse norm ledgers are reciprocal and lossless.
-/
theorem norm_forward_mul_reflectedReverse
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    ‖forwardHierarchyTransfer point state‖ *
        ‖reflectedReverseHierarchyTransfer point state‖ =
      ‖state‖ ^ 2 := by
  rw [norm_forwardHierarchyTransfer,
    norm_reflectedReverseHierarchyTransfer]
  calc
    (hierarchyMultiplier point * ‖state‖) *
          (hierarchyMultiplier (criticalReflect point) *
            ‖state‖) =
        (hierarchyMultiplier point *
          hierarchyMultiplier (criticalReflect point)) *
          ‖state‖ ^ 2 := by ring
    _ = ‖state‖ ^ 2 := by
      rw [hierarchyMultiplier_mul_reflection, one_mul]

/--
The product of the two quadratic energy ledgers is the fourth power of the
input norm.  Parameter dependence redistributes energy between the two
directions but cannot create or destroy it.
-/
theorem hierarchyStateEnergy_reciprocal_conservation
    (point : SpectralPoint)
    (state : TwoSidedScaleHilbert) :
    hierarchyStateEnergy
          (forwardHierarchyTransfer point state) *
        hierarchyStateEnergy
          (reflectedReverseHierarchyTransfer point state) =
      hierarchyStateEnergy state ^ 2 := by
  rw [hierarchyStateEnergy, hierarchyStateEnergy,
    hierarchyStateEnergy]
  rw [← mul_pow]
  rw [norm_forward_mul_reflectedReverse]

end

end NativeParameterizedHierarchyTransfer
end AnalyticEEP
end HatHull
end EEPRH
