import EEPRH.AnalyticEEP.TwoSidedScaleFlow
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Native bounded Hat scale operator

The two-sided Hat hierarchy already carries an exact unitary scale shift.
This file forms the first intrinsic spectral operator from that geometry:
the normalized sum of one inflation step and one deflation step.

The resulting scale adjacency is bounded, contractive, and self-adjoint on
the native real Hat hierarchy Hilbert space.  No complex coordinate chart,
Gamma function, zeta function, Xi function, or externally chosen matrix is
used.

This is a genuine native scale operator, but it is not yet the Euler cyclic
operator or an unbounded infinitesimal generator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable section

/-- The native unitary inflation shift as a continuous real-linear map. -/
def scaleShiftCLM :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert :=
  unitaryScaleShift.toContinuousLinearEquiv.toContinuousLinearMap

/-- The native unitary deflation shift as a continuous real-linear map. -/
def scaleUnshiftCLM :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert :=
  unitaryScaleShift.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem scaleShiftCLM_apply
    (state : TwoSidedScaleHilbert) :
    scaleShiftCLM state =
      unitaryScaleShift state :=
  rfl

@[simp]
theorem scaleUnshiftCLM_apply
    (state : TwoSidedScaleHilbert) :
    scaleUnshiftCLM state =
      unitaryScaleShift.symm state :=
  rfl

/-- Inflation and deflation are adjoint under the native Hat inner product. -/
theorem inner_scaleShiftCLM
    (left right : TwoSidedScaleHilbert) :
    inner ℝ (scaleShiftCLM left) right =
      inner ℝ left (scaleUnshiftCLM right) := by
  exact unitaryScaleShift.inner_map_eq_flip left right

/-- Deflation and inflation are adjoint under the native Hat inner product. -/
theorem inner_scaleUnshiftCLM
    (left right : TwoSidedScaleHilbert) :
    inner ℝ (scaleUnshiftCLM left) right =
      inner ℝ left (scaleShiftCLM right) := by
  exact unitaryScaleShift.symm.inner_map_eq_flip left right

/--
The normalized native Hat scale adjacency:

`(one inflation step + one deflation step) / 2`.
-/
def nativeScaleAdjacency :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert :=
  (2 : ℝ)⁻¹ • (scaleShiftCLM + scaleUnshiftCLM)

@[simp]
theorem nativeScaleAdjacency_apply
    (state : TwoSidedScaleHilbert) :
    nativeScaleAdjacency state =
      (2 : ℝ)⁻¹ •
        (scaleShiftCLM state +
          scaleUnshiftCLM state) :=
  rfl

/-- The native scale adjacency is symmetric on the Hat Hilbert space. -/
theorem nativeScaleAdjacency_isSymmetric :
    (nativeScaleAdjacency :
      TwoSidedScaleHilbert →ₗ[ℝ]
        TwoSidedScaleHilbert).IsSymmetric := by
  intro left right
  change
    inner ℝ
        ((2 : ℝ)⁻¹ •
          (scaleShiftCLM left +
            scaleUnshiftCLM left))
        right =
      inner ℝ left
        ((2 : ℝ)⁻¹ •
          (scaleShiftCLM right +
            scaleUnshiftCLM right))
  rw [inner_smul_left, inner_add_left,
    inner_smul_right, inner_add_right]
  simp only [RCLike.conj_to_real]
  rw [inner_scaleShiftCLM, inner_scaleUnshiftCLM]
  ring

/-- The bounded native scale adjacency is self-adjoint. -/
theorem nativeScaleAdjacency_isSelfAdjoint :
    IsSelfAdjoint nativeScaleAdjacency :=
  nativeScaleAdjacency_isSymmetric.isSelfAdjoint

/-- Inflation and deflation separately preserve the native Hilbert norm. -/
@[simp]
theorem norm_scaleShiftCLM
    (state : TwoSidedScaleHilbert) :
    ‖scaleShiftCLM state‖ = ‖state‖ :=
  unitaryScaleShift.norm_map state

@[simp]
theorem norm_scaleUnshiftCLM
    (state : TwoSidedScaleHilbert) :
    ‖scaleUnshiftCLM state‖ = ‖state‖ :=
  unitaryScaleShift.symm.norm_map state

/-- The normalized native scale adjacency is pointwise contractive. -/
theorem norm_nativeScaleAdjacency_le
    (state : TwoSidedScaleHilbert) :
    ‖nativeScaleAdjacency state‖ ≤ ‖state‖ := by
  calc
    ‖nativeScaleAdjacency state‖ =
        ‖(2 : ℝ)⁻¹‖ *
          ‖scaleShiftCLM state +
            scaleUnshiftCLM state‖ := by
      rw [nativeScaleAdjacency_apply, norm_smul]
    _ ≤
        ‖(2 : ℝ)⁻¹‖ *
          (‖scaleShiftCLM state‖ +
            ‖scaleUnshiftCLM state‖) := by
      gcongr
      exact norm_add_le _ _
    _ = ‖state‖ := by
      rw [norm_scaleShiftCLM, norm_scaleUnshiftCLM]
      norm_num
      ring

end

end AnalyticEEP
end HatHull
end EEPRH
