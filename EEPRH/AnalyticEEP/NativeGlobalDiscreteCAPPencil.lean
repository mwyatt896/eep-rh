import EEPRH.AnalyticEEP.NativeGlobalOrientedCAPPencil
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A concrete global two-sided Hat-scale CAP pencil

This file instantiates the generic oriented CAP pencil on the complete complex
Hilbert sum `ℓ²(ℤ, ℂ)`.  Integral coordinates are the bilateral logarithmic
Hat hierarchy.  Inflation and deflation are inverse unitary reindexings, and
their normalized adjacency is a bounded self-adjoint scale operator.

Combining that concrete global scale operator with the positive chiral CAP
embedding and authenticated companion connection produces an unconditional
positive symmetric CAP pencil.  The construction contains no Euler mode and
therefore makes no zero-location claim; its role is to discharge the global
carrier and operator-symmetry half of the intended proof.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeGlobalDiscreteCAPPencil

open scoped lp
open NativeCenteredThetaGaugePencil
open NativeChiralCAPFiberHilbertLift
open NativeGlobalOrientedCAPPencil

noncomputable section

/-- Complete complex Hilbert carrier on the bilateral integral Hat scale. -/
abbrev ComplexHatScaleHilbert :=
  ℓ²(ℤ, ℂ)

/-- Translation by one integral inflation level. -/
def integerScaleShiftEquiv : ℤ ≃ ℤ where
  toFun level := level + 1
  invFun level := level - 1
  left_inv level := by simp
  right_inv level := by simp

/-- Reindex a square-summable scale profile by an integral equivalence. -/
def complexScaleReindex
    (equiv : ℤ ≃ ℤ)
    (state : ComplexHatScaleHilbert) :
    ComplexHatScaleHilbert :=
  ⟨fun level => state (equiv.symm level), by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have hstate :
        Summable
          (fun level =>
            ‖state level‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).1 state.property
    change Summable
      ((fun level =>
          ‖state level‖ ^ (2 : ENNReal).toReal) ∘ equiv.symm)
    exact equiv.symm.summable_iff.mpr hstate⟩

@[simp]
theorem complexScaleReindex_apply
    (equiv : ℤ ≃ ℤ)
    (state : ComplexHatScaleHilbert)
    (level : ℤ) :
    complexScaleReindex equiv state level =
      state (equiv.symm level) :=
  rfl

/-- Reindexing is a complex-linear equivalence. -/
def complexScaleReindexLinearEquiv
    (equiv : ℤ ≃ ℤ) :
    ComplexHatScaleHilbert ≃ₗ[ℂ]
      ComplexHatScaleHilbert where
  toFun := complexScaleReindex equiv
  invFun := complexScaleReindex equiv.symm
  left_inv state := by
    apply lp.ext
    funext level
    simp
  right_inv state := by
    apply lp.ext
    funext level
    simp
  map_add' left right := by
    apply lp.ext
    funext level
    rfl
  map_smul' scalar state := by
    apply lp.ext
    funext level
    rfl

/-- Reindexing preserves the complete complex Hilbert norm. -/
theorem norm_complexScaleReindex
    (equiv : ℤ ≃ ℤ)
    (state : ComplexHatScaleHilbert) :
    ‖complexScaleReindex equiv state‖ = ‖state‖ := by
  have hrpow :
      ‖complexScaleReindex equiv state‖ ^ (2 : ENNReal).toReal =
        ‖state‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum (p := 2) (by norm_num)]
    rw [lp.norm_rpow_eq_tsum (p := 2) (by norm_num)]
    simpa only [complexScaleReindex_apply] using
      (equiv.symm.tsum_eq
        (fun level =>
          ‖state level‖ ^ (2 : ENNReal).toReal))
  have hsquare :
      ‖complexScaleReindex equiv state‖ ^ (2 : ℕ) =
        ‖state‖ ^ (2 : ℕ) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (complexScaleReindex equiv state),
      norm_nonneg state]

/-- Every scale reindexing is a complex-linear Hilbert-space unitary. -/
def complexScaleReindexIsometryEquiv
    (equiv : ℤ ≃ ℤ) :
    ComplexHatScaleHilbert ≃ₗᵢ[ℂ]
      ComplexHatScaleHilbert :=
  LinearIsometryEquiv.mk
    (complexScaleReindexLinearEquiv equiv)
    (norm_complexScaleReindex equiv)

/-- Unitary integral inflation. -/
def complexScaleShift :
    ComplexHatScaleHilbert ≃ₗᵢ[ℂ]
      ComplexHatScaleHilbert :=
  complexScaleReindexIsometryEquiv integerScaleShiftEquiv

/-- Inflation as a bounded complex-linear operator. -/
def complexScaleShiftCLM :
    ComplexHatScaleHilbert →L[ℂ]
      ComplexHatScaleHilbert :=
  complexScaleShift.toContinuousLinearEquiv.toContinuousLinearMap

/-- Deflation is the inverse bounded complex-linear operator. -/
def complexScaleUnshiftCLM :
    ComplexHatScaleHilbert →L[ℂ]
      ComplexHatScaleHilbert :=
  complexScaleShift.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem inner_complexScaleShift
    (left right : ComplexHatScaleHilbert) :
    inner ℂ (complexScaleShiftCLM left) right =
      inner ℂ left (complexScaleUnshiftCLM right) := by
  exact complexScaleShift.inner_map_eq_flip left right

theorem inner_complexScaleUnshift
    (left right : ComplexHatScaleHilbert) :
    inner ℂ (complexScaleUnshiftCLM left) right =
      inner ℂ left (complexScaleShiftCLM right) := by
  exact complexScaleShift.symm.inner_map_eq_flip left right

/-- The intrinsic bounded two-sided scale adjacency. -/
def complexHatScaleAdjacency :
    ComplexHatScaleHilbert →L[ℂ]
      ComplexHatScaleHilbert :=
  (2 : ℂ)⁻¹ • (complexScaleShiftCLM + complexScaleUnshiftCLM)

/-- The complex two-sided Hat scale adjacency is symmetric. -/
theorem complexHatScaleAdjacency_symmetric :
    IsSymmetricScaleOperator
      ComplexHatScaleHilbert
      complexHatScaleAdjacency := by
  intro left right
  change
    inner ℂ
        ((2 : ℂ)⁻¹ •
          (complexScaleShiftCLM left +
            complexScaleUnshiftCLM left))
        right =
      inner ℂ left
        ((2 : ℂ)⁻¹ •
          (complexScaleShiftCLM right +
            complexScaleUnshiftCLM right))
  have hstarHalf :
      starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    apply Complex.ext <;> norm_num
  rw [inner_smul_left, hstarHalf, inner_add_left,
    inner_smul_right, inner_add_right]
  rw [inner_complexScaleShift, inner_complexScaleUnshift]
  ring

/--
The discrete adjacency is a contraction.  This is useful as an exact audit
boundary: it is a genuine symmetric Hat-scale observable, but its bounded
spectrum means that it cannot by itself be the unbounded logarithmic
momentum required to carry all Euler ordinates.
-/
theorem norm_complexHatScaleAdjacency_le
    (state : ComplexHatScaleHilbert) :
    ‖complexHatScaleAdjacency state‖ ≤ ‖state‖ := by
  have hshift :
      ‖complexScaleShiftCLM state‖ = ‖state‖ := by
    exact complexScaleShift.norm_map state
  have hunshift :
      ‖complexScaleUnshiftCLM state‖ = ‖state‖ := by
    exact complexScaleShift.symm.norm_map state
  calc
    ‖complexHatScaleAdjacency state‖ =
        ‖(2 : ℂ)⁻¹ •
          (complexScaleShiftCLM state +
            complexScaleUnshiftCLM state)‖ := by
              rfl
    _ = ‖(2 : ℂ)⁻¹‖ *
          ‖complexScaleShiftCLM state +
            complexScaleUnshiftCLM state‖ := by
              rw [norm_smul]
    _ ≤ ‖(2 : ℂ)⁻¹‖ *
          (‖complexScaleShiftCLM state‖ +
            ‖complexScaleUnshiftCLM state‖) := by
              gcongr
              exact norm_add_le _ _
    _ = ‖state‖ := by
      rw [hshift, hunshift]
      norm_num
      ring

/-- The concrete global positive CAP operator pair on the complete bilateral
Hat scale Hilbert carrier. -/
def discreteGlobalOrientedOperatorPair :=
  globalOrientedOperatorPair
    ComplexHatScaleHilbert complexHatScaleAdjacency

/-- The concrete global oriented CAP operator pair is symmetric. -/
theorem discreteGlobalOrientedOperatorPair_symmetric :
    IsSymmetricCenteredPencil
      discreteGlobalOrientedOperatorPair.1
      discreteGlobalOrientedOperatorPair.2 := by
  exact globalOrientedOperatorPair_symmetric
    ComplexHatScaleHilbert
    complexHatScaleAdjacency
    complexHatScaleAdjacency_symmetric

/-- The positive four-channel gauge remains injective on the complete global
scale carrier. -/
theorem discreteGlobalGauge_injective :
    Function.Injective discreteGlobalOrientedOperatorPair.1 := by
  exact capFiberPositiveEmbedding_injective ComplexHatScaleHilbert

/-- Every nonzero generalized eigenmode of the concrete global oriented CAP
pencil has real centered spectral parameter.  The theorem is unconditional
about the operator; the hypotheses mention only the proposed mode. -/
theorem centeredParameter_real_of_discreteGlobalMode
    {alpha : ℂ}
    {mode : CAPFiberDomain ComplexHatScaleHilbert}
    (hmode :
      IsCenteredPencilMode
        discreteGlobalOrientedOperatorPair.1
        discreteGlobalOrientedOperatorPair.2
        alpha mode)
    (hmode_ne : mode ≠ 0) :
    alpha.im = 0 := by
  apply spectralParameter_im_eq_zero_of_symmetric_mode
    discreteGlobalOrientedOperatorPair_symmetric hmode
  intro hgauge
  apply hmode_ne
  apply discreteGlobalGauge_injective
  simpa using hgauge

end

end NativeGlobalDiscreteCAPPencil
end AnalyticEEP
end HatHull
end EEPRH
