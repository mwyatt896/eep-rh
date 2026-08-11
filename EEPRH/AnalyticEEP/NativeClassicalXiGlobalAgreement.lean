import EEPRH.AnalyticEEP.NativeClassicalXiAgreement
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic

/-!
# Global conservative comparison of native and classical completed Xi

This module packages the canonical isometric field equivalence between the
native Euclidean EEP phase field and Mathlib's complex field.  It uses that
equivalence only at the conservative comparison boundary:

* the native function remains defined and proved holomorphic in
  `EuclideanPhase`;
* its conjugate through the canonical equivalence is a built-in complex
  entire function;
* the already-proved agreement on `Re(s) > 1` becomes a same-field equality;
* analytic uniqueness globalizes that equality.

No assertion about zero locations or the Riemann hypothesis occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeClassicalXiGlobalAgreement

open scoped Topology QuadraticAlgebra
open Complex Filter Set
open NativePhaseHolomorphy
open NativePhaseRCLike
open NativeXiHolomorphy
open NativeCompletedXiEEP
open NativeClassicalXiAgreement
open NativeClassicalEulerAgreement
open NativeSpectralEulerHalfPlane
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-! ## Canonical complex chart of the Euclidean EEP phase field -/

/-- The native imaginary unit has positive orientation. -/
@[simp]
theorem euclideanPhase_im_I :
    RCLike.im (RCLike.I : EuclideanPhase) = 1 := by
  rfl

/-- Canonical coordinate-preserving field equivalence to built-in `ℂ`. -/
def euclideanPhaseComplexRingEquiv :
    EuclideanPhase ≃+* ℂ :=
  RCLike.complexRingEquiv euclideanPhase_im_I

/-- Canonical coordinate-preserving real-linear isometry to built-in `ℂ`. -/
def euclideanPhaseComplexRealLinearIsometryEquiv :
    EuclideanPhase ≃ₗᵢ[ℝ] ℂ :=
  RCLike.complexLinearIsometryEquiv euclideanPhase_im_I

@[simp]
theorem euclideanPhaseComplexRingEquiv_apply_mk
    (x y : ℝ) :
    euclideanPhaseComplexRingEquiv (euclideanMk x y) =
      (x : ℂ) + (y : ℂ) * Complex.I := by
  rfl

@[simp]
theorem euclideanPhaseComplexRingEquiv_symm_apply
    (z : ℂ) :
    euclideanPhaseComplexRingEquiv.symm z =
      euclideanMk z.re z.im := by
  change
    algebraMap ℝ EuclideanPhase z.re +
        algebraMap ℝ EuclideanPhase z.im *
          euclideanI =
      euclideanMk z.re z.im
  rw [euclidean_algebraMap_real,
    euclidean_algebraMap_real]
  simp [euclideanI, euclideanMk_mul,
    euclideanMk_add]

/-! ## The pulled-back complex scalar structure -/

/--
Complex scalars act on the native phase field through the inverse canonical
field equivalence.  This does not alter the carrier, topology, norm, or native
field multiplication.
-/
noncomputable instance euclideanPhaseModuleComplex :
    Module ℂ EuclideanPhase :=
  Module.compHom EuclideanPhase
    euclideanPhaseComplexRingEquiv.symm.toRingHom

/-- The pulled-back complex action is norm compatible. -/
noncomputable instance euclideanPhaseNormedSpaceComplex :
    NormedSpace ℂ EuclideanPhase where
  norm_smul_le scalar value := by
    change
      ‖euclideanPhaseComplexRingEquiv.symm scalar * value‖ ≤
        ‖scalar‖ * ‖value‖
    rw [norm_mul]
    rw [
      ←
        euclideanPhaseComplexRealLinearIsometryEquiv.symm.norm_map
          scalar]
    rfl

@[simp]
theorem complex_smul_euclidean
    (scalar : ℂ)
    (value : EuclideanPhase) :
    scalar • value =
      euclideanPhaseComplexRingEquiv.symm scalar * value :=
  rfl

/-- The canonical field equivalence as a complex-linear isometry. -/
def euclideanPhaseComplexLinearIsometryEquiv :
    EuclideanPhase ≃ₗᵢ[ℂ] ℂ where
  toFun := euclideanPhaseComplexRingEquiv
  invFun := euclideanPhaseComplexRingEquiv.symm
  left_inv := euclideanPhaseComplexRingEquiv.left_inv
  right_inv := euclideanPhaseComplexRingEquiv.right_inv
  map_add' := euclideanPhaseComplexRingEquiv.map_add
  map_smul' scalar value := by
    change
      euclideanPhaseComplexRingEquiv
          (euclideanPhaseComplexRingEquiv.symm scalar * value) =
        scalar * euclideanPhaseComplexRingEquiv value
    simp
  norm_map' value :=
    euclideanPhaseComplexRealLinearIsometryEquiv.norm_map value

/-! ## Transport of native differentiability -/

/-- Right multiplication by one native derivative, as a complex-linear map. -/
def euclideanMulRightCLM
    (derivative : EuclideanPhase) :
    EuclideanPhase →L[ℂ] EuclideanPhase where
  toFun increment := increment * derivative
  map_add' left right := by
    ring
  map_smul' scalar increment := by
    change
      (euclideanPhaseComplexRingEquiv.symm scalar * increment) *
          derivative =
        euclideanPhaseComplexRingEquiv.symm scalar *
          (increment * derivative)
    ring
  cont :=
    (continuous_id.mul continuous_const)

@[simp]
theorem euclideanMulRightCLM_apply
    (derivative increment : EuclideanPhase) :
    euclideanMulRightCLM derivative increment =
      increment * derivative :=
  rfl

/--
Native one-variable differentiability implies complex differentiability for
the pulled-back scalar action.  The proof preserves the same first-order
remainder; only the linear-map packaging changes.
-/
theorem differentiableAt_complex_of_native
    {function : EuclideanPhase → EuclideanPhase}
    {point : EuclideanPhase}
    (hfunction :
      DifferentiableAt EuclideanPhase function point) :
    DifferentiableAt ℂ function point := by
  let derivative :=
    deriv function point
  have hderiv :
      HasDerivAt function derivative point :=
    (hasDerivAt_deriv_iff).2 hfunction
  refine
    ⟨euclideanMulRightCLM derivative, ?_⟩
  apply
    (hasFDerivAt_iff_isLittleO_nhds_zero).2
  change
    (fun increment =>
        function (point + increment) -
          function point -
          euclideanMulRightCLM derivative increment) =o[𝓝 0]
      fun increment : EuclideanPhase => increment
  have hsmall :=
    (hasDerivAt_iff_isLittleO_nhds_zero).1
      hderiv
  simpa only [euclideanMulRightCLM_apply,
    smul_eq_mul] using hsmall

/-! ## The transported native completed function -/

/--
The coordinate-preserving complex realization of the native completed
function.  This is a conjugation by the canonical field equivalence, not a
new definition of the completed function.
-/
def transportedNativeXi
    (z : ℂ) :
    ℂ :=
  euclideanPhaseComplexLinearIsometryEquiv
    (euclideanXiEEP
      (euclideanPhaseComplexLinearIsometryEquiv.symm z))

/-- Native-field holomorphy remains holomorphy for the pulled-back complex
scalar action. -/
theorem differentiable_euclideanXiEEP_complex :
    Differentiable ℂ euclideanXiEEP :=
  fun point =>
    differentiableAt_complex_of_native
      (differentiable_euclideanXiEEP point)

/-- The canonical chart is complex differentiable. -/
theorem differentiable_euclideanPhaseComplexLinearIsometryEquiv :
    Differentiable ℂ
      euclideanPhaseComplexLinearIsometryEquiv :=
  euclideanPhaseComplexLinearIsometryEquiv.toContinuousLinearEquiv
    |>.toContinuousLinearMap
    |>.differentiable

/-- The inverse canonical chart is complex differentiable. -/
theorem differentiable_euclideanPhaseComplexLinearIsometryEquiv_symm :
    Differentiable ℂ
      euclideanPhaseComplexLinearIsometryEquiv.symm :=
  euclideanPhaseComplexLinearIsometryEquiv.symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap
    |>.differentiable

/-- The conjugated native completed function is entire on built-in `ℂ`. -/
theorem differentiable_transportedNativeXi :
    Differentiable ℂ transportedNativeXi := by
  unfold transportedNativeXi
  exact
    differentiable_euclideanPhaseComplexLinearIsometryEquiv.comp
      differentiable_euclideanXiEEP_complex
        |>.comp
          differentiable_euclideanPhaseComplexLinearIsometryEquiv_symm

/--
The canonical complex chart and the pre-existing phase carrier have exactly
the same two native coordinates.
-/
@[simp]
theorem complexToNativePhase_euclideanPhaseComplexRingEquiv
    (value : EuclideanPhase) :
    complexToNativePhase
        (euclideanPhaseComplexRingEquiv value) =
      euclideanToPhase value := by
  rw [eq_euclideanMk_coordinates value]
  rw [euclideanPhaseComplexRingEquiv_apply_mk,
    complexToNativePhase_apply, euclideanToPhase_mk]
  simp

/-- Every built-in complex point is its native spectral coordinate pair. -/
theorem eq_classicalSpectralPoint_re_im
    (z : ℂ) :
    z = classicalSpectralPoint z.re z.im := by
  apply Complex.ext
  · simp
  · simp

/-! ## Agreement on the Euler half-plane -/

/--
The transported native entire function agrees with the classical completed
function on the nonempty Euler half-plane.  All arithmetic content is supplied
by the preceding native comparison theorem; this lemma only changes the
canonical coordinate carrier.
-/
theorem transportedNativeXi_eq_eepXi_of_one_lt
    {z : ℂ}
    (hz : 1 < z.re) :
    transportedNativeXi z =
      EEPRH.Hat.eepXi z := by
  apply complexToNativePhase_injective
  change
    complexToNativePhase
        (euclideanPhaseComplexRingEquiv
          (euclideanXiEEP
            (euclideanPhaseComplexRingEquiv.symm z))) =
      complexToNativePhase (EEPRH.Hat.eepXi z)
  rw [
    complexToNativePhase_euclideanPhaseComplexRingEquiv,
    euclideanPhaseComplexRingEquiv_symm_apply,
    euclideanToPhase_xiEEP,
    nativeXiEEP_eq_complexToNativePhase_eepXi_of_one_lt hz]
  congr 2
  exact (eq_classicalSpectralPoint_re_im z).symm

/-! ## Global agreement by analytic uniqueness -/

/--
The transported native EEP completed function is globally identical to the
classical completed function.

The proof uses only:

* native entire-ness, transported through the canonical isometric field
  equivalence;
* classical entire-ness;
* exact equality on the open half-plane `Re(s) > 1`;
* analytic uniqueness on the connected plane `ℂ`.

It contains no statement about the zero set.
-/
theorem transportedNativeXi_eq_eepXi :
    transportedNativeXi =
      EEPRH.Hat.eepXi := by
  have hhalf :
      {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num)
  have heventually :
      transportedNativeXi =ᶠ[𝓝 (2 : ℂ)]
        EEPRH.Hat.eepXi := by
    filter_upwards [hhalf] with z hz
    exact transportedNativeXi_eq_eepXi_of_one_lt hz
  have hnative :=
    differentiable_transportedNativeXi
  have hclassical :=
    EEPRH.Hat.differentiable_eepXi
  rw [← analyticOnNhd_univ_iff_differentiable] at hnative hclassical
  exact
    hnative.eq_of_eventuallyEq
      hclassical heventually

/-- Pointwise form of the global comparison theorem. -/
theorem transportedNativeXi_eq_eepXi_apply
    (z : ℂ) :
    transportedNativeXi z =
      EEPRH.Hat.eepXi z :=
  congrFun transportedNativeXi_eq_eepXi z

/--
Global native-carrier form of the comparison theorem.  Unlike the earlier
half-plane lemma, this statement holds for every native spectral coordinate
pair.
-/
theorem nativeXiEEP_eq_complexToNativePhase_eepXi
    (σ τ : ℝ) :
    nativeXiEEP σ τ =
      complexToNativePhase
        (EEPRH.Hat.eepXi
          (classicalSpectralPoint σ τ)) := by
  let z := classicalSpectralPoint σ τ
  have htransport :
      euclideanPhaseComplexRingEquiv
          (euclideanXiEEP (euclideanMk σ τ)) =
        EEPRH.Hat.eepXi z := by
    have h :=
      transportedNativeXi_eq_eepXi_apply z
    unfold transportedNativeXi at h
    change
      euclideanPhaseComplexRingEquiv
          (euclideanXiEEP
            (euclideanPhaseComplexRingEquiv.symm z)) =
        EEPRH.Hat.eepXi z at h
    rw [
      euclideanPhaseComplexRingEquiv_symm_apply]
      at h
    simpa [z] using h
  calc
    nativeXiEEP σ τ =
        euclideanToPhase
          (euclideanXiEEP (euclideanMk σ τ)) :=
      (euclideanToPhase_xiEEP σ τ).symm
    _ =
        complexToNativePhase
          (euclideanPhaseComplexRingEquiv
            (euclideanXiEEP (euclideanMk σ τ))) :=
      (complexToNativePhase_euclideanPhaseComplexRingEquiv
        (euclideanXiEEP (euclideanMk σ τ))).symm
    _ =
        complexToNativePhase
          (EEPRH.Hat.eepXi z) :=
      congrArg complexToNativePhase htransport

/-- Global comparison in the four-coordinate EEP carrier. -/
theorem nativeXiEEPCell_eq_complexToNativePhase_eepXi
    (σ τ : ℝ) :
    nativeXiEEPCell σ τ =
      phaseToEEP
        (complexToNativePhase
          (EEPRH.Hat.eepXi
            (classicalSpectralPoint σ τ))) := by
  unfold nativeXiEEPCell
  rw [nativeXiEEP_eq_complexToNativePhase_eepXi]

/-- Global comparison after packaging values as legal Hat hierarchies. -/
theorem nativeXiEEPLegalHierarchy_eq_classical_eepXi
    (σ τ : ℝ) :
    nativeXiEEPLegalHierarchy σ τ =
      classicalValueLegalHierarchy
        (EEPRH.Hat.eepXi
          (classicalSpectralPoint σ τ)) := by
  unfold nativeXiEEPLegalHierarchy
    classicalValueLegalHierarchy
  rw [nativeXiEEP_eq_complexToNativePhase_eepXi]

end

end NativeClassicalXiGlobalAgreement
end AnalyticEEP
end HatHull
end EEPRH
