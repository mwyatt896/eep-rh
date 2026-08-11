import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCanonicalSourceCutoff
import EEPRH.AnalyticEEP.TwoSidedScaleFlow

/-!
# The source-aware unitary on the full two-sided Hat hierarchy

At one collar the fixed Hat colligation routes normalized source memory into
visible authenticated detail.  This file combines that entire multichannel
unitary with the genuine two-sided Hat hierarchy shift.  The result is a
complex unitary on square-summable hierarchy profiles.  No channel is
projected to a scalar, and no spectral parameter is used to define the map.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareScaleUnitary

open scoped lp

open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeContinuousThetaCAPHilbertCarrier

noncomputable section

local instance twoSidedHierarchyDecidableEq :
    DecidableEq TwoSidedHierarchy :=
  Classical.decEq _

/-- Full source-aware scale state: every legal two-sided Hat hierarchy
carries the complete visible-plus-memory profile. -/
abbrev ThetaSourceAwareTwoSidedScaleHilbert :=
  ℓ²(TwoSidedHierarchy, ThetaProfileScaleMemoryHilbert 0)

/-- One inflation step together with the fixed local source-memory
colligation. -/
def thetaSourceAwareScaleShift
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    ThetaSourceAwareTwoSidedScaleHilbert :=
  ⟨fun hierarchy =>
      thetaProfileScaleMemoryUnitary 0
        (state (TwoSidedHierarchy.shiftEquiv.symm hierarchy)), by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have hstate :
        Summable (fun hierarchy =>
          ‖state hierarchy‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).1 state.property
    have hreindex :=
      TwoSidedHierarchy.shiftEquiv.symm.summable_iff.mpr hstate
    simpa only [Function.comp_def,
      (thetaProfileScaleMemoryUnitary 0).norm_map] using hreindex⟩

@[simp]
theorem thetaSourceAwareScaleShift_apply
    (state : ThetaSourceAwareTwoSidedScaleHilbert)
    (hierarchy : TwoSidedHierarchy) :
    thetaSourceAwareScaleShift state hierarchy =
      thetaProfileScaleMemoryUnitary 0
        (state (TwoSidedHierarchy.shiftEquiv.symm hierarchy)) :=
  rfl

/-- Deflation together with the inverse local colligation. -/
def thetaSourceAwareScaleUnshift
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    ThetaSourceAwareTwoSidedScaleHilbert :=
  ⟨fun hierarchy =>
      (thetaProfileScaleMemoryUnitary 0).symm
        (state (TwoSidedHierarchy.shiftEquiv hierarchy)), by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have hstate :
        Summable (fun hierarchy =>
          ‖state hierarchy‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).1 state.property
    have hreindex :=
      TwoSidedHierarchy.shiftEquiv.summable_iff.mpr hstate
    simpa only [Function.comp_def,
      (thetaProfileScaleMemoryUnitary 0).symm.norm_map] using hreindex⟩

@[simp]
theorem thetaSourceAwareScaleUnshift_apply
    (state : ThetaSourceAwareTwoSidedScaleHilbert)
    (hierarchy : TwoSidedHierarchy) :
    thetaSourceAwareScaleUnshift state hierarchy =
      (thetaProfileScaleMemoryUnitary 0).symm
        (state (TwoSidedHierarchy.shiftEquiv hierarchy)) :=
  rfl

@[simp]
theorem thetaSourceAwareScaleUnshift_shift
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    thetaSourceAwareScaleUnshift
        (thetaSourceAwareScaleShift state) = state := by
  apply lp.ext
  funext hierarchy
  change
    (thetaProfileScaleMemoryUnitary 0).symm
        (thetaProfileScaleMemoryUnitary 0
          (state
            (TwoSidedHierarchy.shiftEquiv.symm
              (TwoSidedHierarchy.shiftEquiv hierarchy)))) =
      state hierarchy
  rw [TwoSidedHierarchy.shiftEquiv.symm_apply_apply,
    (thetaProfileScaleMemoryUnitary 0).symm_apply_apply]

@[simp]
theorem thetaSourceAwareScaleShift_unshift
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    thetaSourceAwareScaleShift
        (thetaSourceAwareScaleUnshift state) = state := by
  apply lp.ext
  funext hierarchy
  change
    thetaProfileScaleMemoryUnitary 0
        ((thetaProfileScaleMemoryUnitary 0).symm
          (state
            (TwoSidedHierarchy.shiftEquiv
              (TwoSidedHierarchy.shiftEquiv.symm hierarchy)))) =
      state hierarchy
  rw [TwoSidedHierarchy.shiftEquiv.apply_symm_apply,
    (thetaProfileScaleMemoryUnitary 0).apply_symm_apply]

theorem thetaSourceAwareScaleShift_add
    (left right : ThetaSourceAwareTwoSidedScaleHilbert) :
    thetaSourceAwareScaleShift (left + right) =
      thetaSourceAwareScaleShift left +
        thetaSourceAwareScaleShift right := by
  apply lp.ext
  funext hierarchy
  change
    thetaProfileScaleMemoryUnitary 0
        (left (TwoSidedHierarchy.shiftEquiv.symm hierarchy) +
          right (TwoSidedHierarchy.shiftEquiv.symm hierarchy)) =
      thetaProfileScaleMemoryUnitary 0
          (left (TwoSidedHierarchy.shiftEquiv.symm hierarchy)) +
        thetaProfileScaleMemoryUnitary 0
          (right (TwoSidedHierarchy.shiftEquiv.symm hierarchy))
  exact map_add _ _ _

theorem thetaSourceAwareScaleShift_smul
    (scalar : ℂ)
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    thetaSourceAwareScaleShift (scalar • state) =
      scalar • thetaSourceAwareScaleShift state := by
  apply lp.ext
  funext hierarchy
  change
    thetaProfileScaleMemoryUnitary 0
        (scalar • state
          (TwoSidedHierarchy.shiftEquiv.symm hierarchy)) =
      scalar • thetaProfileScaleMemoryUnitary 0
        (state (TwoSidedHierarchy.shiftEquiv.symm hierarchy))
  exact map_smul _ _ _

/-- Linear equivalence implementing the complete source-aware Hat scale
translation. -/
def thetaSourceAwareScaleLinearEquiv :
    ThetaSourceAwareTwoSidedScaleHilbert ≃ₗ[ℂ]
      ThetaSourceAwareTwoSidedScaleHilbert where
  toFun := thetaSourceAwareScaleShift
  invFun := thetaSourceAwareScaleUnshift
  left_inv := thetaSourceAwareScaleUnshift_shift
  right_inv := thetaSourceAwareScaleShift_unshift
  map_add' := thetaSourceAwareScaleShift_add
  map_smul' := thetaSourceAwareScaleShift_smul

/-- Full multichannel scale translation preserves the positive norm. -/
theorem norm_thetaSourceAwareScaleShift
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    ‖thetaSourceAwareScaleShift state‖ = ‖state‖ := by
  have hrpow :
      ‖thetaSourceAwareScaleShift state‖ ^ (2 : ENNReal).toReal =
        ‖state‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum (p := 2) (by norm_num)]
    rw [lp.norm_rpow_eq_tsum (p := 2) (by norm_num)]
    simpa only [thetaSourceAwareScaleShift_apply,
      (thetaProfileScaleMemoryUnitary 0).norm_map] using
        (TwoSidedHierarchy.shiftEquiv.symm.tsum_eq
          (fun hierarchy =>
            ‖state hierarchy‖ ^ (2 : ENNReal).toReal))
  have hsquare :
      ‖thetaSourceAwareScaleShift state‖ ^ (2 : ℕ) =
        ‖state‖ ^ (2 : ℕ) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow
  exact
    (sq_eq_sq₀
      (norm_nonneg (thetaSourceAwareScaleShift state))
      (norm_nonneg state)).mp hsquare

/-- The completed source-aware two-sided Hat shift as a genuine complex
unitary. -/
def thetaSourceAwareScaleUnitary :
    ThetaSourceAwareTwoSidedScaleHilbert ≃ₗᵢ[ℂ]
      ThetaSourceAwareTwoSidedScaleHilbert :=
  LinearIsometryEquiv.mk thetaSourceAwareScaleLinearEquiv
    norm_thetaSourceAwareScaleShift

@[simp]
theorem thetaSourceAwareScaleUnitary_apply
    (state : ThetaSourceAwareTwoSidedScaleHilbert) :
    thetaSourceAwareScaleUnitary state =
      thetaSourceAwareScaleShift state :=
  rfl

/-! ## The canonical source route on the complete hierarchy -/

/-- A normalized source profile placed at one actual two-sided Hat hierarchy
state, entirely in its scale-memory port. -/
def thetaSourceAwareScaleMemorySeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaSourceAwareTwoSidedScaleHilbert :=
  lp.single 2 TwoSidedHierarchy.stationaryH
    (normalizedThetaSourceMemoryInjection profile)

/-- The corresponding visible-detail state one native inflation step later. -/
def thetaSourceAwareScaleVisibleOutput
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaSourceAwareTwoSidedScaleHilbert :=
  lp.single 2
    (TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH)
    (normalizedThetaSourceVisibleInjectionLinearMap profile)

/-- The full source-aware hierarchy unitary implements the primitive source
route exactly, including the genuine hierarchy translation. -/
theorem thetaSourceAwareScaleUnitary_sourceMemorySeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceAwareScaleUnitary
        (thetaSourceAwareScaleMemorySeed profile) =
      thetaSourceAwareScaleVisibleOutput profile := by
  apply lp.ext
  funext hierarchy
  by_cases hhierarchy :
      hierarchy =
        TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH
  · subst hierarchy
    change
      thetaProfileScaleMemoryUnitary 0
          ((lp.single 2 TwoSidedHierarchy.stationaryH
              (normalizedThetaSourceMemoryInjection profile) :
                ThetaSourceAwareTwoSidedScaleHilbert)
            (TwoSidedHierarchy.shiftEquiv.symm
              (TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH))) =
        (lp.single 2
            (TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH)
            (normalizedThetaSourceVisibleInjectionLinearMap profile) :
              ThetaSourceAwareTwoSidedScaleHilbert)
          (TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH)
    rw [show TwoSidedHierarchy.shiftEquiv.symm
          (TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH) =
        TwoSidedHierarchy.stationaryH by rfl]
    rw [lp.single_apply_self]
    rw [lp.single_apply_self]
    exact thetaProfileScaleMemoryUnitary_normalizedSourceMemory profile
  · have hpreimage :
        TwoSidedHierarchy.shiftEquiv.symm hierarchy ≠
          TwoSidedHierarchy.stationaryH := by
      intro heq
      apply hhierarchy
      calc
        hierarchy = TwoSidedHierarchy.shiftEquiv
            (TwoSidedHierarchy.shiftEquiv.symm hierarchy) := by
          symm
          exact TwoSidedHierarchy.shiftEquiv.apply_symm_apply hierarchy
        _ = TwoSidedHierarchy.shiftEquiv
            TwoSidedHierarchy.stationaryH := by rw [heq]
        _ = TwoSidedHierarchy.shift
            TwoSidedHierarchy.stationaryH := rfl
    change
      thetaProfileScaleMemoryUnitary 0
          ((lp.single 2 TwoSidedHierarchy.stationaryH
              (normalizedThetaSourceMemoryInjection profile) :
                ThetaSourceAwareTwoSidedScaleHilbert)
            (TwoSidedHierarchy.shiftEquiv.symm hierarchy)) =
        (lp.single 2
            (TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH)
            (normalizedThetaSourceVisibleInjectionLinearMap profile) :
              ThetaSourceAwareTwoSidedScaleHilbert) hierarchy
    rw [lp.single_apply_ne 2 _ _ hpreimage]
    rw [lp.single_apply_ne 2 _ _ hhierarchy]
    exact map_zero (thetaProfileScaleMemoryUnitary 0)

/-- The canonical finite theta-kernel source cutoff follows the same exact
source-memory route for every cutoff radius. -/
theorem thetaSourceAwareScaleUnitary_thetaKernelCutoff
    (radius : ℝ) :
    thetaSourceAwareScaleUnitary
        (thetaSourceAwareScaleMemorySeed
          (thetaKernelSourceCutoffProfile radius)) =
      thetaSourceAwareScaleVisibleOutput
        (thetaKernelSourceCutoffProfile radius) :=
  thetaSourceAwareScaleUnitary_sourceMemorySeed _

end

end NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
end AnalyticEEP
end HatHull
end EEPRH
