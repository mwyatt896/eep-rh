import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceSystemNode
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaScaleMemoryUnitary

/-!
# The authenticated theta source as a positive Hat memory channel

This file linearizes the already proved stationary-`H` source-detail map and
places it in the genuine two-port scale-memory Hilbert carrier.  The fixed
Hat colligation then exchanges that pure memory current with a pure visible
detail current.  The construction retains the full continuous theta/CAP
profile and is parameter independent.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceMemoryHilbert

open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeContinuousThetaCAPHilbertCarrier
open NativeHilbertFoldObstruction
open MetaTile

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-- Singleton insertion at the authenticated stationary-`H` occurrence is
additive. -/
theorem thetaSourceOccurrenceSeed_add
    (left right : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceOccurrenceSeed (left + right) =
      thetaSourceOccurrenceSeed left + thetaSourceOccurrenceSeed right := by
  unfold thetaSourceOccurrenceSeed
  exact PiLp.single_add 2 thetaSourceOccurrencePatch

/-- Singleton insertion at the authenticated stationary-`H` occurrence is
complex linear. -/
theorem thetaSourceOccurrenceSeed_smul
    (scalar : ℂ)
    (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceOccurrenceSeed (scalar • state) =
      scalar • thetaSourceOccurrenceSeed state := by
  apply PiLp.ext
  intro patch
  by_cases hpatch : patch = thetaSourceOccurrencePatch
  · subst patch
    simp [thetaSourceOccurrenceSeed]
  · simp [thetaSourceOccurrenceSeed, hpatch]

/-- The complete authenticated source-detail channel is additive. -/
theorem thetaSourceOccurrenceDetail_add
    (left right : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceOccurrenceDetail (left + right) =
      thetaSourceOccurrenceDetail left +
        thetaSourceOccurrenceDetail right := by
  unfold thetaSourceOccurrenceDetail
  rw [thetaSourceOccurrenceSeed_add,
    thetaProfileOccurrenceDetail_add]

/-- The complete authenticated source-detail channel commutes with complex
scaling. -/
theorem thetaSourceOccurrenceDetail_smul
    (scalar : ℂ)
    (state : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceOccurrenceDetail (scalar • state) =
      scalar • thetaSourceOccurrenceDetail state := by
  unfold thetaSourceOccurrenceDetail
  rw [thetaSourceOccurrenceSeed_smul]
  unfold thetaProfileOccurrenceDetail
  rw [map_smul, smul_sub]

/-- The stationary-`H` source detail is linear in the complete CAP profile. -/
def thetaSourceOccurrenceDetailLinearMap :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert 0 where
  toFun := thetaSourceOccurrenceDetail
  map_add' := thetaSourceOccurrenceDetail_add
  map_smul' := thetaSourceOccurrenceDetail_smul

/-- The authenticated source detail is contractive before normalization. -/
theorem norm_thetaSourceOccurrenceDetail_le
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaSourceOccurrenceDetail profile‖ ≤ ‖profile‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [thetaSourceOccurrenceDetail_energy]
  have hprobNonneg : 0 ≤ slotProbability H hSlotZero :=
    (slotProbability_pos H hSlotZero).le
  nlinarith [sq_nonneg ‖profile‖]

/-- Continuous-linear form of the authenticated source-detail channel. -/
def thetaSourceOccurrenceDetailCLM :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  LinearMap.mkContinuous thetaSourceOccurrenceDetailLinearMap 1 (by
    intro profile
    change ‖thetaSourceOccurrenceDetail profile‖ ≤ 1 * ‖profile‖
    simpa using norm_thetaSourceOccurrenceDetail_le profile)

@[simp]
theorem thetaSourceOccurrenceDetailCLM_apply
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceOccurrenceDetailCLM profile =
      thetaSourceOccurrenceDetail profile :=
  rfl

/-! ## Incidence normalization -/

/-- Positive incidence weight of the authenticated Hat-detail channel. -/
def thetaSourceDetailWeight : ℝ :=
  Real.sqrt (1 - slotProbability H hSlotZero)

theorem thetaSourceDetailWeight_pos :
    0 < thetaSourceDetailWeight := by
  unfold thetaSourceDetailWeight
  exact Real.sqrt_pos.2 (sub_pos.mpr hSlotZero_probability_lt_one)

theorem thetaSourceDetailWeight_sq :
    thetaSourceDetailWeight ^ 2 =
      1 - slotProbability H hSlotZero := by
  unfold thetaSourceDetailWeight
  exact Real.sq_sqrt (sub_nonneg.mpr hSlotZero_probability_lt_one.le)

/-- The unnormalized detail has exactly the incidence weight times the
complete source-profile norm. -/
theorem norm_thetaSourceOccurrenceDetail
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaSourceOccurrenceDetail profile‖ =
      thetaSourceDetailWeight * ‖profile‖ := by
  apply
    (sq_eq_sq₀
      (norm_nonneg _)
      (mul_nonneg thetaSourceDetailWeight_pos.le
        (norm_nonneg _))).mp
  rw [thetaSourceOccurrenceDetail_energy, mul_pow,
    thetaSourceDetailWeight_sq]

/-- Normalize the authenticated source occurrence using only its proved Hat
incidence probability. -/
def normalizedThetaSourceOccurrenceDetailLinearMap :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  ((thetaSourceDetailWeight : ℂ)⁻¹) •
    thetaSourceOccurrenceDetailLinearMap

@[simp]
theorem normalizedThetaSourceOccurrenceDetailLinearMap_apply
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    normalizedThetaSourceOccurrenceDetailLinearMap profile =
      ((thetaSourceDetailWeight : ℂ)⁻¹) •
        thetaSourceOccurrenceDetail profile :=
  rfl

/-- Incidence normalization makes the source/detail embedding exactly
isometric; no spectral parameter enters the normalization. -/
theorem norm_normalizedThetaSourceOccurrenceDetail
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖normalizedThetaSourceOccurrenceDetailLinearMap profile‖ =
      ‖profile‖ := by
  rw [normalizedThetaSourceOccurrenceDetailLinearMap_apply, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos thetaSourceDetailWeight_pos,
    norm_thetaSourceOccurrenceDetail]
  field_simp [thetaSourceDetailWeight_pos.ne']

/-- The normalized occurrence insertion as a genuine linear isometry. -/
def normalizedThetaSourceOccurrenceDetailIsometry :
    ContinuousThetaCAPCoefficientHilbert →ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  LinearIsometry.mk normalizedThetaSourceOccurrenceDetailLinearMap
    norm_normalizedThetaSourceOccurrenceDetail

/-- Isometric insertion of the normalized authenticated source into the
scale-memory port. -/
def normalizedThetaSourceMemoryInjection :
    ContinuousThetaCAPCoefficientHilbert →ₗᵢ[ℂ]
      ThetaProfileScaleMemoryHilbert 0 where
  toFun := fun profile =>
    WithLp.toLp 2
      (0, normalizedThetaSourceOccurrenceDetailIsometry profile)
  map_add' := by
    intro left right
    apply WithLp.ofLp_injective
    simp
  map_smul' := by
    intro scalar state
    apply WithLp.ofLp_injective
    simp
  norm_map' := by
    intro profile
    change
      ‖WithLp.toLp 2
          (0, normalizedThetaSourceOccurrenceDetailIsometry profile)‖ =
        ‖profile‖
    rw [WithLp.norm_toLp_snd]
    exact normalizedThetaSourceOccurrenceDetailIsometry.norm_map profile

/-- The same normalized source placed in visible Hat detail. -/
def normalizedThetaSourceVisibleInjectionLinearMap :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      ThetaProfileScaleMemoryHilbert 0 where
  toFun := fun profile =>
    WithLp.toLp 2
      (normalizedThetaSourceOccurrenceDetailIsometry profile, 0)
  map_add' := by
    intro left right
    apply WithLp.ofLp_injective
    simp
  map_smul' := by
    intro scalar state
    apply WithLp.ofLp_injective
    simp

/-- The fixed Hat colligation routes the normalized source memory into
visible authenticated detail exactly. -/
theorem thetaProfileScaleMemoryUnitary_normalizedSourceMemory
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileScaleMemoryUnitary 0
        (normalizedThetaSourceMemoryInjection profile) =
      normalizedThetaSourceVisibleInjectionLinearMap profile := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change
      thetaProfileOccurrenceVisible 0 0 +
          thetaProfileOccurrenceDetail 0
            (normalizedThetaSourceOccurrenceDetailIsometry profile) =
        normalizedThetaSourceOccurrenceDetailIsometry profile
    change
      thetaProfileOccurrenceVisible 0 0 +
          thetaProfileOccurrenceDetail 0
            (((thetaSourceDetailWeight : ℂ)⁻¹) •
              thetaSourceOccurrenceDetail profile) =
        ((thetaSourceDetailWeight : ℂ)⁻¹) •
          thetaSourceOccurrenceDetail profile
    rw [show thetaProfileOccurrenceDetail 0
          (((thetaSourceDetailWeight : ℂ)⁻¹) •
            thetaSourceOccurrenceDetail profile) =
        ((thetaSourceDetailWeight : ℂ)⁻¹) •
          thetaProfileOccurrenceDetail 0
            (thetaSourceOccurrenceDetail profile) by
      unfold thetaProfileOccurrenceDetail
      simp [smul_sub]]
    unfold thetaSourceOccurrenceDetail
    rw [thetaProfileOccurrenceDetail_idempotent 0
      (thetaSourceOccurrenceSeed profile)]
    simp
  · change
      thetaProfileOccurrenceDetail 0 0 -
          thetaProfileOccurrenceVisible 0
            (normalizedThetaSourceOccurrenceDetailIsometry profile) = 0
    change
      thetaProfileOccurrenceDetail 0 0 -
          thetaProfileOccurrenceVisible 0
            (((thetaSourceDetailWeight : ℂ)⁻¹) •
              thetaSourceOccurrenceDetail profile) = 0
    rw [map_smul]
    unfold thetaSourceOccurrenceDetail
    rw [thetaProfileOccurrenceVisible_detail 0
      (thetaSourceOccurrenceSeed profile)]
    unfold thetaProfileOccurrenceDetail
    simp

/-- Put a source profile entirely in the Hat scale-memory port. -/
def thetaSourceMemoryInjectionLinearMap :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      ThetaProfileScaleMemoryHilbert 0 where
  toFun := fun profile =>
    WithLp.toLp 2 (0, thetaSourceOccurrenceDetail profile)
  map_add' := by
    intro left right
    apply WithLp.ofLp_injective
    simp [thetaSourceOccurrenceDetail_add]
  map_smul' := by
    intro scalar state
    apply WithLp.ofLp_injective
    simp [thetaSourceOccurrenceDetail_smul]

/-- The pure-memory source injection is contractive. -/
theorem norm_thetaSourceMemoryInjection_le
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaSourceMemoryInjectionLinearMap profile‖ ≤ ‖profile‖ := by
  have hnorm :
      ‖thetaSourceMemoryInjectionLinearMap profile‖ =
        ‖thetaSourceOccurrenceDetail profile‖ := by
    change
      ‖WithLp.toLp 2
          (0, thetaSourceOccurrenceDetail profile)‖ =
        ‖thetaSourceOccurrenceDetail profile‖
    exact WithLp.norm_toLp_snd 2 _ _ _
  rw [hnorm]
  exact norm_thetaSourceOccurrenceDetail_le profile

/-- Continuous-linear source injection into the positive memory carrier. -/
def thetaSourceMemoryInjection :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ThetaProfileScaleMemoryHilbert 0 :=
  LinearMap.mkContinuous thetaSourceMemoryInjectionLinearMap 1 (by
    intro profile
    simpa using norm_thetaSourceMemoryInjection_le profile)

/-- Put the same authenticated detail entirely in the visible port. -/
def thetaSourceVisibleDetailInjectionLinearMap :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      ThetaProfileScaleMemoryHilbert 0 where
  toFun := fun profile =>
    WithLp.toLp 2 (thetaSourceOccurrenceDetail profile, 0)
  map_add' := by
    intro left right
    apply WithLp.ofLp_injective
    simp [thetaSourceOccurrenceDetail_add]
  map_smul' := by
    intro scalar state
    apply WithLp.ofLp_injective
    simp [thetaSourceOccurrenceDetail_smul]

/-- The incidence unitary routes the complete theta source from memory into
visible Hat detail, without discarding any profile coordinate. -/
theorem thetaProfileScaleMemoryUnitary_sourceMemory
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileScaleMemoryUnitary 0
        (thetaSourceMemoryInjection profile) =
      thetaSourceVisibleDetailInjectionLinearMap profile := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change
      thetaProfileOccurrenceVisible 0 0 +
          thetaProfileOccurrenceDetail 0
            (thetaSourceOccurrenceDetail profile) =
        thetaSourceOccurrenceDetail profile
    unfold thetaSourceOccurrenceDetail
    rw [thetaProfileOccurrenceDetail_idempotent 0
      (thetaSourceOccurrenceSeed profile)]
    simp
  · change
      thetaProfileOccurrenceDetail 0 0 -
          thetaProfileOccurrenceVisible 0
            (thetaSourceOccurrenceDetail profile) = 0
    unfold thetaSourceOccurrenceDetail
    rw [thetaProfileOccurrenceVisible_detail 0
      (thetaSourceOccurrenceSeed profile)]
    unfold thetaProfileOccurrenceDetail
    simp

/-- Exact positive energy carried by the pure source-memory channel. -/
theorem thetaSourceMemoryInjection_energy
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaSourceMemoryInjection profile‖ ^ 2 =
      (1 - slotProbability H hSlotZero) * ‖profile‖ ^ 2 := by
  change
    ‖WithLp.toLp 2
        (0, thetaSourceOccurrenceDetail profile)‖ ^ 2 = _
  rw [WithLp.norm_toLp_snd]
  exact thetaSourceOccurrenceDetail_energy profile

/-- The fixed incidence unitary is Hermitian because it is both unitary and
an involution. -/
theorem thetaProfileScaleMemoryUnitary_symmetric
    (left right : ThetaProfileScaleMemoryHilbert 0) :
    inner ℂ (thetaProfileScaleMemoryUnitary 0 left) right =
      inner ℂ left (thetaProfileScaleMemoryUnitary 0 right) := by
  calc
    inner ℂ (thetaProfileScaleMemoryUnitary 0 left) right =
        inner ℂ (thetaProfileScaleMemoryUnitary 0 left)
          (thetaProfileScaleMemoryUnitary 0
            (thetaProfileScaleMemoryUnitary 0 right)) := by
          rw [thetaProfileScaleMemoryUnitary_sq]
    _ = inner ℂ left (thetaProfileScaleMemoryUnitary 0 right) := by
      exact (thetaProfileScaleMemoryUnitary 0).inner_map_map
        left (thetaProfileScaleMemoryUnitary 0 right)

end

end NativeProfileFaithfulHatThetaSourceMemoryHilbert
end AnalyticEEP
end HatHull
end EEPRH
