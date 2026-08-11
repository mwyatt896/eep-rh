import EEPRH.AnalyticEEP.NativeInfiniteFourierL1Extension

/-!
# Translation covariance of the native infinite ℓ¹ Fourier carrier

`NativeInfiniteFourierL1Extension` constructs the convergent native Fourier
transform on absolutely summable marked Hat-scale states.  This module proves
the infinite analogue of the finite-support translation law.

For an integer offset `m`, source translation is the reindexing

`(τₘ source)(n) = source(n - m)`.

It is a real-linear isometric equivalence of the native `ℓ¹` carrier.  On the
dual side it becomes the intrinsic two-channel phase rotation through angle
`phase * m`.  Thus

`Fourier(τₘ source)(phase) = Rotate(phase * m, Fourier(source)(phase))`.

The proof uses absolute summability to reindex the infinite series and to
commute the finite-dimensional phase rotation with its sum.  No complex
carrier, Gamma, zeta, Xi, RH statement, extra postulate, or desired functional
equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierL1Covariance

open scoped Classical lp ENNReal
open NativeInfiniteFourierL1Extension

noncomputable section

/-! ## Isometric integral translation on the native ℓ¹ carrier -/

/--
Integral marked-scale translation.  Positive `offset` moves a coefficient at
scale `n` to scale `n + offset`.
-/
def translateL1
    (offset : ℤ)
    (source : InfiniteFourierL1Source) :
    InfiniteFourierL1Source :=
  ⟨fun scale =>
      source ((Equiv.addRight offset).symm scale),
    by
      letI : AddCommMonoid ℝ :=
        Real.instAddCommGroup.toAddCommMonoid
      apply (memℓp_gen_iff
        (p := 1) (by norm_num)).2
      have hsummable :=
        (summable_l1Source_norm source).comp_injective
          (Equiv.addRight offset).symm.injective
      simp only [ENNReal.toReal_one,
        Real.rpow_one]
      change Summable
        ((fun scale : ℤ => ‖source scale‖) ∘
          (Equiv.addRight offset).symm)
      exact hsummable⟩

@[simp]
theorem translateL1_apply
    (offset scale : ℤ)
    (source : InfiniteFourierL1Source) :
    translateL1 offset source scale =
      source (scale - offset) := by
  rfl

@[simp]
theorem translateL1_zero
    (source : InfiniteFourierL1Source) :
    translateL1 0 source = source := by
  apply lp.ext
  funext scale
  simp

@[simp]
theorem translateL1_add
    (offset : ℤ)
    (left right : InfiniteFourierL1Source) :
    translateL1 offset (left + right) =
      translateL1 offset left +
        translateL1 offset right := by
  apply lp.ext
  funext scale
  rfl

@[simp]
theorem translateL1_smul
    (offset : ℤ)
    (scalar : ℝ)
    (source : InfiniteFourierL1Source) :
    translateL1 offset (scalar • source) =
      scalar • translateL1 offset source := by
  apply lp.ext
  funext scale
  rfl

@[simp]
theorem translateL1_neg_comp
    (offset : ℤ)
    (source : InfiniteFourierL1Source) :
    translateL1 (-offset)
        (translateL1 offset source) =
      source := by
  apply lp.ext
  funext scale
  simp [translateL1_apply]

@[simp]
theorem translateL1_comp_neg
    (offset : ℤ)
    (source : InfiniteFourierL1Source) :
    translateL1 offset
        (translateL1 (-offset) source) =
      source := by
  apply lp.ext
  funext scale
  simp [translateL1_apply]

/-- Integral marked-scale translation preserves the native `ℓ¹` norm. -/
theorem norm_translateL1
    (offset : ℤ)
    (source : InfiniteFourierL1Source) :
    ‖translateL1 offset source‖ =
      ‖source‖ := by
  rw [lp.norm_eq_tsum_rpow
    (p := 1) (by norm_num)]
  rw [lp.norm_eq_tsum_rpow
    (p := 1) (by norm_num)]
  simp only [ENNReal.toReal_one, one_div,
    inv_one, Real.rpow_one]
  change
    (∑' scale : ℤ,
      ‖source
        ((Equiv.addRight offset).symm scale)‖) =
      ∑' scale : ℤ, ‖source scale‖
  exact
    Equiv.tsum_eq
      (Equiv.addRight offset).symm
      (fun scale : ℤ => ‖source scale‖)

/--
Integral translation bundled as a real-linear isometric equivalence of the
native absolutely summable carrier.
-/
def translateL1LinearIsometryEquiv
    (offset : ℤ) :
    InfiniteFourierL1Source ≃ₗᵢ[ℝ]
      InfiniteFourierL1Source where
  toFun := translateL1 offset
  invFun := translateL1 (-offset)
  left_inv := translateL1_neg_comp offset
  right_inv := translateL1_comp_neg offset
  map_add' := translateL1_add offset
  map_smul' := translateL1_smul offset
  norm_map' := norm_translateL1 offset

/-! ## Intrinsic two-channel phase rotation -/

/-- Native rotation of the two Hat-energy phase channels. -/
def rotatePhaseValue
    (angle : ℝ)
    (value : NativePhaseValue) :
    NativePhaseValue :=
  (Real.cos angle • value.1 -
      Real.sin angle • value.2,
   Real.sin angle • value.1 +
      Real.cos angle • value.2)

/-- The native phase rotation bundled as a continuous real-linear map. -/
def rotatePhaseValueCLM
    (angle : ℝ) :
    NativePhaseValue →L[ℝ]
      NativePhaseValue :=
  let fstMap :=
    ContinuousLinearMap.fst ℝ
      Hat.RealEnergySector
      Hat.RealEnergySector
  let sndMap :=
    ContinuousLinearMap.snd ℝ
      Hat.RealEnergySector
      Hat.RealEnergySector
  ((Real.cos angle) • fstMap -
      (Real.sin angle) • sndMap).prod
    ((Real.sin angle) • fstMap +
      (Real.cos angle) • sndMap)

@[simp]
theorem rotatePhaseValueCLM_apply
    (angle : ℝ)
    (value : NativePhaseValue) :
    rotatePhaseValueCLM angle value =
      rotatePhaseValue angle value := by
  rfl

@[simp]
theorem rotatePhaseValue_zero
    (angle : ℝ) :
    rotatePhaseValue angle 0 = 0 := by
  simp [rotatePhaseValue]

theorem rotatePhaseValue_add
    (angle : ℝ)
    (left right : NativePhaseValue) :
    rotatePhaseValue angle (left + right) =
      rotatePhaseValue angle left +
        rotatePhaseValue angle right := by
  apply Prod.ext <;>
    simp [rotatePhaseValue,
      smul_add, sub_eq_add_neg] <;>
    abel

theorem rotatePhaseValue_smul
    (angle scalar : ℝ)
    (value : NativePhaseValue) :
    rotatePhaseValue angle (scalar • value) =
      scalar • rotatePhaseValue angle value := by
  apply Prod.ext <;>
    simp [rotatePhaseValue] <;>
    module

/-!
One translated summand is exactly the native rotation of the original
summand.  This is the local algebraic core of the covariance theorem.
-/
theorem translated_term_eq_rotate
    (offset scale : ℤ)
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    l1FourierTerm
        (translateL1 offset source)
        (scale + offset) phase =
      rotatePhaseValue
        (phase * (offset : ℝ))
        (l1FourierTerm source scale phase) := by
  rw [l1FourierTerm, l1FourierTerm]
  simp only [translateL1_apply]
  have hindex :
      scale + offset - offset = scale := by
    ring
  rw [hindex]
  apply Prod.ext
  · rw [show
      phase * ((scale + offset : ℤ) : ℝ) =
        phase * (scale : ℝ) +
          phase * (offset : ℝ) by
      push_cast
      ring]
    rw [Real.cos_add]
    simp [rotatePhaseValue, sub_smul]
    module
  · rw [show
      phase * ((scale + offset : ℤ) : ℝ) =
        phase * (scale : ℝ) +
          phase * (offset : ℝ) by
      push_cast
      ring]
    rw [Real.sin_add]
    simp [rotatePhaseValue, add_smul]
    module

/-! ## Commuting rotation with the absolutely convergent series -/

/-- The cosine-channel series is summable for every native `ℓ¹` source. -/
theorem summable_cos_channel
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    Summable
      (fun scale : ℤ =>
        Real.cos (phase * (scale : ℝ)) •
          source scale) := by
  apply Summable.of_norm
  exact
    (summable_l1Source_norm source).of_nonneg_of_le
      (fun _ => norm_nonneg _)
      (fun scale => by
        rw [norm_smul, Real.norm_eq_abs]
        exact
          mul_le_of_le_one_left
            (norm_nonneg _)
            (Real.abs_cos_le_one _))

/-- The sine-channel series is summable for every native `ℓ¹` source. -/
theorem summable_sin_channel
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    Summable
      (fun scale : ℤ =>
        Real.sin (phase * (scale : ℝ)) •
          source scale) := by
  apply Summable.of_norm
  exact
    (summable_l1Source_norm source).of_nonneg_of_le
      (fun _ => norm_nonneg _)
      (fun scale => by
        rw [norm_smul, Real.norm_eq_abs]
        exact
          mul_le_of_le_one_left
            (norm_nonneg _)
            (Real.abs_sin_le_one _))

/-- Rotation commutes with the absolutely convergent two-channel series. -/
theorem tsum_rotatePhaseValue
    (angle phase : ℝ)
    (source : InfiniteFourierL1Source) :
    (∑' scale : ℤ,
        rotatePhaseValue angle
          (l1FourierTerm source scale phase)) =
      rotatePhaseValue angle
        (∑' scale : ℤ,
          l1FourierTerm source scale phase) := by
  rw [← rotatePhaseValueCLM_apply]
  simp_rw [← rotatePhaseValueCLM_apply]
  exact
    ((rotatePhaseValueCLM angle).map_tsum
      (summable_l1FourierTerm
        source phase)).symm

/-! ## Exact infinite translation/phase covariance -/

/--
Translation by an integral Hat scale becomes intrinsic two-channel phase
rotation on the convergent native Fourier transform.
-/
theorem l1FourierFunction_translate
    (offset : ℤ)
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    l1FourierFunction
        (translateL1 offset source) phase =
      rotatePhaseValue
        (phase * (offset : ℝ))
        (l1FourierFunction source phase) := by
  rw [l1FourierFunction, l1FourierFunction]
  calc
    (∑' scale : ℤ,
        l1FourierTerm
          (translateL1 offset source)
          scale phase) =
        ∑' scale : ℤ,
          l1FourierTerm
            (translateL1 offset source)
            (scale + offset) phase := by
      exact
        (Equiv.tsum_eq
          (Equiv.addRight offset)
          (fun scale : ℤ =>
            l1FourierTerm
              (translateL1 offset source)
              scale phase)).symm
    _ =
        ∑' scale : ℤ,
          rotatePhaseValue
            (phase * (offset : ℝ))
            (l1FourierTerm source scale phase) := by
      congr 1
      funext scale
      exact
        translated_term_eq_rotate
          offset scale source phase
    _ =
        rotatePhaseValue
          (phase * (offset : ℝ))
          (∑' scale : ℤ,
            l1FourierTerm source scale phase) :=
      tsum_rotatePhaseValue
        (phase * (offset : ℝ))
        phase source

/-- Bounded-continuous transform form of the exact covariance law. -/
theorem l1Fourier_translate
    (offset : ℤ)
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    l1Fourier
        (translateL1 offset source) phase =
      rotatePhaseValue
        (phase * (offset : ℝ))
        (l1Fourier source phase) := by
  simpa [l1Fourier_apply] using
    l1FourierFunction_translate
      offset source phase

end

end NativeInfiniteFourierL1Covariance
end AnalyticEEP
end HatHull
end EEPRH
