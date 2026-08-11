import EEPRH.HatHull.CAPMinkowskiTopologicalLattice
import EEPRH.HatHull.CAPTopologicalSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The normalized CAP dual on the compact Minkowski torus

`CAPMinkowskiTopologicalLattice` proves that the published CAP Minkowski
lattice is a full-rank lattice in `ℝ⁴` and that its quotient is a compact
Hausdorff topological additive group.  `CAPMinkowskiTorus` already constructs
the exact integral pairing and the corresponding additive characters of the
algebraic quotient.

This file joins those two unconditional results.  It proves that:

* the physical plane embeds continuously as the first two Minkowski
  coordinates;
* quotienting that plane gives a continuous canonical torus shift;
* every normalized CAP dual character is continuous;
* coefficient zero and coefficient addition give the trivial character and
  pointwise character multiplication;
* on the canonical physical shift, the character is exactly
  `exp(2πi ⟨normalizedFourierEmbedding coefficient, translation⟩)`.

Consequently, any `CAPTopologicalFactor` whose recorded torus shift is this
canonical shift has a concrete `NormalizedCAPDualRealization`.

This is a theorem about the published Minkowski lattice and its compact
quotient.  It does **not** construct a Hat hull, identify this quotient with
the Hat maximal equicontinuous factor, prove pure point spectrum, or establish
CAP-to-Hat reprojection.  Those remain separate source-level dynamical
interfaces.
-/

namespace EEPRH
namespace HatHull
namespace CAPMinkowskiDualRealization

open CAPMinkowskiTorus
open CAPMinkowskiTopologicalLattice
open CAPTopologicalSpectrum
open CAPReturnFourierModule

noncomputable section

/-! ## The canonical physical shift -/

/--
The direct physical plane inside the joint physical/internal Minkowski
space.  Internal coordinates are zero.
-/
def physicalPlaneInclusion :
    TranslationPlane →+ CAPMinkowskiSpace where
  toFun translation :=
    ![translation 0, translation 1, 0, 0]
  map_zero' := by
    ext index
    fin_cases index <;> simp
  map_add' left right := by
    ext index
    fin_cases index <;> simp

theorem physicalPlaneInclusion_continuous :
    Continuous physicalPlaneInclusion := by
  change Continuous
    (fun translation : TranslationPlane =>
      ![translation 0, translation 1, 0, 0])
  fun_prop

/--
The canonical physical translation of the compact CAP Minkowski torus.
-/
def canonicalCAPMinkowskiTorusShift :
    TranslationPlane →+
      CAPMinkowskiTopologicalTorus :=
  capMinkowskiTopologicalTorusMk.comp
    physicalPlaneInclusion

theorem canonicalCAPMinkowskiTorusShift_continuous :
    Continuous canonicalCAPMinkowskiTorusShift :=
  capMinkowskiTopologicalTorusMk_continuous.comp
    physicalPlaneInclusion_continuous

/-! ## Continuous normalized-dual characters -/

theorem normalizedDualMinkowskiForm_continuous
    (dual : CAPCoeff) :
    Continuous (normalizedDualMinkowskiForm dual) := by
  change Continuous
    (fun point : CAPMinkowskiSpace =>
      (2 / Real.sqrt 15) *
        (-physicalImagEmbedding dual * point 0 +
          physicalRealEmbedding dual * point 1 -
          internalImagEmbedding dual * point 2 +
          internalRealEmbedding dual * point 3))
  fun_prop

theorem normalizedDualAmbientCharacter_continuous
    (dual : CAPCoeff) :
    Continuous (normalizedDualAmbientCharacter dual) := by
  exact
    QuotientAddGroup.continuous_mk.comp
      (normalizedDualMinkowskiForm_continuous dual)

theorem normalizedDualTorusCharacter_continuous
    (dual : CAPCoeff) :
    Continuous (normalizedDualTorusCharacter dual) := by
  exact
    (normalizedDualAmbientCharacter_continuous dual).quotient_lift _

/--
The normalized additive CAP dual character, now regarded as a continuous
complex-valued multiplicative character of the compact Minkowski torus.
-/
def normalizedDualContinuousCharacter
    (dual : CAPCoeff) :
    ContinuousTorusCharacter
      CAPMinkowskiTopologicalTorus where
  toFun point :=
    (AddCircle.toCircle
      (normalizedDualTorusCharacter dual point) : ℂ)
  continuous_toFun :=
    continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp
        (normalizedDualTorusCharacter_continuous dual))
  map_zero := by
    simp
  map_add left right := by
    rw [map_add, AddCircle.toCircle_add]
    rfl

theorem normalizedDualContinuousCharacter_zero
    (point : CAPMinkowskiTopologicalTorus) :
    (normalizedDualContinuousCharacter 0).toFun point = 1 := by
  induction point using QuotientAddGroup.induction_on with
  | _ point =>
      change
        (AddCircle.toCircle
          (normalizedDualTorusCharacter 0
            (capAlgebraicTorusMk point)) : ℂ) = 1
      rw [normalizedDualTorusCharacter_mk]
      simp [normalizedDualAmbientCharacter,
        normalizedDualMinkowskiForm]

theorem normalizedDualContinuousCharacter_add
    (left right : CAPCoeff)
    (point : CAPMinkowskiTopologicalTorus) :
    (normalizedDualContinuousCharacter
        (left + right)).toFun point =
      (normalizedDualContinuousCharacter left).toFun point *
        (normalizedDualContinuousCharacter right).toFun point := by
  induction point using QuotientAddGroup.induction_on with
  | _ point =>
      change
        (AddCircle.toCircle
          (normalizedDualTorusCharacter
            (left + right)
            (capAlgebraicTorusMk point)) : ℂ) =
          (AddCircle.toCircle
            (normalizedDualTorusCharacter left
              (capAlgebraicTorusMk point)) : ℂ) *
            (AddCircle.toCircle
              (normalizedDualTorusCharacter right
                (capAlgebraicTorusMk point)) : ℂ)
      rw [normalizedDualTorusCharacter_mk,
        normalizedDualTorusCharacter_mk,
        normalizedDualTorusCharacter_mk]
      change
        (AddCircle.toCircle
          (realModOne
            (normalizedDualMinkowskiForm
              (left + right) point)) : ℂ) = _
      rw [show
        normalizedDualMinkowskiForm
            (left + right) point =
          normalizedDualMinkowskiForm left point +
            normalizedDualMinkowskiForm right point by
        simp [normalizedDualMinkowskiForm]
        ring]
      rw [map_add, AddCircle.toCircle_add]
      rfl

/-! ## Exact identification of the physical phase -/

theorem physicalCAPCoeff_re
    (dual : CAPCoeff) :
    (physicalCAPCoeff dual).re =
      physicalRealEmbedding dual := by
  rcases dual with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp [physicalCAPCoeff, physicalHatCoeff,
    physicalXi, physicalRealEmbedding,
    capRealFrequency, capXiFrequency,
    AnalyticEEP.NativeHatFrequencyModule.expandingCoordinate]
  ring

theorem physicalCAPCoeff_im
    (dual : CAPCoeff) :
    (physicalCAPCoeff dual).im =
      physicalImagEmbedding dual := by
  rcases dual with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp [physicalCAPCoeff, physicalHatCoeff,
    physicalXi, physicalImagEmbedding,
    capXiFrequency,
    AnalyticEEP.NativeHatFrequencyModule.expandingCoordinate]
  ring

theorem normalizedFourierEmbedding_re
    (dual : CAPCoeff) :
    (normalizedFourierEmbedding dual).re =
      -(2 / Real.sqrt 15) *
        physicalImagEmbedding dual := by
  have hsqrtFifteenNe : Real.sqrt 15 ≠ 0 := by
    positivity
  have hsqrtFifteenSq :
      (Real.sqrt 15) ^ 2 = 15 := by
    norm_num
  change
    (normalizedFourierScale *
      physicalCAPCoeff dual).re = _
  rw [Complex.mul_re]
  simp [normalizedFourierScale,
    Complex.div_re, Complex.div_im,
    physicalCAPCoeff_re,
    physicalCAPCoeff_im]
  field_simp [hsqrtFifteenNe]
  all_goals simp [hsqrtFifteenSq]

theorem normalizedFourierEmbedding_im
    (dual : CAPCoeff) :
    (normalizedFourierEmbedding dual).im =
      (2 / Real.sqrt 15) *
        physicalRealEmbedding dual := by
  have hsqrtFifteenNe : Real.sqrt 15 ≠ 0 := by
    positivity
  have hsqrtFifteenSq :
      (Real.sqrt 15) ^ 2 = 15 := by
    norm_num
  change
    (normalizedFourierScale *
      physicalCAPCoeff dual).im = _
  rw [Complex.mul_im]
  simp [normalizedFourierScale,
    Complex.div_re, Complex.div_im,
    physicalCAPCoeff_re,
    physicalCAPCoeff_im]
  field_simp [hsqrtFifteenNe]
  all_goals simp [hsqrtFifteenSq]

/--
On the physical plane, the full normalized Minkowski covector is exactly
the Euclidean pairing with the published normalized Fourier vector.
-/
theorem normalizedDualMinkowskiForm_physicalPlaneInclusion
    (dual : CAPCoeff)
    (translation : TranslationPlane) :
    normalizedDualMinkowskiForm dual
        (physicalPlaneInclusion translation) =
      physicalPairing
        (normalizedFourierEmbedding dual)
        translation := by
  change
    normalizedDualMinkowskiForm dual
        (physicalPlaneInclusion translation) =
      (normalizedFourierEmbedding dual).re *
          translation 0 +
        (normalizedFourierEmbedding dual).im *
          translation 1
  rw [normalizedFourierEmbedding_re,
    normalizedFourierEmbedding_im]
  simp [normalizedDualMinkowskiForm,
    physicalPlaneInclusion]
  ring

theorem coe_toCircle_realModOne
    (value : ℝ) :
    ((AddCircle.toCircle
        (realModOne value) : Circle) : ℂ) =
      Complex.exp
        ((((2 * Real.pi) * value : ℝ) : ℂ) *
          Complex.I) := by
  change
    ((AddCircle.toCircle
        (value : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  norm_num

/--
Exact `2π` phase identity for the canonical physical translation.
-/
theorem normalizedDualContinuousCharacter_canonicalShift
    (dual : CAPCoeff)
    (translation : TranslationPlane) :
    (normalizedDualContinuousCharacter dual).toFun
        (canonicalCAPMinkowskiTorusShift translation) =
      physicalTranslationPhase
        (normalizedFourierEmbedding dual)
        translation := by
  rw [normalizedDualContinuousCharacter,
    canonicalCAPMinkowskiTorusShift]
  change
    (AddCircle.toCircle
      (normalizedDualTorusCharacter dual
        (capMinkowskiTopologicalTorusMk
          (physicalPlaneInclusion translation))) : ℂ) = _
  change
    (AddCircle.toCircle
      (normalizedDualTorusCharacter dual
        (capAlgebraicTorusMk
          (physicalPlaneInclusion translation))) : ℂ) = _
  rw [normalizedDualTorusCharacter_mk]
  change
    (AddCircle.toCircle
      (realModOne
        (normalizedDualMinkowskiForm dual
          (physicalPlaneInclusion translation))) : ℂ) = _
  rw [coe_toCircle_realModOne]
  rw [normalizedDualMinkowskiForm_physicalPlaneInclusion]
  simp [physicalTranslationPhase]
  ring_nf

/-! ## The concrete realization interface -/

/--
A compact CAP factor uses the canonical physical Minkowski shift when its
recorded torus translation is definitionally the shift constructed above.
-/
def UsesCanonicalCAPMinkowskiTorusShift
    {Hull : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    (system :
      CAPTopologicalFactor Hull
        CAPMinkowskiTopologicalTorus) :
    Prop :=
  system.torusShift =
    canonicalCAPMinkowskiTorusShift

/--
The compact Minkowski torus supplies a normalized CAP dual realization for
every topological factor whose torus shift is the canonical physical shift.

The factor's hull, factor map, and equivariance fields remain explicit input;
this theorem supplies only the previously missing compact-torus characters.
-/
def canonicalNormalizedCAPDualRealization
    {Hull : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    (system :
      CAPTopologicalFactor Hull
        CAPMinkowskiTopologicalTorus)
    (hshift :
      UsesCanonicalCAPMinkowskiTorusShift system) :
    NormalizedCAPDualRealization system where
  character :=
    normalizedDualContinuousCharacter
  character_zero :=
    normalizedDualContinuousCharacter_zero
  character_add :=
    normalizedDualContinuousCharacter_add
  realizes_normalizedFourier := by
    intro coefficient translation
    change
      system.torusShift =
        canonicalCAPMinkowskiTorusShift at hshift
    rw [hshift]
    exact
      normalizedDualContinuousCharacter_canonicalShift
        coefficient translation

end

end CAPMinkowskiDualRealization
end HatHull
end EEPRH
