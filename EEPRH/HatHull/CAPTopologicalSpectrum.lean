import EEPRH.HatHull.CAPReturnFourierModule

/-!
# The conditional topological CAP spectrum bridge

`CAPReturnFourierModule` constructs the exact normalized CAP Fourier module

`(2i/√15) ℤ[ξ,φ]`

and embeds the native Hat frequency polarization into it.  The remaining
step from that exact algebraic module to continuous dynamical eigenvalues is
topological: one needs the published compact Hat hull, its translation
action, and the model-set/maximal-equicontinuous factor which realizes the
normalized dual module.

This file isolates that step without postulating a concrete Hat hull.  A
`CAPTopologicalFactor` is the minimal topological factor data used by the
argument: a continuous `ℝ²` action on a compact hull, a compact additive
factor, a continuous surjective factor map, and translation equivariance.
Maximality of the factor is not needed for the pullback argument itself.

A `NormalizedCAPDualRealization` is the exact missing source-derived
realization: it assigns continuous characters of the compact factor to CAP
coefficients and identifies their translation eigenvalues with the physical
normalized Fourier embedding.  Once this parameter is supplied, every
formalized `frequencyToCAP` frequency is proved to belong to the continuous
dynamical spectrum.

No concrete Hat hull, overlap-coincidence theorem, cut-and-project factor, or
new axiom is introduced here.
-/

namespace EEPRH
namespace HatHull
namespace CAPTopologicalSpectrum

open CAPReturnFourierModule
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Translation actions and compact CAP factors -/

/-- The physical translation plane. -/
abbrev TranslationPlane :=
  Fin 2 → ℝ

/--
The topological data used from the maximal equicontinuous factor of the CAP
hull.

The structure deliberately records only the factor properties used below.
For the concrete CAP application, an inhabitant must be constructed from the
published hull and cut-and-project/model-set realization.  Transporting the
resulting physical spectrum to the polygonal Hat representative additionally
requires the published CAP-to-Hat reprojection theorem.
-/
structure CAPTopologicalFactor
    (Hull Torus : Type*)
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus] where
  /-- Translation of a tiling in the hull. -/
  translate : TranslationPlane → Hull → Hull
  /-- Translation by zero is the identity. -/
  translate_zero :
    ∀ tiling, translate 0 tiling = tiling
  /-- Physical translations act additively. -/
  translate_add :
    ∀ left right tiling,
      translate (left + right) tiling =
        translate left (translate right tiling)
  /-- The translation action is jointly continuous. -/
  continuous_translate :
    Continuous
      (fun input : TranslationPlane × Hull =>
        translate input.1 input.2)
  /-- Translation of the compact additive factor. -/
  torusShift : TranslationPlane →+ Torus
  /-- The factor translation map is continuous. -/
  continuous_torusShift :
    Continuous torusShift
  /-- The compact model-set/maximal-equicontinuous factor map. -/
  factor : Hull → Torus
  /-- The factor map is continuous. -/
  continuous_factor :
    Continuous factor
  /-- The factor map is onto. -/
  factor_surjective :
    Function.Surjective factor
  /-- The factor map intertwines physical and torus translations. -/
  factor_equivariant :
    ∀ translation tiling,
      factor (translate translation tiling) =
        torusShift translation + factor tiling

/-! ## Continuous characters and their pullbacks -/

/--
A continuous additive character of a compact additive factor, written
multiplicatively in `ℂ`.
-/
structure ContinuousTorusCharacter
    (Torus : Type*)
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus] where
  toFun : Torus → ℂ
  continuous_toFun : Continuous toFun
  map_zero : toFun 0 = 1
  map_add :
    ∀ left right,
      toFun (left + right) =
        toFun left * toFun right

/--
A continuous dynamical eigencharacter of the translation action.  Its
eigenvalue is itself a continuous character of the translation plane.
-/
structure ContinuousDynamicalEigencharacter
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus) where
  toFun : Hull → ℂ
  continuous_toFun : Continuous toFun
  eigenvalue : TranslationPlane → ℂ
  continuous_eigenvalue : Continuous eigenvalue
  eigenvalue_zero : eigenvalue 0 = 1
  eigenvalue_add :
    ∀ left right,
      eigenvalue (left + right) =
        eigenvalue left * eigenvalue right
  nonzero :
    ∃ tiling, toFun tiling ≠ 0
  translate_eq :
    ∀ translation tiling,
      toFun (system.translate translation tiling) =
        eigenvalue translation * toFun tiling

/--
Pull a continuous torus character back along the compact CAP factor.
-/
def pullbackCharacter
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus)
    (character : ContinuousTorusCharacter Torus) :
    ContinuousDynamicalEigencharacter system where
  toFun := character.toFun ∘ system.factor
  continuous_toFun :=
    character.continuous_toFun.comp
      system.continuous_factor
  eigenvalue :=
    character.toFun ∘ system.torusShift
  continuous_eigenvalue :=
    character.continuous_toFun.comp
      system.continuous_torusShift
  eigenvalue_zero := by
    simp [character.map_zero]
  eigenvalue_add := by
    intro left right
    simp [character.map_add]
  nonzero := by
    obtain ⟨tiling, htiling⟩ :=
      system.factor_surjective 0
    refine ⟨tiling, ?_⟩
    simp [Function.comp_apply, htiling,
      character.map_zero]
  translate_eq := by
    intro translation tiling
    simp only [Function.comp_apply]
    rw [system.factor_equivariant,
      character.map_add]

/--
Surjectivity of the factor guarantees that a nontrivial dual character stays
nontrivial after pullback.
-/
theorem pullbackCharacter_nontrivial
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus)
    (character : ContinuousTorusCharacter Torus)
    (hcharacter :
      ∃ point, character.toFun point ≠ 1) :
    ∃ tiling,
      (pullbackCharacter system character).toFun tiling ≠ 1 := by
  obtain ⟨point, hpoint⟩ := hcharacter
  obtain ⟨tiling, htiling⟩ :=
    system.factor_surjective point
  exact
    ⟨tiling, by
      simpa [pullbackCharacter, Function.comp_apply,
        htiling] using hpoint⟩

/--
Equivalently: every nontrivial continuous dual character of the compact
factor supplies a nontrivial continuous dynamical eigencharacter of the hull.
-/
theorem nontrivial_dual_character_yields_dynamical_eigencharacter
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus)
    (character : ContinuousTorusCharacter Torus)
    (hcharacter :
      ∃ point, character.toFun point ≠ 1) :
    ∃ eigencharacter :
        ContinuousDynamicalEigencharacter system,
      ∃ tiling, eigencharacter.toFun tiling ≠ 1 := by
  exact
    ⟨pullbackCharacter system character,
      pullbackCharacter_nontrivial
        system character hcharacter⟩

/-! ## Physical wave vectors and continuous spectrum -/

/-- Euclidean pairing after identifying a physical CAP wave vector with `ℂ`. -/
def physicalPairing
    (waveVector : ℂ)
    (translation : TranslationPlane) :
    ℝ :=
  waveVector.re * translation 0 +
    waveVector.im * translation 1

/--
The translation phase of a physical wave vector.  The normalized CAP
embedding contains the source's reciprocal-space scale; the Fourier
convention here is `exp(2πi ⟨k,x⟩)`.
-/
def physicalTranslationPhase
    (waveVector : ℂ)
    (translation : TranslationPlane) :
    ℂ :=
  Complex.exp
    (Complex.I *
      (((2 * Real.pi) *
        physicalPairing waveVector translation : ℝ) : ℂ))

/--
A physical wave vector belongs to the continuous dynamical spectrum when it
is the eigenvalue of a nonzero continuous eigencharacter.
-/
def IsContinuousEigenfrequency
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus)
    (waveVector : ℂ) :
    Prop :=
  ∃ eigencharacter :
      ContinuousDynamicalEigencharacter system,
    ∀ translation,
      eigencharacter.eigenvalue translation =
        physicalTranslationPhase waveVector translation

/-- The continuous physical eigenfrequency set of a CAP factor realization. -/
def continuousEigenfrequencySet
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus) :
    Set ℂ :=
  {waveVector |
    IsContinuousEigenfrequency system waveVector}

/-! ## The exact missing normalized CAP realization -/

/--
The missing published topological realization of the normalized CAP dual
module.

It assigns to every exact CAP coefficient a continuous character of the
compact factor and identifies its translation eigenvalue with the physical
wave vector supplied by `normalizedFourierEmbedding`.
-/
structure NormalizedCAPDualRealization
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus) where
  character :
    CAPCoeff → ContinuousTorusCharacter Torus
  /-- The zero CAP coefficient realizes the trivial character. -/
  character_zero :
    ∀ point,
      (character 0).toFun point = 1
  /-- Addition in the CAP dual module is pointwise character product. -/
  character_add :
    ∀ left right point,
      (character (left + right)).toFun point =
        (character left).toFun point *
          (character right).toFun point
  realizes_normalizedFourier :
    ∀ coefficient translation,
      (character coefficient).toFun
          (system.torusShift translation) =
        physicalTranslationPhase
          (normalizedFourierEmbedding coefficient)
          translation

/--
The topological CAP factor plus normalized dual realization suffices to turn
every exact CAP coefficient into a continuous dynamical eigenfrequency.
-/
theorem normalizedCAPDualRealization_suffices
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus)
    (realization : NormalizedCAPDualRealization system)
    (coefficient : CAPCoeff) :
    IsContinuousEigenfrequency system
      (normalizedFourierEmbedding coefficient) := by
  refine
    ⟨pullbackCharacter system
        (realization.character coefficient), ?_⟩
  intro translation
  exact
    realization.realizes_normalizedFourier
      coefficient translation

/--
In particular, the entire formalized native `frequencyToCAP` family is
contained in the continuous dynamical spectrum.
-/
theorem frequencyToCAP_family_in_continuousSpectrum
    {Hull Torus : Type*}
    [TopologicalSpace Hull]
    [CompactSpace Hull]
    [TopologicalSpace Torus]
    [AddCommGroup Torus]
    [IsTopologicalAddGroup Torus]
    [T2Space Torus]
    [CompactSpace Torus]
    (system : CAPTopologicalFactor Hull Torus)
    (realization : NormalizedCAPDualRealization system) :
    Set.range
        (fun frequency : HatFrequency =>
          normalizedFourierEmbedding
            (frequencyToCAP frequency)) ⊆
      continuousEigenfrequencySet system := by
  rintro waveVector ⟨frequency, rfl⟩
  exact
    normalizedCAPDualRealization_suffices
      system realization (frequencyToCAP frequency)

end

end CAPTopologicalSpectrum
end HatHull
end EEPRH
