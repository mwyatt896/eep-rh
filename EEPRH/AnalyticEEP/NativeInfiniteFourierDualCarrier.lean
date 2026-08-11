import EEPRH.AnalyticEEP.NativeInfiniteFourierCarrierBoundary

/-!
# A native infinite Fourier dual carrier

`NativeInfiniteFourierCarrierBoundary` proves that the finite cyclic
delta-to-constant rule cannot land in the same nonperiodic `ℓ²` Hat scale
carrier: a nonzero constant-amplitude state on the full marked `ℤ` orbit is
not square-summable.

This module constructs the corresponding positive algebraic replacement.  A
finite marked-scale input is a finitely supported function

`ℤ →₀ ParameterPlane`,

and its Fourier dual is a phase function

`ℝ → ParameterPlane`.

The target is intentionally a function/distributional carrier rather than an
`ℓ²(ℤ)` carrier.  It therefore contains nonzero constant characters.  Using
the intrinsic phase unit of the EEP parameter plane, we prove:

* exact character multiplication on the integral Hat scale orbit;
* an exact linear Fourier transform for every finitely supported input;
* delta-to-character and zero-delta-to-constant laws; and
* exact covariance of marked-scale translation with multiplication by the
  corresponding dual character.

No claim of unitarity, Plancherel, inverse transform, or convergence for
infinite inputs is made.  No complex carrier, Gamma, zeta, Xi, RH statement,
extra postulate, or desired functional equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierDualCarrier

open scoped Classical QuadraticAlgebra
open NativeSpectralParameterPlane

noncomputable section

/-! ## The intrinsic infinite character family -/

/--
Intrinsic EEP phase character of an integral marked hierarchy scale.

The dual parameter is a real phase, but the value remains in the four-real
coordinate EEP parameter plane with its independent Hat coordinate.
-/
def infiniteScaleCharacter
    (phase : ℝ)
    (scale : ℤ) :
    ParameterPlane :=
  mk4
    (Real.cos (phase * (scale : ℝ)))
    0
    (Real.sin (phase * (scale : ℝ)))
    0

@[simp]
theorem infiniteScaleCharacter_zero_scale
    (phase : ℝ) :
    infiniteScaleCharacter phase 0 = 1 := by
  ext <;> simp [infiniteScaleCharacter]

@[simp]
theorem infiniteScaleCharacter_zero_phase
    (scale : ℤ) :
    infiniteScaleCharacter 0 scale = 1 := by
  ext <;> simp [infiniteScaleCharacter]

/-- Integral scale addition is exactly native character multiplication. -/
theorem infiniteScaleCharacter_add
    (phase : ℝ)
    (left right : ℤ) :
    NativeSpectralParameterPlane.fold
        (infiniteScaleCharacter phase left)
        (infiniteScaleCharacter phase right) =
      infiniteScaleCharacter phase (left + right) := by
  rw [infiniteScaleCharacter,
    infiniteScaleCharacter,
    infiniteScaleCharacter,
    fold_mk4_mk4]
  apply ext4
  · simp only [coord00_mk4]
    ring_nf
    rw [← Real.cos_add]
    congr 1
    push_cast
    ring
  · simp
  · simp only [coord10_mk4]
    rw [show
      Real.cos (phase * (left : ℝ)) *
            Real.sin (phase * (right : ℝ)) -
          0 * 0 +
          Real.sin (phase * (left : ℝ)) *
            Real.cos (phase * (right : ℝ)) -
          0 * 0 =
        Real.sin (phase * (left : ℝ)) *
            Real.cos (phase * (right : ℝ)) +
          Real.cos (phase * (left : ℝ)) *
            Real.sin (phase * (right : ℝ)) by ring]
    rw [← Real.sin_add]
    congr 1
    push_cast
    ring
  · simp

/-! ## The algebraic source and dual carriers -/

/-- Finitely supported native coefficients on the integral marked Hat orbit. -/
abbrev FiniteMarkedScaleSource :=
  ℤ →₀ ParameterPlane

/--
Algebraic/distributional Fourier dual carrier.

No square-summability condition is imposed on the phase function.
-/
abbrev InfiniteFourierDualCarrier :=
  ℝ → ParameterPlane

/-- One dual character as an element of the function carrier. -/
def dualCharacter
    (scale : ℤ) :
    InfiniteFourierDualCarrier :=
  fun phase =>
    infiniteScaleCharacter phase scale

/-- A constant dual state, which need not be square-summable on `ℤ`. -/
def constantDualState
    (amplitude : ParameterPlane) :
    InfiniteFourierDualCarrier :=
  fun _ => amplitude

@[simp]
theorem dualCharacter_zero :
    dualCharacter 0 =
      constantDualState 1 := by
  funext phase
  simp [dualCharacter, constantDualState]

/-- The constant unit character is a genuine nonzero dual state. -/
theorem constantDualState_one_ne_zero :
    constantDualState 1 ≠ 0 := by
  intro hzero
  have hat : (1 : ParameterPlane) = 0 := by
    simpa [constantDualState] using
      congrFun hzero 0
  exact one_ne_zero hat

/-- Every integral dual character is nonzero. -/
theorem dualCharacter_ne_zero
    (scale : ℤ) :
    dualCharacter scale ≠ 0 := by
  intro hzero
  have hat : (1 : ParameterPlane) = 0 := by
    simpa [dualCharacter] using
      congrFun hzero 0
  exact one_ne_zero hat

/-! ## Fourier transform of finitely supported marked-scale inputs -/

/-- Evaluation of the native finite-support Fourier transform at one phase. -/
def infiniteFourierAt
    (phase : ℝ) :
    FiniteMarkedScaleSource →ₗ[ParameterPlane]
      ParameterPlane :=
  Finsupp.linearCombination
    ParameterPlane
    (infiniteScaleCharacter phase)

/--
Native infinite Fourier transform on finitely supported marked-scale inputs.

The output is a phase function, not another scale-square-summable state.
-/
def infiniteFourier :
    FiniteMarkedScaleSource →ₗ[ParameterPlane]
      InfiniteFourierDualCarrier where
  toFun source phase :=
    infiniteFourierAt phase source
  map_add' left right := by
    funext phase
    exact
      (infiniteFourierAt phase).map_add
        left right
  map_smul' scalar source := by
    funext phase
    exact
      (infiniteFourierAt phase).map_smul
        scalar source

@[simp]
theorem infiniteFourier_apply
    (source : FiniteMarkedScaleSource)
    (phase : ℝ) :
    infiniteFourier source phase =
      infiniteFourierAt phase source :=
  rfl

/-- Exact linearity over the intrinsic EEP parameter plane. -/
theorem infiniteFourier_add
    (left right : FiniteMarkedScaleSource) :
    infiniteFourier (left + right) =
      infiniteFourier left +
        infiniteFourier right :=
  infiniteFourier.map_add left right

/-- Exact native scalar linearity. -/
theorem infiniteFourier_smul
    (scalar : ParameterPlane)
    (source : FiniteMarkedScaleSource) :
    infiniteFourier (scalar • source) =
      scalar • infiniteFourier source :=
  infiniteFourier.map_smul scalar source

/-- A marked delta transforms into its native dual character. -/
@[simp]
theorem infiniteFourier_single
    (scale : ℤ)
    (amplitude : ParameterPlane) :
    infiniteFourier
        (Finsupp.single scale amplitude) =
      fun phase =>
        NativeSpectralParameterPlane.fold amplitude
          (infiniteScaleCharacter phase scale) := by
  funext phase
  simp [infiniteFourier,
    infiniteFourierAt,
    NativeSpectralParameterPlane.fold]

/-- A unit marked delta transforms exactly into the corresponding character. -/
@[simp]
theorem infiniteFourier_unit_delta
    (scale : ℤ) :
    infiniteFourier
        (Finsupp.single scale 1) =
      dualCharacter scale := by
  rw [infiniteFourier_single]
  funext phase
  simp [dualCharacter,
    NativeSpectralParameterPlane.fold]

/--
The delta at the neutral marked scale transforms into the nonzero constant
unit character.
-/
theorem infiniteFourier_zero_delta_eq_constant :
    infiniteFourier
        (Finsupp.single (0 : ℤ) 1) =
      constantDualState 1 := by
  rw [infiniteFourier_unit_delta,
    dualCharacter_zero]

/-! ## Translation-character covariance -/

/-- Integral translation of a finitely supported marked-scale input. -/
def translateMarkedScale
    (offset : ℤ) :
    FiniteMarkedScaleSource ≃ₗ[ParameterPlane]
      FiniteMarkedScaleSource :=
  Finsupp.domLCongr
    (Equiv.addRight offset)

@[simp]
theorem translateMarkedScale_single
    (offset scale : ℤ)
    (amplitude : ParameterPlane) :
    translateMarkedScale offset
        (Finsupp.single scale amplitude) =
      Finsupp.single
        (scale + offset) amplitude := by
  exact
    Finsupp.equivMapDomain_single
      (Equiv.addRight offset)
      scale amplitude

/--
Translation in marked Hat scale becomes multiplication by the corresponding
native dual character.
-/
theorem infiniteFourier_translate
    (offset : ℤ)
    (source : FiniteMarkedScaleSource) :
    infiniteFourier
        (translateMarkedScale offset source) =
      fun phase =>
        NativeSpectralParameterPlane.fold
          (infiniteScaleCharacter phase offset)
          (infiniteFourier source phase) := by
  induction source using Finsupp.induction with
  | zero =>
      funext phase
      simp [NativeSpectralParameterPlane.fold]
  | @single_add scale amplitude source
      hscale hamplitude ih =>
      funext phase
      rw [
        map_add,
        translateMarkedScale_single,
        infiniteFourier_add,
        infiniteFourier_single,
        ih,
        infiniteFourier_add,
        Pi.add_apply,
        infiniteFourier_single
      ]
      rw [← infiniteScaleCharacter_add]
      simp only [NativeSpectralParameterPlane.fold]
      simp only [Pi.add_apply]
      ring

/-! ## Relation to finite marked Hat-energy inputs -/

/-- Embed one native real Hat-energy coefficient in the phase plane. -/
def embedMarkedEnergy
    (amplitude : Hat.RealEnergySector) :
    ParameterPlane :=
  hatEmbed amplitude.coeff

/-- One finite marked-scale source cell carrying native Hat energy. -/
def markedEnergyDelta
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector) :
    FiniteMarkedScaleSource :=
  Finsupp.single scale
    (embedMarkedEnergy amplitude)

/-- A finite marked Hat-energy delta transforms to its exact dual character. -/
theorem infiniteFourier_markedEnergyDelta
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector) :
    infiniteFourier
        (markedEnergyDelta scale amplitude) =
      fun phase =>
        NativeSpectralParameterPlane.fold
          (embedMarkedEnergy amplitude)
          (infiniteScaleCharacter phase scale) :=
  infiniteFourier_single
    scale (embedMarkedEnergy amplitude)

end

end NativeInfiniteFourierDualCarrier
end AnalyticEEP
end HatHull
end EEPRH
