import EEPRH.AnalyticEEP.NativePoleReservoir
import EEPRH.HatPadic
import Mathlib.Data.Complex.Basic

/-!
# Conservative classical scalar extension of the native EEP plane

The intrinsic construction is never projected down to ordinary complex
coordinates in this module.  Instead, ordinary real and complex scalars are
inserted into a larger Hat quadratic plane

`ℂ[η] / (η² - 3η + 1)`.

Thus the distinguished Hat inflation coordinate, its quadratic relation,
fixed-carrier Fold, and critical reflection remain present after adjoining
classical scalars.  This is the direction required by the native-first
program: classical arithmetic embeds into EEP, rather than EEP being
collapsed to a chart which forgets its Hat coordinate.

This is a conservative scalar-extension theorem.  It does not identify a
classical analytic function with a native EEP Euler object, and it does not
construct a complex-labelled legal hierarchy branch.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open scoped ComplexConjugate QuadraticAlgebra

noncomputable section

/-- Hat quadratic plane after conservatively adjoining complex scalars. -/
abbrev ClassicalScalarEEP :=
  Hat.Coeff ℂ

/-- Ordinary complex arithmetic occupies the scalar line of the EEP plane. -/
def complexScalarEmbedding :
    ℂ →+* ClassicalScalarEEP where
  toFun scalar := Hat.mk scalar 0
  map_zero' := by
    ext <;> simp
  map_one' := by
    ext <;> simp
  map_add' left right := by
    ext <;> simp
  map_mul' left right := by
    rw [Hat.mk_mul_mk]
    ext <;> simp

/-- The conservative complex scalar embedding loses no scalar information. -/
theorem complexScalarEmbedding_injective :
    Function.Injective complexScalarEmbedding := by
  intro left right heq
  exact congrArg QuadraticAlgebra.re heq

@[simp]
theorem complexScalarEmbedding_apply
    (scalar : ℂ) :
    complexScalarEmbedding scalar =
      Hat.mk scalar 0 :=
  rfl

/-- Real scalars first enter `ℂ`, then the larger Hat quadratic plane. -/
def realScalarEmbedding :
    ℝ →+* ClassicalScalarEEP :=
  complexScalarEmbedding.comp
    Complex.ofRealHom

/-- Real scalar extension is likewise injective. -/
theorem realScalarEmbedding_injective :
    Function.Injective realScalarEmbedding :=
  complexScalarEmbedding_injective.comp
    Complex.ofReal_injective

@[simp]
theorem realScalarEmbedding_apply
    (scalar : ℝ) :
    realScalarEmbedding scalar =
      Hat.mk (scalar : ℂ) 0 :=
  rfl

/--
Coordinatewise base extension of the native real EEP parameter plane.
-/
def nativeParameterBaseExtend :
    NativeParameter →+* ClassicalScalarEEP :=
  Hat.coeffMap Complex.ofRealHom

/-- Coordinatewise real-to-complex extension is injective on the full EEP. -/
theorem nativeParameterBaseExtend_injective :
    Function.Injective nativeParameterBaseExtend := by
  intro left right heq
  apply QuadraticAlgebra.ext
  · exact
      Complex.ofReal_injective
        (congrArg QuadraticAlgebra.re heq)
  · exact
      Complex.ofReal_injective
        (congrArg QuadraticAlgebra.im heq)

/-- Scalar-line insertion agrees with full EEP base extension. -/
theorem nativeParameterBaseExtend_scalar
    (scalar : ℝ) :
    nativeParameterBaseExtend (Hat.mk scalar 0) =
      realScalarEmbedding scalar := by
  ext <;> simp [nativeParameterBaseExtend,
    realScalarEmbedding, complexScalarEmbedding,
    Hat.coeffMap]

/-- The Hat inflation coordinate survives classical base extension exactly. -/
@[simp]
theorem nativeParameterBaseExtend_eta :
    nativeParameterBaseExtend
        (Hat.eta : NativeParameter) =
      (Hat.eta : ClassicalScalarEEP) := by
  ext <;> simp [nativeParameterBaseExtend,
    Hat.coeffMap, Hat.eta]

/--
Consequently the defining Hat scale law remains present after classical
scalar extension.
-/
theorem classicalScalarEEP_eta_relation :
    (Hat.eta : ClassicalScalarEEP) *
          Hat.eta -
        3 * Hat.eta + 1 =
      0 :=
  Hat.eta_relation

/-- Fixed-carrier Fold is preserved by the conservative base extension. -/
theorem nativeParameterBaseExtend_fold
    (left right : NativeParameter) :
    nativeParameterBaseExtend (left * right) =
      nativeParameterBaseExtend left *
        nativeParameterBaseExtend right :=
  map_mul nativeParameterBaseExtend left right

/-- Critical reflection is preserved under conservative scalar extension. -/
theorem nativeParameterBaseExtend_reflect
    (parameter : NativeParameter) :
    nativeParameterBaseExtend
        (parameterReflect parameter) =
      1 - nativeParameterBaseExtend parameter := by
  simp [parameterReflect]

/-- The native two-pole Fold is preserved without dropping the Hat channel. -/
theorem nativeParameterBaseExtend_poleReservoirFold
    (parameter : NativeParameter) :
    nativeParameterBaseExtend
        (poleReservoirFold parameter) =
      nativeParameterBaseExtend parameter *
        (nativeParameterBaseExtend parameter - 1) := by
  simp [poleReservoirFold, zeroPoleReservoir,
    onePoleReservoir]

end

end AnalyticEEP
end HatHull
end EEPRH
