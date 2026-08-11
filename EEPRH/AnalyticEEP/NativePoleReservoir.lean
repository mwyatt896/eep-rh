import EEPRH.HatIntrinsicPositivity

/-!
# Native EEP pole reservoirs

The completed Euler object requires two distinguished boundary channels at
the intrinsic parameter values `0` and `1`.  This module constructs them
inside the real quadratic Hat parameter plane itself.

Reflection is the native affine involution `s ↦ 1 - s`.  It exchanges the
two signed reservoirs and leaves their Fold product invariant.  No complex
coordinate, Gamma function, zeta function, or Xi function is used.

This completes the algebraic pole-cancellation component only.  It does not
construct `ZetaEEP` or `XiEEP`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable section

/-- Native real quadratic EEP parameter plane. -/
abbrev NativeParameter :=
  Hat.Coeff ℝ

/-- Critical reflection entirely inside the EEP parameter plane. -/
def parameterReflect
    (parameter : NativeParameter) :
    NativeParameter :=
  1 - parameter

@[simp]
theorem parameterReflect_zero :
    parameterReflect 0 = 1 := by
  simp [parameterReflect]

@[simp]
theorem parameterReflect_one :
    parameterReflect 1 = 0 := by
  simp [parameterReflect]

@[simp]
theorem parameterReflect_involutive
    (parameter : NativeParameter) :
    parameterReflect
        (parameterReflect parameter) =
      parameter := by
  simp [parameterReflect]

/-- Reservoir vanishing at the intrinsic parameter origin. -/
def zeroPoleReservoir
    (parameter : NativeParameter) :
    NativeParameter :=
  parameter

/-- Reservoir vanishing at the intrinsic parameter unit. -/
def onePoleReservoir
    (parameter : NativeParameter) :
    NativeParameter :=
  parameter - 1

@[simp]
theorem zeroPoleReservoir_zero :
    zeroPoleReservoir 0 = 0 :=
  rfl

@[simp]
theorem onePoleReservoir_one :
    onePoleReservoir 1 = 0 := by
  simp [onePoleReservoir]

/-- Reflection exchanges the zero reservoir with the negative one reservoir. -/
theorem zeroPoleReservoir_reflect
    (parameter : NativeParameter) :
    zeroPoleReservoir
        (parameterReflect parameter) =
      -onePoleReservoir parameter := by
  simp [zeroPoleReservoir, onePoleReservoir,
    parameterReflect]

/-- Reflection exchanges the one reservoir with the negative zero reservoir. -/
theorem onePoleReservoir_reflect
    (parameter : NativeParameter) :
    onePoleReservoir
        (parameterReflect parameter) =
      -zeroPoleReservoir parameter := by
  simp [zeroPoleReservoir, onePoleReservoir,
    parameterReflect]

/--
Native fixed-carrier Fold of the two pole reservoirs.  This is the intrinsic
quadratic pole-cancellation factor.
-/
def poleReservoirFold
    (parameter : NativeParameter) :
    NativeParameter :=
  zeroPoleReservoir parameter *
    onePoleReservoir parameter

@[simp]
theorem poleReservoirFold_zero :
    poleReservoirFold 0 = 0 := by
  simp [poleReservoirFold]

@[simp]
theorem poleReservoirFold_one :
    poleReservoirFold 1 = 0 := by
  simp [poleReservoirFold]

/-- The two-reservoir Fold is invariant under native critical reflection. -/
theorem poleReservoirFold_reflect
    (parameter : NativeParameter) :
    poleReservoirFold
        (parameterReflect parameter) =
      poleReservoirFold parameter := by
  rw [poleReservoirFold, poleReservoirFold,
    zeroPoleReservoir_reflect,
    onePoleReservoir_reflect]
  ring

/-- The pole Fold vanishes at both distinguished reservoir boundaries. -/
theorem poleReservoirFold_eq_zero_at_boundary
    (parameter : NativeParameter)
    (hboundary : parameter = 0 ∨ parameter = 1) :
    poleReservoirFold parameter = 0 := by
  rcases hboundary with rfl | rfl
  · exact poleReservoirFold_zero
  · exact poleReservoirFold_one

end

end AnalyticEEP
end HatHull
end EEPRH
