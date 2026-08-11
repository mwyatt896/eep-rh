import EEPRH.AnalyticEEP.NativePoissonThetaBridge
import EEPRH.AnalyticEEP.NativeTwoChannelReflectionEEP

/-!
# The exact native one-channel reflection boundary

This module records the strongest one-channel reflection statements supplied
by the current EEP-native data and separates them from the automatic
two-channel envelope.

There are three exact positive results.

* The infinite marked Hat hierarchy kernel is carried to the kernel with
  opposite integral center by native scale reflection.  Its center-zero
  member is therefore a genuine fixed one-channel state.
* The finite native Poisson family obeys a one-channel *covariance* law:
  reciprocal time is normalized native Fourier, not bare equality.
* For the existing PF heat, bare reciprocal-time equality away from the
  fixed time occurs exactly on the coarse Hat subspace.

The final section proves, inside the actual EEP coefficient carrier, that the
automatic two-channel swap law does not imply a one-channel functional
equation.  The identity EEP kernel is a concrete countermodel: its envelope
has the exact two-channel law at every parameter, while the values at `0` and
`1` are distinct.

No complex carrier, Gamma, zeta, Xi, RH statement, or desired functional
equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeOneChannelReflectionBoundary

open NativePoissonThetaBridge
open NativeTwoChannelReflection
open NativeAnalyticEuler

noncomputable section

/-! ## The strongest exact one-channel laws already available -/

/--
Exact one-channel scale reflection of the convergent infinite Hat kernel.

The reflected series is independently defined by reversing every integral
scale marker.  It equals the same kernel family at the opposite center.
-/
theorem hierarchyKernel_oneChannel_reflection
    (center : ℤ) :
    reflectedNativeSelfDualKernel center =
      nativeSelfDualKernel (-center) :=
  reflectedNativeSelfDualKernel_eq center

/--
The central infinite Hat kernel is a genuine one-channel fixed point of
native scale reflection.
-/
theorem hierarchyKernel_oneChannel_fixed :
    reflectedNativeSelfDualKernel 0 =
      nativeSelfDualKernel 0 :=
  nativeSelfDualKernel_zero_reflection

/--
The finite native Poisson kernel has an exact operated one-channel
reflection: reciprocal time is normalized native Fourier.

This is stronger than a two-copy bookkeeping identity, but deliberately
weaker than bare equality of the values at reciprocal times.
-/
theorem finitePoisson_oneChannel_covariance
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    {time : ℝ}
    (htime : 0 < time) :
    finitePoissonThetaKernel hcycle time⁻¹ =
      normalizedFourier hcycle
        (finitePoissonThetaKernel hcycle time) :=
  finitePoissonThetaKernel_reciprocal
    hcycle htime

/--
At reciprocal time's fixed point, the finite one-channel state itself is
fixed by normalized native Fourier.
-/
theorem finitePoisson_oneChannel_center_fixed
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    normalizedFourier hcycle
        (finitePoissonThetaKernel hcycle 1) =
      finitePoissonThetaKernel hcycle 1 :=
  finitePoissonThetaKernel_one_fixed hcycle

/--
Sharp boundary for bare one-channel reciprocal equality of the current PF
heat: away from `time = 1`, it holds exactly when all Hat detail vanishes.
-/
theorem pfHeat_bare_oneChannel_iff_coarse
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    (state : RefinedCylinderSpace depth) :
    nativePFHeatState time state =
        nativePFHeatState time⁻¹ state ↔
      state = coarseProjection state :=
  nativePFHeatState_reciprocal_eq_iff_coarse
    htime htime_ne_one state

/-! ## Exact descent criterion from two channels to one -/

/-- A bare one-channel critical-reflection law on the native EEP plane. -/
def OneChannelReflectionLaw
    (kernel : NativeParameter → AnalyticCarrier) :
    Prop :=
  ∀ parameter,
    kernel (parameterReflect parameter) =
      kernel parameter

/--
A kernel has a global one-channel reflection law exactly when every
automatic two-channel envelope descends to the diagonal.
-/
theorem oneChannelReflectionLaw_iff_all_envelopes_diagonal
    (kernel : NativeParameter → AnalyticCarrier) :
    OneChannelReflectionLaw kernel ↔
      ∀ parameter,
        reflectionEnvelope kernel parameter =
          diagonalChannels (kernel parameter) := by
  constructor
  · intro hlaw parameter
    exact
      (reflectionEnvelope_eq_diagonal_iff
        kernel parameter).2
        (hlaw parameter)
  · intro hdiagonal parameter
    exact
      (reflectionEnvelope_eq_diagonal_iff
        kernel parameter).1
        (hdiagonal parameter)

/-! ## A concrete EEP countermodel -/

/--
The identity kernel on the native EEP coefficient plane.

Its values are fully native Hat coefficients; no external scalar carrier is
introduced.
-/
def identityEEPReflectionKernel
    (parameter : NativeParameter) :
    AnalyticCarrier :=
  parameter

/--
Like every kernel, the identity EEP kernel has the exact automatic
two-channel swap law.
-/
theorem identityKernel_twoChannel_reflection
    (parameter : NativeParameter) :
    reflectChannels
        (reflectionEnvelope
          identityEEPReflectionKernel parameter) =
      reflectionEnvelope
        identityEEPReflectionKernel
        (parameterReflect parameter) :=
  reflectionEnvelope_reflect
    identityEEPReflectionKernel parameter

/-- The identity EEP kernel does not identify the reflected endpoints. -/
theorem identityKernel_endpoints_distinct :
    identityEEPReflectionKernel
        (parameterReflect 0) ≠
      identityEEPReflectionKernel 0 := by
  simp [identityEEPReflectionKernel]

/-- Consequently the identity EEP kernel has no one-channel reflection law. -/
theorem identityKernel_not_oneChannel :
    ¬ OneChannelReflectionLaw
        identityEEPReflectionKernel := by
  intro hlaw
  exact identityKernel_endpoints_distinct (hlaw 0)

/--
Machine-checked logical separation.

There exists an EEP-native kernel whose two-channel envelope is exactly
self-dual at every parameter but which has no one-channel functional
equation.  Hence two-channel self-duality alone cannot prove one-channel
reflection.
-/
theorem twoChannel_selfDuality_does_not_force_oneChannel :
    ∃ kernel : NativeParameter → AnalyticCarrier,
      (∀ parameter,
        reflectChannels
            (reflectionEnvelope kernel parameter) =
          reflectionEnvelope kernel
            (parameterReflect parameter)) ∧
      ¬ OneChannelReflectionLaw kernel := by
  refine
    ⟨identityEEPReflectionKernel, ?_,
      identityKernel_not_oneChannel⟩
  intro parameter
  exact identityKernel_twoChannel_reflection parameter

/--
Equivalent diagonal form of the same countermodel: at the endpoint `0`, the
automatic envelope does not collapse to one channel.
-/
theorem identityKernel_envelope_not_diagonal_at_zero :
    reflectionEnvelope
        identityEEPReflectionKernel 0 ≠
      diagonalChannels
        (identityEEPReflectionKernel 0) := by
  intro hdiagonal
  have hreflect :=
    (reflectionEnvelope_eq_diagonal_iff
      identityEEPReflectionKernel 0).1 hdiagonal
  exact identityKernel_endpoints_distinct hreflect

end

end NativeOneChannelReflectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
