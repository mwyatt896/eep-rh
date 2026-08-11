import EEPRH.AnalyticEEP.NativeThetaReflection
import EEPRH.AnalyticEEP.NativePositiveRealEulerEEP
import EEPRH.AnalyticEEP.NativeCompletedEulerEEP

/-!
# Native two-channel EEP reflection

The intrinsic Hat hierarchy already has an exact scale-orientation
involution, but the positive PF heat ray has only one damping channel.  The
one-channel rigidity theorem in `NativeThetaReflection` proves that this
single channel cannot satisfy a nontrivial reciprocal-time theta law.

This file constructs the strongest reflection object available without
assuming analytic continuation or a functional equation:

* an EEP-valued two-channel reflection envelope;
* its exact swap-and-chirality involution;
* invariant additive and multiplicative Folds;
* an exact reciprocal-time/chirality law for the paired PF heat kernel; and
* a descent theorem showing that the envelope collapses to one channel
  exactly when the underlying kernel already satisfies the desired
  reflection equation.

The construction therefore retains both native orientations without
manufacturing the missing one-channel identity.  The pole reservoir descends
because its reflection law is already proved.  The completed Euler factor is
still available only on the positive ray, so this module makes no claim of
analytic continuation, a completed functional equation, `Xi`, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeTwoChannelReflection

open scoped QuadraticAlgebra

noncomputable section

open NativeAnalyticEuler

/-! ## EEP-valued reflection channels -/

/-- Two EEP cells retaining both orientations of the native parameter. -/
abbrev ReflectionChannels :=
  AnalyticCarrier × AnalyticCarrier

/--
Exchange the two channels and apply native Hat chirality to each.

This is the algebraic counterpart of reversing the scale orientation.
-/
def reflectChannels
    (channels : ReflectionChannels) :
    ReflectionChannels :=
  (Hat.conj channels.2, Hat.conj channels.1)

/-- Channel reflection is an exact involution. -/
@[simp]
theorem reflectChannels_involutive
    (channels : ReflectionChannels) :
    reflectChannels (reflectChannels channels) =
      channels := by
  ext <;> simp [reflectChannels]

/-- A one-channel EEP cell embedded diagonally in the reflection carrier. -/
def diagonalChannels
    (value : AnalyticCarrier) :
    ReflectionChannels :=
  (value, Hat.conj value)

/-- Diagonal channels are precisely fixed by the native channel involution. -/
@[simp]
theorem reflectChannels_diagonal
    (value : AnalyticCarrier) :
    reflectChannels (diagonalChannels value) =
      diagonalChannels value := by
  ext <;> simp [reflectChannels, diagonalChannels]

/--
Canonical two-channel envelope of any total EEP kernel.

The second channel stores the chirality-conjugate value at the reflected
native parameter.  This definition does not assert that the two values are
equal.
-/
def reflectionEnvelope
    (kernel : NativeParameter → AnalyticCarrier)
    (parameter : NativeParameter) :
    ReflectionChannels :=
  (kernel parameter,
    Hat.conj (kernel (parameterReflect parameter)))

/--
Every envelope has an exact two-channel reflection law.  This theorem uses
only the two native involutions: Hat chirality and `s ↦ 1 - s`.
-/
theorem reflectionEnvelope_reflect
    (kernel : NativeParameter → AnalyticCarrier)
    (parameter : NativeParameter) :
    reflectChannels
        (reflectionEnvelope kernel parameter) =
      reflectionEnvelope kernel
        (parameterReflect parameter) := by
  ext <;>
    simp [reflectChannels, reflectionEnvelope]

/--
The envelope descends to a single channel exactly when the kernel itself
satisfies the one-channel reflection equation at that parameter.

This is the non-circular boundary: pairing the two orientations is automatic;
identifying them is equivalent to proving the functional equation.
-/
theorem reflectionEnvelope_eq_diagonal_iff
    (kernel : NativeParameter → AnalyticCarrier)
    (parameter : NativeParameter) :
    reflectionEnvelope kernel parameter =
        diagonalChannels (kernel parameter) ↔
      kernel (parameterReflect parameter) =
        kernel parameter := by
  constructor
  · intro henvelope
    have hsecond :=
      congrArg Prod.snd henvelope
    change
      Hat.conj
          (kernel (parameterReflect parameter)) =
        Hat.conj (kernel parameter) at hsecond
    have hconj :=
      congrArg Hat.conj hsecond
    simpa using hconj
  · intro hreflect
    simp [reflectionEnvelope, diagonalChannels,
      hreflect]

/-- Additive Fold of the two reflected EEP channels. -/
def reflectionTrace
    (channels : ReflectionChannels) :
    AnalyticCarrier :=
  channels.1 + Hat.conj channels.2

/-- Multiplicative Fold of the two reflected EEP channels. -/
def reflectionProduct
    (channels : ReflectionChannels) :
    AnalyticCarrier :=
  channels.1 * Hat.conj channels.2

/-- The additive two-channel Fold is reflection invariant. -/
@[simp]
theorem reflectionTrace_reflectChannels
    (channels : ReflectionChannels) :
    reflectionTrace (reflectChannels channels) =
      reflectionTrace channels := by
  rcases channels with ⟨left, right⟩
  simp [reflectionTrace, reflectChannels, add_comm]

/-- The multiplicative two-channel Fold is reflection invariant. -/
@[simp]
theorem reflectionProduct_reflectChannels
    (channels : ReflectionChannels) :
    reflectionProduct (reflectChannels channels) =
      reflectionProduct channels := by
  rcases channels with ⟨left, right⟩
  simp [reflectionProduct, reflectChannels, mul_comm]

/-- The envelope trace is the sum of the two native parameter values. -/
theorem reflectionTrace_envelope
    (kernel : NativeParameter → AnalyticCarrier)
    (parameter : NativeParameter) :
    reflectionTrace
        (reflectionEnvelope kernel parameter) =
      kernel parameter +
        kernel (parameterReflect parameter) := by
  simp [reflectionTrace, reflectionEnvelope]

/-- The envelope product is the product of the two native parameter values. -/
theorem reflectionProduct_envelope
    (kernel : NativeParameter → AnalyticCarrier)
    (parameter : NativeParameter) :
    reflectionProduct
        (reflectionEnvelope kernel parameter) =
      kernel parameter *
        kernel (parameterReflect parameter) := by
  simp [reflectionProduct, reflectionEnvelope]

/-! ## The pole reservoir really descends -/

/-- The exact pole reservoir packaged in the two-channel carrier. -/
def poleReflectionEnvelope
    (parameter : NativeParameter) :
    ReflectionChannels :=
  reflectionEnvelope poleReservoirFold parameter

/--
The pole envelope is diagonal because its one-channel reflection theorem was
proved independently in `NativePoleReservoir`.
-/
theorem poleReflectionEnvelope_eq_diagonal
    (parameter : NativeParameter) :
    poleReflectionEnvelope parameter =
      diagonalChannels
        (poleReservoirFold parameter) := by
  rw [poleReflectionEnvelope,
    reflectionEnvelope_eq_diagonal_iff]
  exact poleReservoirFold_reflect parameter

/-! ## Exact paired PF-heat reflection -/

/-- The two native PF heat orientations at reciprocal positive times. -/
abbrev PFReflectionChannels (depth : ℕ) :=
  RefinedCylinderSpace depth ×
    RefinedCylinderSpace depth

/-- Swap the PF channels and apply native refined Hat chirality. -/
def reflectPFChannels
    {depth : ℕ}
    (channels : PFReflectionChannels depth) :
    PFReflectionChannels depth :=
  (refinedReflect channels.2,
    refinedReflect channels.1)

/-- PF channel reflection is an exact involution. -/
@[simp]
theorem reflectPFChannels_involutive
    {depth : ℕ}
    (channels : PFReflectionChannels depth) :
    reflectPFChannels
        (reflectPFChannels channels) =
      channels := by
  ext <;> simp [reflectPFChannels]

/--
Retain both reciprocal-time PF heat channels instead of identifying them.
-/
def pfReflectionEnvelope
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    PFReflectionChannels depth :=
  (nativePFHeatState time state,
    nativePFHeatState time⁻¹ state)

/--
Exact reciprocal-time/chirality law for the paired native PF heat.

Unlike a one-channel theta identity, this theorem is nontrivial on detail
states because the two orientations remain separate.
-/
theorem pfReflectionEnvelope_reflect
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    reflectPFChannels
        (pfReflectionEnvelope time state) =
      pfReflectionEnvelope time⁻¹
        (refinedReflect state) := by
  ext <;>
    simp [reflectPFChannels, pfReflectionEnvelope,
      refinedReflect_nativePFHeatState]

/--
Away from reciprocal time's fixed point, the two PF channels coincide
exactly on the coarse subspace.
-/
theorem pfReflectionEnvelope_channels_eq_iff
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    (state : RefinedCylinderSpace depth) :
    (pfReflectionEnvelope time state).1 =
        (pfReflectionEnvelope time state).2 ↔
      detail state = 0 := by
  simpa [pfReflectionEnvelope] using
    nativePFHeatState_reciprocal_eq_iff
      htime htime_ne_one state

/--
Every nonzero Hat-detail state makes the paired PF channels genuinely
distinct away from `time = 1`.
-/
theorem pfReflectionEnvelope_channels_ne_of_detail
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    {state : RefinedCylinderSpace depth}
    (hdetail : detail state ≠ 0) :
    (pfReflectionEnvelope time state).1 ≠
      (pfReflectionEnvelope time state).2 := by
  intro heq
  exact hdetail
    ((pfReflectionEnvelope_channels_eq_iff
      htime htime_ne_one state).mp heq)

/-- Reflection-invariant Fold of two PF channels. -/
def pfReflectionFold
    {depth : ℕ}
    (channels : PFReflectionChannels depth) :
    RefinedCylinderSpace depth :=
  channels.1 + refinedReflect channels.2

/-- The PF two-channel Fold is invariant under channel reflection. -/
@[simp]
theorem pfReflectionFold_reflectPFChannels
    {depth : ℕ}
    (channels : PFReflectionChannels depth) :
    pfReflectionFold
        (reflectPFChannels channels) =
      pfReflectionFold channels := by
  rcases channels with ⟨left, right⟩
  simp [pfReflectionFold, reflectPFChannels,
    add_comm]

/-- The intrinsic two-channel PF kernel. -/
def nativeTwoChannelPFKernel
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  pfReflectionFold
    (pfReflectionEnvelope time state)

/--
Exact self-duality of the two-channel PF kernel under reciprocal time and
Hat chirality.
-/
theorem nativeTwoChannelPFKernel_reciprocal_reflect
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    nativeTwoChannelPFKernel time⁻¹
        (refinedReflect state) =
      nativeTwoChannelPFKernel time state := by
  calc
    pfReflectionFold
        (pfReflectionEnvelope time⁻¹
          (refinedReflect state)) =
      pfReflectionFold
        (reflectPFChannels
          (pfReflectionEnvelope time state)) := by
        rw [pfReflectionEnvelope_reflect]
    _ =
      pfReflectionFold
        (pfReflectionEnvelope time state) :=
      pfReflectionFold_reflectPFChannels _

/--
Final sharp boundary theorem.

The paired kernel has an exact reflection law on every state.  Its two raw
channels can be identified away from `time = 1` if and only if the Hat detail
vanishes.  Thus a nontrivial one-channel theta law requires genuinely new
self-dual analytic data; it cannot be obtained by forgetting one channel of
the current PF heat.
-/
theorem twoChannel_exact_oneChannel_iff_coarse
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    (state : RefinedCylinderSpace depth) :
    nativeTwoChannelPFKernel time⁻¹
        (refinedReflect state) =
        nativeTwoChannelPFKernel time state ∧
      ((pfReflectionEnvelope time state).1 =
          (pfReflectionEnvelope time state).2 ↔
        state = coarseProjection state) := by
  constructor
  · exact
      nativeTwoChannelPFKernel_reciprocal_reflect
        time state
  · rw [pfReflectionEnvelope_channels_eq_iff
      htime htime_ne_one]
    exact detail_eq_zero_iff_eq_coarseProjection state

end

end NativeTwoChannelReflection
end AnalyticEEP
end HatHull
end EEPRH
