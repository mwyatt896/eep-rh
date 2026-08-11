import EEPRH.AnalyticEEP.NativeXiMellinEnergy
import EEPRH.AnalyticEEP.NativeSpectralHatMarkedCompression

/-!
# Native Xi--Mellin modes on the marked Hat halfspace

The original concrete Xi--Mellin mode is evaluated on `xiOperatorTestState`,
whose only nonzero coefficient is supported on the stationary all-`H`
hierarchy.  The stationary hierarchy is disjoint from the integral marked
Hat orbit, so orthogonal compression onto the marked nonnegative halfspace
annihilates that mode.

This file replaces only the test state, not the arithmetic coefficient.  The
new test state is the marked-Hat embedding of the one-sided depth-zero delta.
Native phase multiplication preserves the paired marked halfspace exactly.
Consequently the paired Mellin transfer evaluated on this test state:

* has an explicit one-sided theta-channel representative;
* lies in the genuine paired marked-Hat carrier;
* is zero exactly when the paired Mellin coefficient is zero; and
* is therefore nonzero at every native Xi zero.

No arithmetic selection theorem is added.  In particular, these results do
not prove that native Xi zeros obey a contractive one-sided scale law.  They
show that the already-constructed nonzero Mellin coefficient has a faithful
legal marked-Hat realization; selecting its scale evolution remains the
arithmetic, RH-strength boundary.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinMarkedMode

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeSplitMellinContinuation
open NativeCompletedXiEEP
open NativeXiHatOperator
open NativeHatThetaChannelHilbert
open NativeHatThetaMarkedHalfspace
open NativeHatThetaMarkedCompression
open NativeSpectralHatMarkedCompression
open NativeXiMellinEnergy

noncomputable section

/-! ## The stationary test state is outside the marked orbit -/

/-- The stationary all-`H` hierarchy is not any finite marked hierarchy. -/
theorem stationaryH_ne_markedScaleHierarchy
    (scale : ℤ) :
    TwoSidedHierarchy.stationaryH ≠
      markedScaleHierarchy scale := by
  intro heq
  have hstep :=
    congrFun
      (congrArg TwoSidedHierarchy.step heq)
      scale
  have hmarked :
      stationaryHStep = markedHStep := by
    simpa [TwoSidedHierarchy.stationaryH,
      markedScaleHierarchy, markedScaleStep] using hstep
  have hslot :=
    congrArg
      (fun step : HierarchyStep => step.2.1)
      hmarked
  change (0 : ℕ) = 1 at hslot
  omega

/--
A singleton on the stationary hierarchy is orthogonal to the entire
nonnegative marked halfspace.
-/
theorem stationaryHSingle_orthogonal_markedHalfspace
    (coefficient : Hat.RealEnergySector)
    (state : HatThetaChannelHilbert) :
    inner ℝ
        (lp.single 2
          TwoSidedHierarchy.stationaryH
          coefficient)
        (markedHalfspaceEmbedding state) =
      0 := by
  let stationary :
      TwoSidedScaleHilbert :=
    lp.single 2
      TwoSidedHierarchy.stationaryH
      coefficient
  have hsum :=
    orthogonal_nonnegativeMarkedChannel
      |>.hasSum_linearIsometry state
  have hinner :=
    hsum.mapL (innerSL ℝ stationary)
  have hinner_eq :
      (∑' depth : ℕ,
        inner ℝ stationary
          (nonnegativeMarkedChannel depth
            (state depth))) =
        inner ℝ stationary
          (markedHalfspaceEmbedding state) := by
    change
      (∑' depth : ℕ,
        inner ℝ stationary
          (nonnegativeMarkedChannel depth
            (state depth))) =
        inner ℝ stationary
          (orthogonal_nonnegativeMarkedChannel.linearIsometry
            state)
    simpa only [innerSL_apply_apply] using
      hinner.tsum_eq
  rw [← hinner_eq]
  have hterm :
      ∀ depth : ℕ,
        inner ℝ stationary
            (nonnegativeMarkedChannel depth
              (state depth)) =
          0 := by
    intro depth
    change
      inner ℝ
          (lp.single
            (E := fun _ : TwoSidedHierarchy =>
              Hat.RealEnergySector)
            2
            TwoSidedHierarchy.stationaryH
            coefficient)
          (lp.single
            (E := fun _ : TwoSidedHierarchy =>
              Hat.RealEnergySector)
            2
            (markedScaleHierarchy (depth : ℤ))
            (state depth • markedChannelUnit)) =
        0
    rw [lp.inner_single_left]
    rw [lp.single_apply_ne
      (E := fun _ : TwoSidedHierarchy =>
        Hat.RealEnergySector)
      2
      (markedScaleHierarchy (depth : ℤ))
      (state depth • markedChannelUnit)
      (stationaryH_ne_markedScaleHierarchy
        (depth : ℤ))]
    simp
  simp only [hterm, tsum_zero]

/-- Marked-halfspace compression kills every stationary-hierarchy singleton. -/
@[simp]
theorem markedHalfspaceCompression_stationaryHSingle
    (coefficient : Hat.RealEnergySector) :
    markedHalfspaceCompression
        (lp.single 2
          TwoSidedHierarchy.stationaryH
          coefficient) =
      0 := by
  apply ext_inner_right ℝ
  intro state
  change
    inner ℝ
        (ContinuousLinearMap.adjoint
          markedHalfspaceEmbedding.toContinuousLinearMap
          (lp.single 2
            TwoSidedHierarchy.stationaryH
            coefficient))
        state =
      inner ℝ 0 state
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa [markedHalfspaceCompression] using
    stationaryHSingle_orthogonal_markedHalfspace
      coefficient state

/--
The original stationary-supported paired Mellin mode has zero marked
compression.  Its nonzero coefficient is real, but it occupies a hierarchy
coordinate outside the marked orbit.
-/
theorem spectralMarkedHalfspaceCompression_pairedMellinHatMode
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (pairedMellinHatMode σ τ) =
      0 := by
  rw [spectralMarkedHalfspaceCompression_apply]
  apply spectralTheta_ext <;>
    simp [pairedMellinHatMode,
      pairedMellinHatTransfer,
      spectralHatAction,
      xiOperatorTestState]

/-! ## Native phase multiplication on paired theta channels -/

/-- Native phase multiplication written directly on paired theta channels. -/
def spectralThetaAction
    (value : PhaseScalar)
    (state : SpectralThetaChannelHilbert) :
    SpectralThetaChannelHilbert :=
  spectralThetaMk
    (phaseRe value • spectralThetaRe state -
      phaseIm value • spectralThetaIm state)
    (phaseIm value • spectralThetaRe state +
      phaseRe value • spectralThetaIm state)

/--
Native phase multiplication preserves the paired marked-Hat halfspace and
agrees there with the theta-channel action.
-/
theorem spectralHatMultiplication_marked_embedding
    (value : PhaseScalar)
    (state : SpectralThetaChannelHilbert) :
    spectralHatMultiplicationOperator value
        (spectralMarkedHalfspaceEmbedding state) =
      spectralMarkedHalfspaceEmbedding
        (spectralThetaAction value state) := by
  apply spectralHat_ext <;>
    simp [spectralThetaAction, spectralHatAction]

/-- The paired marked-Hat halfspace inside the full spectral carrier. -/
def spectralMarkedThetaHalfspace :
    Submodule ℝ SpectralHatHilbert :=
  LinearMap.range
    spectralMarkedHalfspaceEmbedding.toLinearMap

/-- Every native phase transfer preserves the paired marked-Hat halfspace. -/
theorem spectralHatMultiplication_mem_markedThetaHalfspace
    (value : PhaseScalar)
    {state : SpectralHatHilbert}
    (hstate : state ∈ spectralMarkedThetaHalfspace) :
    spectralHatMultiplicationOperator value state ∈
      spectralMarkedThetaHalfspace := by
  rcases hstate with ⟨source, rfl⟩
  exact
    ⟨spectralThetaAction value source,
      (spectralHatMultiplication_marked_embedding
        value source).symm⟩

/-! ## A faithful marked Xi--Mellin test mode -/

/--
The paired Mellin transfer written natively on the one-sided marked theta
carrier.
-/
def markedPairedMellinThetaTransfer
    (σ τ : ℝ)
    (state : SpectralThetaChannelHilbert) :
    SpectralThetaChannelHilbert :=
  spectralThetaAction
    (pairedMellinIntegral σ τ) state

/--
The full paired Mellin Hat transfer and its marked theta realization are
exactly intertwined by the marked embedding.
-/
theorem pairedMellinHatTransfer_marked_embedding
    (σ τ : ℝ)
    (state : SpectralThetaChannelHilbert) :
    pairedMellinHatTransfer σ τ
        (spectralMarkedHalfspaceEmbedding state) =
      spectralMarkedHalfspaceEmbedding
        (markedPairedMellinThetaTransfer
          σ τ state) := by
  exact
    spectralHatMultiplication_marked_embedding
      (pairedMellinIntegral σ τ) state

/-- The paired Mellin Hat transfer preserves the marked spectral carrier. -/
theorem pairedMellinHatTransfer_mem_markedThetaHalfspace
    (σ τ : ℝ)
    {state : SpectralHatHilbert}
    (hstate : state ∈ spectralMarkedThetaHalfspace) :
    pairedMellinHatTransfer σ τ state ∈
      spectralMarkedThetaHalfspace := by
  exact
    spectralHatMultiplication_mem_markedThetaHalfspace
      (pairedMellinIntegral σ τ) hstate

/-- Depth-zero delta on the one-sided scalar theta channel. -/
def markedThetaDeltaZero :
    HatThetaChannelHilbert :=
  lp.single 2 0 (1 : ℝ)

/-- Paired theta test state with depth-zero support in its real channel. -/
def markedXiOperatorThetaTestState :
    SpectralThetaChannelHilbert :=
  spectralThetaMk markedThetaDeltaZero 0

/--
The genuine marked-Hat Xi test state: the depth-zero theta delta embedded at
marked hierarchy scale zero.
-/
def markedXiOperatorTestState :
    SpectralHatHilbert :=
  spectralMarkedHalfspaceEmbedding
    markedXiOperatorThetaTestState

/-- The marked theta test state is nonzero. -/
theorem markedXiOperatorThetaTestState_ne_zero :
    markedXiOperatorThetaTestState ≠ 0 := by
  intro hzero
  have hreal :=
    congrArg spectralThetaRe hzero
  have hcoordinate :=
    congrArg
      (fun state : HatThetaChannelHilbert =>
        state 0)
      hreal
  simp [markedXiOperatorThetaTestState,
    markedThetaDeltaZero] at hcoordinate

/-- The embedded marked-Hat test state is nonzero. -/
theorem markedXiOperatorTestState_ne_zero :
    markedXiOperatorTestState ≠ 0 := by
  intro hzero
  apply markedXiOperatorThetaTestState_ne_zero
  apply spectralMarkedHalfspaceEmbedding.injective
  have heq :
      spectralMarkedHalfspaceEmbedding
          markedXiOperatorThetaTestState =
        spectralMarkedHalfspaceEmbedding 0 := by
    rw [map_zero]
    exact hzero
  exact heq

/--
The paired Mellin transfer evaluated on the genuine marked-Hat test state.
-/
def markedPairedMellinHatMode
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  pairedMellinHatTransfer σ τ
    markedXiOperatorTestState

/-- Explicit theta-channel representative of the marked paired Mellin mode. -/
def markedPairedMellinThetaMode
    (σ τ : ℝ) :
    SpectralThetaChannelHilbert :=
  markedPairedMellinThetaTransfer σ τ
    markedXiOperatorThetaTestState

/-- The marked paired Mellin mode is exactly an embedded theta state. -/
theorem markedPairedMellinHatMode_eq_embedding
    (σ τ : ℝ) :
    markedPairedMellinHatMode σ τ =
      spectralMarkedHalfspaceEmbedding
        (markedPairedMellinThetaMode σ τ) := by
  exact
    pairedMellinHatTransfer_marked_embedding
      σ τ
      markedXiOperatorThetaTestState

/-- Compression recovers the explicit one-sided marked Mellin mode exactly. -/
@[simp]
theorem spectralMarkedHalfspaceCompression_markedPairedMellinHatMode
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (markedPairedMellinHatMode σ τ) =
      markedPairedMellinThetaMode σ τ := by
  rw [markedPairedMellinHatMode_eq_embedding,
    spectralMarkedHalfspaceCompression_embedding]

/-- The marked paired Mellin mode belongs to the genuine marked carrier. -/
theorem markedPairedMellinHatMode_mem
    (σ τ : ℝ) :
    markedPairedMellinHatMode σ τ ∈
      spectralMarkedThetaHalfspace := by
  exact
    ⟨markedPairedMellinThetaMode σ τ,
      (markedPairedMellinHatMode_eq_embedding
        σ τ).symm⟩

/--
The marked test state faithfully detects whether a native phase coefficient
is zero.
-/
theorem spectralHatMultiplication_markedTest_eq_zero_iff
    (value : PhaseScalar) :
    spectralHatMultiplicationOperator value
        markedXiOperatorTestState = 0 ↔
      value = 0 := by
  constructor
  · intro hzero
    have htheta :
        spectralThetaAction value
            markedXiOperatorThetaTestState =
          0 := by
      apply spectralMarkedHalfspaceEmbedding.injective
      rw [map_zero,
        ← spectralHatMultiplication_marked_embedding]
      exact hzero
    have hreal :=
      congrArg spectralThetaRe htheta
    have himag :=
      congrArg spectralThetaIm htheta
    have hre : phaseRe value = 0 := by
      have hcoordinate :=
        congrArg
          (fun state : HatThetaChannelHilbert =>
            state 0)
          hreal
      simpa [markedXiOperatorTestState,
        markedXiOperatorThetaTestState,
        markedThetaDeltaZero,
        spectralThetaAction] using hcoordinate
    have him : phaseIm value = 0 := by
      have hcoordinate :=
        congrArg
          (fun state : HatThetaChannelHilbert =>
            state 0)
          himag
      simpa [markedXiOperatorTestState,
        markedXiOperatorThetaTestState,
        markedThetaDeltaZero,
        spectralThetaAction] using hcoordinate
    rw [eq_phaseMk_coordinates value, hre, him]
    exact phaseMk_zero
  · intro hvalue
    rw [hvalue, spectralHatMultiplicationOperator_zero]
    simp

/-- The marked paired Mellin mode is faithful to its Mellin coefficient. -/
theorem markedPairedMellinHatMode_eq_zero_iff
    (σ τ : ℝ) :
    markedPairedMellinHatMode σ τ = 0 ↔
      pairedMellinIntegral σ τ = 0 := by
  exact
    spectralHatMultiplication_markedTest_eq_zero_iff
      (pairedMellinIntegral σ τ)

/--
At every native Xi zero, the genuine marked-Hat paired Mellin mode is
nonzero.
-/
theorem markedPairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    markedPairedMellinHatMode σ τ ≠ 0 := by
  rw [ne_eq, markedPairedMellinHatMode_eq_zero_iff]
  exact
    pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero
      hXi

end

end NativeXiMellinMarkedMode
end AnalyticEEP
end HatHull
end EEPRH
