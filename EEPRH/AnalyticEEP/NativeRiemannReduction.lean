import EEPRH.AnalyticEEP.NativeClassicalXiGlobalAgreement
import EEPRH.AnalyticEEP.NativeCriticalStripDependency
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary
import EEPRH.AnalyticEEP.NativeXiMellinReservoirBoundary

/-!
# Exact Riemann-hypothesis reduction for the native EEP completed function

The native construction now supplies an everywhere-defined completed
function, exact reflection, holomorphy, a global Hat-scale operator, and a
global comparison with the classical completed function.  This file records
the exact remaining zero-location obligation.

The real one-channel kernel used below is the norm of the native two-channel
value.  Its zeros are therefore exactly the zeros of `nativeXiEEP`; no
projection can discard one phase coordinate.  Exact native reflection gives
the corresponding one-channel reflection law.

Consequently:

* a critical-line law for native `XiEEP` implies Mathlib's exact
  `RiemannHypothesis`;
* forward Hat-scale passivity of every native Xi zero mode implies that
  critical-line law, because reflection supplies the reverse inequality.

The passivity premise is not proved here.  This module is a closed reduction,
not a proof of the Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeRiemannReduction

open NativeSpectralEulerHalfPlane
open NativeCompletedXiEEP
open NativeXiHolomorphy
open NativeClassicalXiGlobalAgreement
open NativeCriticalStripDependency
open NativeXiMellinSelectionBoundary
open NativeXiMellinReservoirBoundary
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-! ## Native zero kernel and critical-line law -/

/-- The exact critical-line obligation for the intrinsic native completed
function. -/
def NativeXiCriticalLineLaw : Prop :=
  ∀ σ τ : ℝ,
    nativeXiEEP σ τ = 0 →
      σ = (1 / 2 : ℝ)

/--
The faithful real one-channel zero kernel.  Taking the norm forgets phase
orientation but does not forget whether the full native value vanishes.
-/
def nativeXiZeroKernel :
    NativeRealKernel :=
  fun point =>
    ‖nativeXiEEP point.1 point.2‖

@[simp]
theorem nativeXiZeroKernel_eq_zero_iff
    (point : SpectralPoint) :
    nativeXiZeroKernel point = 0 ↔
      nativeXiEEP point.1 point.2 = 0 := by
  exact norm_eq_zero

/-- Exact native Xi reflection descends to the faithful norm kernel. -/
theorem nativeXiZeroKernel_reflection :
    OneChannelReflectionLaw nativeXiZeroKernel := by
  intro point
  simpa [nativeXiZeroKernel, criticalReflect,
    NativeSplitMellinContinuation.reflectedSigma] using
    congrArg norm
      (nativeXiEEP_reflection point.1 point.2)

/-- The norm-kernel formulation and the direct native formulation have
exactly the same zero-location content. -/
theorem criticalLineZeroLaw_nativeXiZeroKernel_iff :
    CriticalLineZeroLaw nativeXiZeroKernel ↔
      NativeXiCriticalLineLaw := by
  constructor
  · intro hcritical σ τ hzero
    exact
      hcritical (σ, τ)
        ((nativeXiZeroKernel_eq_zero_iff (σ, τ)).2 hzero)
  · intro hcritical point hzero
    exact
      hcritical point.1 point.2
        ((nativeXiZeroKernel_eq_zero_iff point).1 hzero)

/-! ## Global conservative comparison at the zero set -/

/--
The canonical classical chart of the transported native function has exactly
the original two-coordinate native value.
-/
theorem complexToNativePhase_transportedNativeXi
    (z : ℂ) :
    complexToNativePhase (transportedNativeXi z) =
      nativeXiEEP z.re z.im := by
  unfold transportedNativeXi
  change
    complexToNativePhase
        (euclideanPhaseComplexRingEquiv
          (euclideanXiEEP
            (euclideanPhaseComplexRingEquiv.symm z))) =
      nativeXiEEP z.re z.im
  rw [
    complexToNativePhase_euclideanPhaseComplexRingEquiv,
    euclideanPhaseComplexRingEquiv_symm_apply,
    euclideanToPhase_xiEEP]

/--
A critical-line theorem for native Xi gives the corresponding theorem for
the classical completed function through the globally proved comparison.
-/
theorem eepXi_critical_of_nativeXiCriticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    ∀ z : ℂ,
      EEPRH.Hat.eepXi z = 0 →
        z.re = (1 / 2 : ℝ) := by
  intro z hzero
  apply hcritical z.re z.im
  rw [
    ← complexToNativePhase_transportedNativeXi z,
    transportedNativeXi_eq_eepXi_apply z,
    hzero]
  simp

/--
Closed reduction from the exact native EEP zero-location law to Mathlib's
formal Riemann-hypothesis proposition.
-/
theorem riemannHypothesis_of_nativeXiCriticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    RiemannHypothesis := by
  exact
    EEPRH.Hat.riemannHypothesis_of_eepXi_critical
      (eepXi_critical_of_nativeXiCriticalLine hcritical)

/-! ## The remaining native passivity premise -/

/--
Forward Hat-scale passivity for the faithful native Xi zero kernel.

Reflection is already proved, so this one direction supplies both centered
inequalities in the downstream critical-line theorem.
-/
def NativeXiZeroModePassivity : Prop :=
  ZeroModePassivity nativeXiZeroKernel

/--
Exact native reflection plus zero-mode passivity forces every native Xi zero
onto the centered line.
-/
theorem nativeXiCriticalLine_of_zeroModePassivity
    (hpassive : NativeXiZeroModePassivity) :
    NativeXiCriticalLineLaw := by
  rw [← criticalLineZeroLaw_nativeXiZeroKernel_iff]
  exact
    criticalLineZeroLaw_of_reflection_and_passivity
      nativeXiZeroKernel_reflection hpassive

/--
Conversely, a native critical-line law makes every native Xi zero mode
exactly neutral under the Hat hierarchy multiplier and hence passive.

This direction uses no comparison with the classical function.
-/
theorem zeroModePassivity_of_nativeXiCriticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    NativeXiZeroModePassivity := by
  intro point hzero
  rw [hierarchyMultiplier_le_one_iff]
  exact
    (hcritical point.1 point.2
      ((nativeXiZeroKernel_eq_zero_iff point).1 hzero)).le

/--
For the faithful native Xi zero kernel, the remaining passivity statement is
exactly equivalent to the native critical-line law.

Thus the word “passivity” does not weaken the final mathematical obligation;
it repackages the same zero-location content in Hat-scale language.
-/
theorem nativeXiZeroModePassivity_iff_criticalLine :
    NativeXiZeroModePassivity ↔
      NativeXiCriticalLineLaw := by
  constructor
  · exact nativeXiCriticalLine_of_zeroModePassivity
  · exact zeroModePassivity_of_nativeXiCriticalLine

/--
The concrete paired Mellin-mode selection statement is exactly equivalent to
the earlier scalar zero-mode passivity predicate.

Both are independently proved equivalent to the same native critical-line
law; this theorem introduces no new assumption and constructs no inhabitant.
-/
theorem nativeXiMellinModeSelection_iff_zeroModePassivity :
    NativeXiMellinModeSelection ↔
      NativeXiZeroModePassivity := by
  rw [nativeXiZeroModePassivity_iff_criticalLine]
  exact nativeXiMellinModeSelection_iff_criticalLine

/--
The abstract scalar-reservoir energy ledger is also exactly equivalent to
the earlier zero-mode passivity predicate.

This theorem exposes the logical boundary: a reservoir derived from the
desired norm deficit would merely repackage passivity.
-/
theorem nativeXiMellinScalarReservoirWitness_iff_zeroModePassivity :
    NativeXiMellinScalarReservoirWitness ↔
      NativeXiZeroModePassivity := by
  rw [nativeXiZeroModePassivity_iff_criticalLine]
  exact nativeXiMellinScalarReservoirWitness_iff_criticalLine

/--
The final closed conditional theorem: proving the separately named native
zero-mode passivity property is sufficient for Mathlib's exact RH statement.

No inhabitant of `NativeXiZeroModePassivity` is constructed in this file.
-/
theorem riemannHypothesis_of_nativeXiZeroModePassivity
    (hpassive : NativeXiZeroModePassivity) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_zeroModePassivity hpassive)

/--
Closed conditional theorem from the concrete paired Mellin-mode operator
selection statement to Mathlib's exact RH proposition.

No proof of `NativeXiMellinModeSelection` is supplied.
-/
theorem riemannHypothesis_of_nativeXiMellinModeSelection
    (hselection : NativeXiMellinModeSelection) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (criticalLine_of_nativeXiMellinModeSelection hselection)

/--
Closed conditional theorem from the abstract scalar-reservoir energy ledger
to Mathlib's exact RH proposition.

No proof of `NativeXiMellinScalarReservoirWitness` is supplied.
-/
theorem riemannHypothesis_of_nativeXiMellinScalarReservoirWitness
    (hwitness : NativeXiMellinScalarReservoirWitness) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiMellinModeSelection
    (nativeXiMellinModeSelection_of_scalarReservoirWitness
      hwitness)

end

end NativeRiemannReduction
end AnalyticEEP
end HatHull
end EEPRH
