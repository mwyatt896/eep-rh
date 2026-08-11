import EEPRH.AnalyticEEP.NativeAnalyticEEPPoint
import EEPRH.AnalyticEEP.NativeXiMellinMultiscaleBoundaryLedger
import EEPRH.AnalyticEEP.NativeXiMellinReservoirBoundary
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Forward EEP admission and reflection for the intrinsic analytic EEP point

`NativeAnalyticEEPPoint` makes the Euler current the unique source of its Xi
coordinate, legal hierarchy, Mellin mode, and scale-covariant transfer.  This
file states the remaining norm theorem entirely in that source language and
proves its exact logical strength.

There are two different boundaries in the current development:

1. the **Euler outer boundary**, which is the current-derived completed Xi
   coordinate and vanishes at an Xi zero; and
2. the **compression boundary**, which is the depth-zero component lost by a
   one-sided scale shift and is provably nonzero at an Xi zero.

The second boundary is a valid, independently constructed detail channel,
but it cannot be substituted for the first.  The theorem below makes this
type distinction machine-checkable.

The paper-facing closing proposition is the direct forward-admission law for
this one-source current.  Reflection supplies the reverse inequality, so no
auxiliary scalar energy witness is needed.  The older detail-ledger interface
is retained below only as an equivalent compatibility layer for earlier
modules.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeAnalyticEEPBoundaryFirewall

open scoped Classical RealInnerProductSpace
open NativeAnalyticEEP.NativeAnalyticEEPPoint
open NativeEulerLegalHierarchyState
open NativeCompletedXiEEP
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeXiMellinReservoirBoundary
open NativeXiMellinMultiscaleBoundaryLedger
open NativeRiemannReduction

noncomputable section

/-! ## Forward EEP admission, stated on the one-source carrier -/

/--
At every zero of the current-derived outer boundary, the current-derived
Mellin mode is forward contractive under the parameter-sensitive Hat scale
transport.
-/
def CurrentDerivedMellinSelection : Prop :=
  ∀ σ τ : ℝ,
    (point σ τ).outerBoundary = 0 →
      ‖spectralForwardHierarchyTransfer (σ, τ)
          (point σ τ).mellinMode‖ ≤
        ‖(point σ τ).mellinMode‖

/--
The paper-facing name for the one-sided EEP law.  At every completed-Xi zero,
the selected global EEP current is admitted by the forward Hat hierarchy.
Reflection applies the same law to the reflected zero and supplies equality.
-/
def EEPForwardAdmission : Prop :=
  CurrentDerivedMellinSelection

/-- The direct admission name is definitionally the current-derived law. -/
theorem eepForwardAdmission_iff_currentDerived :
    EEPForwardAdmission ↔ CurrentDerivedMellinSelection := by
  rfl

/-- The source-level selection statement is exactly the previous one. -/
theorem currentDerivedMellinSelection_iff_native :
    CurrentDerivedMellinSelection ↔
      NativeXiMellinModeSelection := by
  rfl

/--
Thus the remaining source-level norm theorem has exactly the native
critical-line content; the refactor neither assumes nor weakens it.
-/
theorem currentDerivedMellinSelection_iff_criticalLine :
    CurrentDerivedMellinSelection ↔
      NativeXiCriticalLineLaw := by
  rw [currentDerivedMellinSelection_iff_native]
  exact nativeXiMellinModeSelection_iff_criticalLine

/--
Forward EEP admission plus the already-proved reflection law is exactly the
native critical-line statement.
-/
theorem eepForwardAdmission_iff_criticalLine :
    EEPForwardAdmission ↔ NativeXiCriticalLineLaw := by
  rw [eepForwardAdmission_iff_currentDerived]
  exact currentDerivedMellinSelection_iff_criticalLine

/-- A proof of the source-level selection theorem yields Mathlib's RH. -/
theorem riemannHypothesis_of_currentDerivedMellinSelection
    (hselection : CurrentDerivedMellinSelection) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_nativeXiMellinModeSelection
    ((currentDerivedMellinSelection_iff_native).1 hselection)

/-- The paper's direct admission-reflection implication to Mathlib RH. -/
theorem riemannHypothesis_of_eepForwardAdmission
    (hadmission : EEPForwardAdmission) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_currentDerivedMellinSelection hadmission

/-! ## Deprecated equivalent detail-ledger interface -/

/--
An abstract scalar detail channel completing the current's forward energy
ledger.  This is a theorem target, not a constructed native channel.
-/
def CurrentDerivedScalarDetailLedger : Prop :=
  ∀ σ τ : ℝ,
    (point σ τ).outerBoundary = 0 →
      ∃ detail : ℝ,
        0 ≤ detail ∧
          ‖spectralForwardHierarchyTransfer (σ, τ)
              (point σ τ).mellinMode‖ ^ 2 +
              detail ^ 2 =
            ‖(point σ τ).mellinMode‖ ^ 2

/-- The abstract current detail ledger is exactly the old reservoir target. -/
theorem currentDerivedScalarDetailLedger_iff_native :
    CurrentDerivedScalarDetailLedger ↔
      NativeXiMellinScalarReservoirWitness := by
  rfl

/--
No-circularity firewall: merely postulating a lossless detail coordinate is
exactly equivalent to the missing selection inequality.
-/
theorem currentDerivedScalarDetailLedger_iff_selection :
    CurrentDerivedScalarDetailLedger ↔
      CurrentDerivedMellinSelection := by
  rw [currentDerivedScalarDetailLedger_iff_native,
    currentDerivedMellinSelection_iff_native]
  exact nativeXiMellinScalarReservoirWitness_iff_selection

/-- The same abstract ledger has exactly the native critical-line content. -/
theorem currentDerivedScalarDetailLedger_iff_criticalLine :
    CurrentDerivedScalarDetailLedger ↔
      NativeXiCriticalLineLaw := by
  rw [currentDerivedScalarDetailLedger_iff_selection]
  exact currentDerivedMellinSelection_iff_criticalLine

/-! ## The compression boundary is not the Euler outer boundary -/

/--
At any current-derived outer zero, the independently constructed one-sided
compression boundary remains nonzero.  It is therefore a different boundary
object and cannot close the Euler cap merely by being renamed.
-/
theorem outer_zero_but_compression_boundary_nonzero
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (houter : (point σ τ).outerBoundary = 0) :
    (point σ τ).outerBoundary = 0 ∧
      multiscaleMellinEscapedBoundary
          hq hqOne htime σ τ ≠ 0 := by
  have hXi : nativeXiEEP σ τ = 0 := by
    simpa using houter
  exact
    ⟨houter,
      multiscaleMellinEscapedBoundary_ne_zero_of_nativeXiEEP_eq_zero
        hq hqOne htime hXi⟩

/--
The exact current state at an outer zero is nontrivial even though its outer
coordinate vanishes.
-/
theorem outer_zero_retains_nonzero_current_and_compression_detail
    {q time σ τ : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (houter : (point σ τ).outerBoundary = 0) :
    (point σ τ).mellinIntegral ≠ 0 ∧
      (point σ τ).mellinMode ≠ 0 ∧
      multiscaleMellinEscapedBoundary
          hq hqOne htime σ τ ≠ 0 := by
  obtain ⟨hintegral, hmode⟩ :=
    current_noncollapse_at_outer_zero houter
  have hboundary :=
    (outer_zero_but_compression_boundary_nonzero
      hq hqOne htime houter).2
  exact ⟨hintegral, hmode, hboundary⟩

/-!
## Why hierarchy legality alone cannot supply selection

The canonical EEP hierarchy is exact at every spectral parameter.  Hence an
outer zero—wherever it lies—still has a perfectly coherent recovered Hat
tower and a nonzero Mellin mode.  A zero-location theorem must therefore use
an additional arithmetic energy/sign law, not legality or refinement alone.
-/

/--
Every outer zero remains an exact legal, projectively compatible hierarchy
with a noncollapsed current.
-/
theorem outer_zero_is_legally_recovered_but_noncollapsed
    {σ τ : ℝ}
    (houter : (point σ τ).outerBoundary = 0) :
    evaluateRootPhase ((point σ τ).finiteHierarchy 0) = 0 ∧
      (∀ {lower upper : ℕ} (h : lower ≤ upper),
        finitePhaseRefine h
            ((point σ τ).finiteHierarchy lower) =
          (point σ τ).finiteHierarchy upper) ∧
      (point σ τ).mellinMode ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evaluateRootPhase_finiteHierarchy]
    exact houter
  · intro lower upper h
    exact finiteHierarchy_refine (point σ τ) h
  · exact (current_noncollapse_at_outer_zero houter).2

end

end NativeAnalyticEEPBoundaryFirewall
end AnalyticEEP
end HatHull
end EEPRH
