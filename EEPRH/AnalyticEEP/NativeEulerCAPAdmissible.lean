import EEPRH.AnalyticEEP.NativeEulerCAPTileFirstLedger
import EEPRH.AnalyticEEP.NativeEulerProduct

/-!
# Inductively generated Euler/CAP arithmetic

This file removes the unrestricted raw-scalar constructor from the analytic
EEP interface.  An admissible seed is evaluated from a finite expression
whose constructors are the already formalized native atoms and operations:

* natural and prime Hat cells;
* the intrinsic spectral parameter and its pole companion;
* the native theta--Mellin completion;
* addition, negation, Fold, chirality, inflation, and deflation.

The evaluator places those expressions into the five typed CAP current cells
and then applies the authenticated occurrence-derived refinement forever.
There is deliberately no constructor accepting an arbitrary `PhaseScalar` or
an arbitrary closed CAP current.

The final section performs the requested structural passivity audit.  It
shows that all algebraic constructors are now internal, but the canonical
theta--Mellin completion atom remains exactly where the parameter-weighted
critical-line content enters.  No admission or RH hypothesis is hidden in the
definition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAdmissible

open scoped BigOperators
open NativeCompletedXiEEP
open NativeEulerCAPTileFirst
open NativeEulerCAPTileFirstLedger
open NativeEuler
open NativeIntrinsicEulerCAPCurrent
open NativeHatFrequencyModule
open NativePhaseRationalReservoir
open NativeRiemannReduction
open NativeSpectralEulerHalfPlane
open NativeSpectralParameterPlane
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## Native expression syntax -/

/--
Finite EEP expressions at one fixed spectral parameter.  Every leaf is a
canonical native construction; arbitrary phase values are not a constructor.
-/
inductive EulerCAPExpr (sigma tau : ℝ) : Type
  | zero
  | one
  | half
  | quarter
  | natural (value : ℕ)
  | prime (value : PrimeIndex)
  | primePower (value : PrimeIndex) (exponent : ℕ)
  | parameter
  | parameterSubOne
  | thetaMellin
  | add (left right : EulerCAPExpr sigma tau)
  | neg (value : EulerCAPExpr sigma tau)
  | fold (left right : EulerCAPExpr sigma tau)
  | chirality (value : EulerCAPExpr sigma tau)
  | inflate (value : EulerCAPExpr sigma tau)
  | deflate (value : EulerCAPExpr sigma tau)
  deriving Repr

/-- Evaluation uses only the native EEP arithmetic operations. -/
def EulerCAPExpr.eval {sigma tau : ℝ} :
    EulerCAPExpr sigma tau → PhaseScalar
  | .zero => 0
  | .one => 1
  | .half => nativeHalf
  | .quarter => nativeQuarter
  | .natural value => realToPhaseHom value
  | .prime value => realToPhaseHom value.1
  | .primePower value exponent => realToPhaseHom (value.1 ^ exponent)
  | .parameter => nativeS sigma tau
  | .parameterSubOne => nativeSSubOne sigma tau
  | .thetaMellin => pairedMellinIntegral sigma tau
  | .add left right => left.eval + right.eval
  | .neg value => -value.eval
  | .fold left right => left.eval * right.eval
  | .chirality value => phaseConjScalar value.eval
  | .inflate value => phaseRealScale etaReal * value.eval
  | .deflate value => phaseRealScale etaConjReal * value.eval

@[simp] theorem EulerCAPExpr.eval_add
    {sigma tau : ℝ} (left right : EulerCAPExpr sigma tau) :
    (EulerCAPExpr.add left right).eval = left.eval + right.eval := rfl

@[simp] theorem EulerCAPExpr.eval_fold
    {sigma tau : ℝ} (left right : EulerCAPExpr sigma tau) :
    (EulerCAPExpr.fold left right).eval = left.eval * right.eval := rfl

@[simp] theorem EulerCAPExpr.eval_chirality
    {sigma tau : ℝ} (value : EulerCAPExpr sigma tau) :
    (EulerCAPExpr.chirality value).eval = phaseConjScalar value.eval := rfl

@[simp] theorem EulerCAPExpr.eval_deflate_inflate
    {sigma tau : ℝ} (value : EulerCAPExpr sigma tau) :
    (EulerCAPExpr.deflate (EulerCAPExpr.inflate value)).eval = value.eval := by
  change
    phaseRealScale etaConjReal *
        (phaseRealScale etaReal * value.eval) = value.eval
  rw [← mul_assoc]
  have hscale :
      phaseRealScale etaConjReal * phaseRealScale etaReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul]
    rw [mul_comm, etaReal_mul_etaConjReal, map_one]
  rw [hscale, one_mul]

@[simp] theorem EulerCAPExpr.eval_inflate_deflate
    {sigma tau : ℝ} (value : EulerCAPExpr sigma tau) :
    (EulerCAPExpr.inflate (EulerCAPExpr.deflate value)).eval = value.eval := by
  change
    phaseRealScale etaReal *
        (phaseRealScale etaConjReal * value.eval) = value.eval
  rw [← mul_assoc]
  have hscale :
      phaseRealScale etaReal * phaseRealScale etaConjReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul]
    rw [etaReal_mul_etaConjReal, map_one]
  rw [hscale, one_mul]

/-! ## Programs for the five native CAP cells -/

/-- A finite expression in each reciprocal channel of each typed CAP cell. -/
structure EulerCAPProgram (sigma tau : ℝ) where
  expression : EulerCAPCellKind → Fin 2 → EulerCAPExpr sigma tau

/-- Evaluate a program to its forced reciprocal amplitude grid. -/
def EulerCAPProgram.eval
    {sigma tau : ℝ}
    (program : EulerCAPProgram sigma tau) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  fun kind channel => (program.expression kind channel).eval

/-- Realize a generated program as concrete closed CAP cycles. -/
def EulerCAPProgram.toSeed
    {sigma tau : ℝ}
    (program : EulerCAPProgram sigma tau) :
    ClosedCoordinateEulerCAPLayer PhaseScalar where
  coordinate kind :=
    reciprocalToClosedCAPCoordinates (program.eval kind)

/-- Complete a generated seed solely by authenticated CAP refinement. -/
def EulerCAPProgram.toCurrent
    {sigma tau : ℝ}
    (program : EulerCAPProgram sigma tau) :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  CompletedClosedEulerCAPCurrent.ofSeed program.toSeed

/--
The admissible analytic carrier contains a generation program, not an
arbitrary raw current.  Its raw current is an output of evaluation.
-/
structure AdmissibleEulerCAPCurrent (sigma tau : ℝ) where
  program : EulerCAPProgram sigma tau

/-- Forget the derivation program only after constructing its CAP current. -/
def AdmissibleEulerCAPCurrent.toRaw
    {sigma tau : ℝ}
    (current : AdmissibleEulerCAPCurrent sigma tau) :
    CompletedClosedEulerCAPCurrent PhaseScalar :=
  current.program.toCurrent

/-! ## The intrinsic Euler program -/

/-- Pole amplitude expressed solely through native Fold constructors. -/
def poleExpression (sigma tau : ℝ) : EulerCAPExpr sigma tau :=
  .fold .quarter
    (.fold (.fold .parameter .parameterSubOne) .thetaMellin)

/--
Canonical five-cell Euler program.  No scalar value is supplied directly:
the nonzero entries are the native Mellin atom, half atom, and the Fold-built
pole expression.
-/
def intrinsicEulerCAPProgram (sigma tau : ℝ) :
    EulerCAPProgram sigma tau where
  expression := ![
    ![.zero, .thetaMellin],
    ![.half, .zero],
    ![poleExpression sigma tau, .zero],
    ![.zero, .zero],
    ![.zero, .zero]
  ]

@[simp]
theorem poleExpression_eval (sigma tau : ℝ) :
    (poleExpression sigma tau).eval =
      intrinsicPoleAmplitude sigma tau := by
  simp [poleExpression, EulerCAPExpr.eval, intrinsicPoleAmplitude]
  ring

/-- The generated program evaluates to the previously derived Euler grid. -/
theorem intrinsicEulerCAPProgram_eval
    (sigma tau : ℝ) :
    (intrinsicEulerCAPProgram sigma tau).eval =
      intrinsicEulerCellReciprocal sigma tau := by
  funext kind channel
  fin_cases kind <;> fin_cases channel <;>
    simp [intrinsicEulerCAPProgram, EulerCAPProgram.eval,
      EulerCAPExpr.eval, intrinsicEulerCellReciprocal,
      poleExpression_eval]

/-- The intrinsic Euler construction inhabits the generated subtype. -/
def intrinsicAdmissibleEulerCAPCurrent
    (sigma tau : ℝ) : AdmissibleEulerCAPCurrent sigma tau :=
  ⟨intrinsicEulerCAPProgram sigma tau⟩

/-- Its generated finite seed is exactly the intrinsic tile-first seed. -/
theorem intrinsicAdmissibleEulerCAPCurrent_seed
    (sigma tau : ℝ) :
    (intrinsicAdmissibleEulerCAPCurrent sigma tau).program.toSeed =
      intrinsicEulerCAPSeed sigma tau := by
  apply ClosedCoordinateEulerCAPLayer.ext
  funext kind channel
  simp only [intrinsicAdmissibleEulerCAPCurrent,
    EulerCAPProgram.toSeed]
  rw [intrinsicEulerCAPProgram_eval]
  rfl

/-- Every finite depth of the generated current is forced by one seed. -/
theorem intrinsicAdmissibleEulerCAPCurrent_layer
    (sigma tau : ℝ)
    (depth : ℕ) :
    (intrinsicAdmissibleEulerCAPCurrent sigma tau).toRaw.coordinateLayer depth =
      (ClosedCoordinateEulerCAPLayer.refine^[depth])
        (intrinsicEulerCAPSeed sigma tau) := by
  simp [AdmissibleEulerCAPCurrent.toRaw, EulerCAPProgram.toCurrent,
    CompletedClosedEulerCAPCurrent.ofSeed,
    intrinsicAdmissibleEulerCAPCurrent_seed]

/-! ## Structural weighted-completion boundary -/

/-- Weighted forward completion on the current-derived Mellin mode. -/
def GeneratedForwardCompletion
    (sigma tau : ℝ) : Prop :=
  ‖spectralForwardHierarchyTransfer (sigma, tau)
      (intrinsicCAPMellinMode sigma tau)‖ ≤
    ‖intrinsicCAPMellinMode sigma tau‖

/--
Even after eliminating the arbitrary raw-current constructor, the canonical
generated current is forward complete at a closed boundary exactly on the
left side of the critical line.  Thus the remaining proof obligation is in
the native theta--Mellin completion atom, not in Fold or CAP refinement.
-/
theorem generatedForwardCompletion_iff
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    GeneratedForwardCompletion sigma tau ↔
      sigma ≤ (1 / 2 : ℝ) :=
  tileDerivedMellin_forward_contractive_iff sigma tau hzero

/-- Universal completion of the generated Euler program is exactly RH-strength. -/
theorem universalGeneratedForwardCompletion_iff_criticalLine :
    (∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        GeneratedForwardCompletion sigma tau) ↔
      NativeXiCriticalLineLaw :=
  tileFirst_forwardAdmission_iff_criticalLine

end

end NativeEulerCAPAdmissible
end AnalyticEEP
end HatHull
end EEPRH
