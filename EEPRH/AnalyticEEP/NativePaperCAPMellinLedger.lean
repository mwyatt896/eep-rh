import EEPRH.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall
import EEPRH.AnalyticEEP.NativeXiMellinScaleCollar
import EEPRH.AnalyticEEP.NativeXiMellinThinTailSelectionBoundary
import EEPRH.AnalyticEEP.NativeHeatSemigroup

/-!
# Exact Lean interface for the CAP--Mellin manuscript argument

This module gives the objects and propositions in Sections 3--4 of
`The Riemann Hypothesis and the Einstein Extension Plane` direct Lean names.
It also computes the finite one-scale energy boundary for the canonical
collar/tail decomposition already present in the development.

The first two manuscript propositions are theorems:

* CAP--Mellin transport commutes with the native Hat scale shift; and
* the outer boundary of the intrinsic current is the native completed Xi
  coordinate.

This module retains the paper's former lossless-ledger formulation for
backward compatibility and logical comparison.  The current manuscript uses
the direct `EEPForwardAdmission` interface in
`NativeAnalyticEEPBoundaryFirewall`; reflection supplies equality, so an
auxiliary scalar or Hilbert-valued energy witness is not required.  The
equivalences below remain useful because they show that the legacy ledger had
exactly the same critical-line strength as direct admission.

The finite calculation at the end identifies the additional identity a
geometric proof of Proposition 3.3 must establish.  For the canonical
Mellin collar and tail, after the visible tail is multiplied by the
parameter-sensitive hierarchy factor, the remaining signed energy is

`(1 - hierarchyMultiplier^2) * tailEnergy`.

Thus ordinary PF refinement and ordinary collar restriction do not by
themselves manufacture the claimed nonnegative complementary current.  This
is a type-specific no-go result for the PF child split, not a theorem about
the manuscript's distinct arithmetic CAP-detail extractor.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePaperCAPMellinLedger

open scoped Classical RealInnerProductSpace
open NativeAnalyticEEP.NativeAnalyticEEPPoint
open NativeAnalyticEEPBoundaryFirewall
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerLegalHierarchyState
open NativeParameterizedHierarchyTransfer
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinEnergy
open NativeXiMellinL2Reservoir
open NativeXiMellinScaleCollar
open NativeXiMellinSelectionBoundary
open NativeXiMellinThinTailSelectionBoundary
open NativeRiemannReduction

noncomputable section

/-! ## The paper's single-source current -/

/-- The paper's `X_s`: the single-source intrinsic analytic EEP current. -/
abbrev IntrinsicEulerCurrent :=
  NativeAnalyticEEP.NativeAnalyticEEPPoint

/-- Canonical intrinsic Euler current at `s = sigma + tau * iota`. -/
def intrinsicEulerCurrent (sigma tau : ℝ) : IntrinsicEulerCurrent :=
  point sigma tau

/-- The paper's outer-boundary observable. -/
def capOuterBoundary (current : IntrinsicEulerCurrent) : PhaseScalar :=
  current.outerBoundary

/-- The paper's paired Mellin mode. -/
def capMellinMode (current : IntrinsicEulerCurrent) : SpectralHatHilbert :=
  current.mellinMode

/-- The paper's current-induced Mellin transfer. -/
def capMellinTransfer
    (current : IntrinsicEulerCurrent) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  current.mellinTransfer

/--
Proposition 3.1 in the currently realized carrier: Mellin transfer commutes
exactly with native Hat inflation.
-/
theorem proposition_3_1_capMellin_commutation
    (current : IntrinsicEulerCurrent) :
    coupledHatScaleShiftOperator.comp
        (capMellinTransfer current) =
      (capMellinTransfer current).comp
        coupledHatScaleShiftOperator := by
  exact mellinTransfer_commutes_scale current

/--
Proposition 3.2: the boundary of the canonical current is exactly the native
completed Xi value, not an independently supplied scalar.
-/
@[simp]
theorem proposition_3_2_boundary_identification
    (sigma tau : ℝ) :
    capOuterBoundary (intrinsicEulerCurrent sigma tau) =
      nativeXiEEP sigma tau :=
  rfl

/-- A closed outer boundary leaves a nonzero intrinsic Mellin current. -/
theorem mellin_mode_nonzero_at_closed_outer_boundary
    {sigma tau : ℝ}
    (hboundary :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    capMellinMode (intrinsicEulerCurrent sigma tau) ≠ 0 := by
  exact (current_noncollapse_at_outer_zero hboundary).2

/-! ## The manuscript's intrinsic CAP-detail current -/

/--
The type of an arithmetic-specific CAP-detail extractor.

Its output lives in the spectral Hat Hilbert carrier so that its energy is
the square of an actual norm.  The extractor is deliberately kept distinct
from both `canonicalCollaredDetail` and the PF refined-cylinder `detail`:
the finite PF no-go theorem applies to those objects, not to this interface.
-/
structure IntrinsicCAPDetailExtractor where
  detail : IntrinsicEulerCurrent → SpectralHatHilbert

/-- The paper's notation `CAPDetail(κ(X_s))`. -/
def intrinsicCAPDetail
    (extractor : IntrinsicCAPDetailExtractor)
    (current : IntrinsicEulerCurrent) : SpectralHatHilbert :=
  extractor.detail current

/--
Equation (3.15), stated with the concrete CAP-detail witness rather than an
existential scalar reservoir.
-/
def PaperIntrinsicCAPDetailLedger
    (extractor : IntrinsicCAPDetailExtractor) : Prop :=
  ∀ sigma tau : ℝ,
    capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0 →
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (capMellinMode (intrinsicEulerCurrent sigma tau))‖ ^ 2 +
          ‖intrinsicCAPDetail extractor
            (intrinsicEulerCurrent sigma tau)‖ ^ 2 =
        ‖capMellinMode (intrinsicEulerCurrent sigma tau)‖ ^ 2

/-! ## Deprecated ledger formulation and its exact logical strength -/

/--
The paper's intrinsic lossless ledger.  The real coordinate is a genuine
one-dimensional Hilbert detail channel, so its square is its energy.
-/
def PaperIntrinsicLosslessLedger : Prop :=
  ∀ sigma tau : ℝ,
    capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0 →
      ∃ rho : ℝ,
        0 ≤ rho ∧
          ‖spectralForwardHierarchyTransfer (sigma, tau)
              (capMellinMode
                (intrinsicEulerCurrent sigma tau))‖ ^ 2 +
              rho ^ 2 =
            ‖capMellinMode
              (intrinsicEulerCurrent sigma tau)‖ ^ 2

/--
The intrinsic CAP-detail identity supplies the paper's scalar lossless
ledger by taking the scalar detail coordinate to be the detail-current norm.
-/
theorem paperIntrinsicCAPDetailLedger_implies_losslessLedger
    (extractor : IntrinsicCAPDetailExtractor)
    (hdetail : PaperIntrinsicCAPDetailLedger extractor) :
    PaperIntrinsicLosslessLedger := by
  intro sigma tau hboundary
  refine ⟨‖intrinsicCAPDetail extractor
      (intrinsicEulerCurrent sigma tau)‖,
    norm_nonneg _, ?_⟩
  exact hdetail sigma tau hboundary

/-- The manuscript ledger is definitionally the current-derived ledger. -/
theorem paperIntrinsicLosslessLedger_iff_currentDerived :
    PaperIntrinsicLosslessLedger ↔
      CurrentDerivedScalarDetailLedger := by
  rfl

/--
The exact verification gate for Proposition 3.3: it is equivalent to the
current-derived forward selection inequality.
-/
theorem paperIntrinsicLosslessLedger_iff_selection :
    PaperIntrinsicLosslessLedger ↔
      CurrentDerivedMellinSelection := by
  rw [paperIntrinsicLosslessLedger_iff_currentDerived]
  exact currentDerivedScalarDetailLedger_iff_selection

/-- Proposition 3.3 has exactly the native critical-line content. -/
theorem paperIntrinsicLosslessLedger_iff_criticalLine :
    PaperIntrinsicLosslessLedger ↔
      NativeXiCriticalLineLaw := by
  rw [paperIntrinsicLosslessLedger_iff_selection]
  exact currentDerivedMellinSelection_iff_criticalLine

/-! ## Exact strength of an explicit CAP-detail extractor -/

/--
The zero detail map.  This is not proposed as a geometric construction of
the manuscript's CAP detail.  It is used only for the reverse logical audit:
once the critical-line law is already known, the parameter-weighted transfer
is unitary at every zero, so the zero detail satisfies the ledger.
-/
def zeroCAPDetailExtractor : IntrinsicCAPDetailExtractor :=
  ⟨fun _ => 0⟩

/--
The native critical-line law supplies a (degenerate) explicit detail
extractor satisfying the paper ledger.  This direction shows that existential
availability of an extractor is not weaker than the RH-strength selection
claim hidden in the ledger.
-/
theorem zeroCAPDetailExtractor_ledger_of_criticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    PaperIntrinsicCAPDetailLedger zeroCAPDetailExtractor := by
  intro sigma tau hboundary
  have hXi : nativeXiEEP sigma tau = 0 := by
    rw [proposition_3_2_boundary_identification] at hboundary
    exact hboundary
  have hsigma : sigma = (1 / 2 : ℝ) :=
    hcritical sigma tau hXi
  have hmultiplier :
      hierarchyMultiplier (sigma, tau) = 1 := by
    rw [hierarchyMultiplier, hsigma]
    norm_num
  rw [norm_spectralForwardHierarchyTransfer,
    hmultiplier, one_mul]
  simp [intrinsicCAPDetail, zeroCAPDetailExtractor]

/--
There exists an explicit Hilbert-valued detail extractor satisfying equation
(3.15) if and only if the native completed-Xi critical-line law holds.

This is the exact no-circularity boundary for the paper: a constructor for
the left side must contain genuinely new arithmetic/CAP information.  It
cannot be obtained from the already-proved unweighted Hat Pythagorean split
alone.
-/
theorem exists_paperIntrinsicCAPDetailLedger_iff_criticalLine :
    (∃ extractor : IntrinsicCAPDetailExtractor,
        PaperIntrinsicCAPDetailLedger extractor) ↔
      NativeXiCriticalLineLaw := by
  constructor
  · rintro ⟨extractor, hledger⟩
    exact paperIntrinsicLosslessLedger_iff_criticalLine.mp
      (paperIntrinsicCAPDetailLedger_implies_losslessLedger
        extractor hledger)
  · intro hcritical
    exact ⟨zeroCAPDetailExtractor,
      zeroCAPDetailExtractor_ledger_of_criticalLine hcritical⟩

/-- Once Proposition 3.3 is constructed, the paper's RH conclusion follows. -/
theorem riemannHypothesis_of_paperIntrinsicLosslessLedger
    (hledger : PaperIntrinsicLosslessLedger) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_currentDerivedMellinSelection
    (paperIntrinsicLosslessLedger_iff_selection.mp hledger)

/--
The manuscript's corrected end-to-end theorem: any explicit intrinsic
CAP-detail extractor satisfying equation (3.15) yields Mathlib's
`RiemannHypothesis` through the verified EEP reduction.
-/
theorem riemannHypothesis_of_paperIntrinsicCAPDetailLedger
    (extractor : IntrinsicCAPDetailExtractor)
    (hdetail : PaperIntrinsicCAPDetailLedger extractor) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_paperIntrinsicLosslessLedger
    (paperIntrinsicCAPDetailLedger_implies_losslessLedger
      extractor hdetail)

/-! ## The paper's finite CAP-admission formulation -/

/--
The all-thin-tail CAP--Mellin admission law is the finite-depth form of the
paper's claim that every closed-boundary current admits the visible child
channel at every collar depth.
-/
def PaperCAPMellinAdmission : Prop :=
  NativeXiMellinThinTailAdmission

/-- The finite admission formulation and Proposition 3.3 are equivalent. -/
theorem paperCAPMellinAdmission_iff_losslessLedger :
    PaperCAPMellinAdmission ↔
      PaperIntrinsicLosslessLedger := by
  rw [show PaperCAPMellinAdmission =
      NativeXiMellinThinTailAdmission by rfl,
    nativeXiMellinThinTailAdmission_iff_modeSelection,
    paperIntrinsicLosslessLedger_iff_selection,
    currentDerivedMellinSelection_iff_native]

/-! ## Exact one-scale residual calculation -/

/-- Visible one-scale Mellin tail after the paper's hierarchy multiplier. -/
def canonicalVisibleMellinTail
    (current : IntrinsicEulerCurrent)
    (eta : ℝ) :=
  parameterWeightedMellinTailState
    (current.sigma, current.tau)
    eta current.sigma current.tau

/-- Canonical finite collar supplied by indicator restriction. -/
def canonicalCollaredDetail
    (current : IntrinsicEulerCurrent)
    (eta : ℝ) :=
  pairedMellinCollarState eta current.sigma current.tau

/--
Signed energy left after subtracting the parameter-weighted visible tail and
the canonical collar detail from the full Mellin state.
-/
def canonicalFiniteEnergyBoundary
    (current : IntrinsicEulerCurrent)
    (eta : ℝ) : ℝ :=
  ‖pairedMellinL2State current.sigma current.tau‖ ^ 2 -
    (‖canonicalVisibleMellinTail current eta‖ ^ 2 +
      ‖canonicalCollaredDetail current eta‖ ^ 2)

/--
Exact finite residual.  This is the concrete calculation hidden by the
symbol `B_(s,n)` in the manuscript.
-/
theorem canonicalFiniteEnergyBoundary_eq
    (current : IntrinsicEulerCurrent)
    {eta : ℝ}
    (heta : 1 < eta) :
    canonicalFiniteEnergyBoundary current eta =
      (1 - hierarchyMultiplier
          (current.sigma, current.tau) ^ 2) *
        ‖pairedMellinTailState
          eta current.sigma current.tau‖ ^ 2 := by
  unfold canonicalFiniteEnergyBoundary
    canonicalVisibleMellinTail canonicalCollaredDetail
  rw [norm_pairedMellinL2State_sq_eq_collar_add_tail
      heta current.sigma current.tau,
    norm_parameterWeightedMellinTailState_sq]
  ring

/-- Canonical PF-normalized Hat refinement contributes no detail channel. -/
theorem canonicalPFRefinement_detail_eq_zero
    {depth : ℕ}
    (state : CylinderSpace depth) :
    detail (normalizedRefine state) = 0 :=
  detail_normalizedRefine state

end

end NativePaperCAPMellinLedger
end AnalyticEEP
end HatHull
end EEPRH
