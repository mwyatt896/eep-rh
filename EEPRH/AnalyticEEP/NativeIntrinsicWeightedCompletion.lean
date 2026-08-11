import EEPRH.AnalyticEEP.NativeEulerCAPClosingRoute

/-!
# Intrinsically weighted completed EEP states

The basic legal-Hat serializer constructs a coherent PF hierarchy for every
native phase scalar.  That geometric completion does not by itself remember
whether the parameter-weighted analytic scale orbit is bounded.  This file
packages the stronger object in which the intrinsic Euler source, its closed
CAP boundary, and its weighted scale orbit are one typed state.

The definition is deliberately generic: boundedness is a property of an
entire scale orbit, not an RH premise hidden in the scalar coordinate or a
special-purpose zero constructor.  The theorems below identify the exact
constructor boundary:

* a closed Euler source always produces the already-proved reciprocal CAP
  completion;
* it produces an intrinsically weighted completion exactly when the forward
  scale orbit is admitted; and
* universal inhabitance of the weighted completion is therefore equivalent
  to `EEPForwardAdmission` and implies Mathlib's `RiemannHypothesis`.

This makes arithmetic weight and completed geometric legality inseparable at
the type level while keeping the remaining mathematical obligation visible.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeIntrinsicWeightedCompletion

open scoped Classical RealInnerProductSpace
open NativeAnalyticEEP.NativeAnalyticEEPPoint
open NativeAnalyticEEPBoundaryFirewall
open NativeCriticalStripDependency
open NativeEulerCAPClosingRoute
open NativeHatFrequencyModule
open NativePaperCAPMellinLedger
open NativeRiemannReduction
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## The native parameter-weighted scale orbit -/

/-- Repeated parameter-weighted Hat transport of one intrinsic state. -/
def forwardScaleOrbit
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    ℕ → SpectralHatHilbert
  | 0 => state
  | level + 1 =>
      spectralForwardHierarchyTransfer point
        (forwardScaleOrbit point state level)

@[simp]
theorem forwardScaleOrbit_zero
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    forwardScaleOrbit point state 0 = state :=
  rfl

@[simp]
theorem forwardScaleOrbit_succ
    (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (level : ℕ) :
    forwardScaleOrbit point state (level + 1) =
      spectralForwardHierarchyTransfer point
        (forwardScaleOrbit point state level) :=
  rfl

/-- On the centered left half-plane every step of the weighted orbit is nonexpanding. -/
theorem norm_forwardScaleOrbit_succ_le
    (sigma tau : ℝ)
    (hsigma : sigma ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert)
    (level : ℕ) :
    ‖forwardScaleOrbit (sigma, tau) state (level + 1)‖ ≤
      ‖forwardScaleOrbit (sigma, tau) state level‖ := by
  rw [forwardScaleOrbit_succ]
  by_cases hstate :
      forwardScaleOrbit (sigma, tau) state level = 0
  · have hmapzero :
        spectralForwardHierarchyTransfer (sigma, tau) 0 = 0 :=
      map_zero _
    rw [hstate, hmapzero]
  · exact
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) hstate).2 hsigma

/-- Hence the entire weighted orbit stays below its root norm. -/
theorem norm_forwardScaleOrbit_le
    (sigma tau : ℝ)
    (hsigma : sigma ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    ∀ level : ℕ,
      ‖forwardScaleOrbit (sigma, tau) state level‖ ≤ ‖state‖ := by
  intro level
  induction level with
  | zero => simp
  | succ level ih =>
      exact le_trans
        (norm_forwardScaleOrbit_succ_le sigma tau hsigma state level)
        ih

/-! ## CAP completion and intrinsically weighted completion -/

/--
The reciprocal CAP completion supplied unconditionally by a closed intrinsic
Euler source.  All fields are consequences of the concrete CAP current.
-/
structure ClosedEulerCAPCompletion (sigma tau : ℝ) where
  source : IntrinsicEulerCurrent
  source_eq : source = intrinsicEulerCurrent sigma tau
  closed : capOuterBoundary source = 0
  expanding_zero :
    expandingCAPComponent (eulerCAPCurrent source) = 0
  contracting_nonzero :
    capMellinObservation (eulerCAPCurrent source) ≠ 0
  reciprocal_scale :
    reciprocalCAPSubstitution (eulerCAPCurrent source) =
      NativeHatFrequencyModule.etaConjReal •
        eulerCAPCurrent source

/-- Every closed intrinsic Euler source has its concrete reciprocal CAP completion. -/
def closedEulerCAPCompletion
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    ClosedEulerCAPCompletion sigma tau where
  source := intrinsicEulerCurrent sigma tau
  source_eq := rfl
  closed := hzero
  expanding_zero := xiZero_annihilates_expandingCAP hzero
  contracting_nonzero := by
    simpa [capMellinObservation] using
      xiZero_preserves_nonzero_contractingCAP hzero
  reciprocal_scale :=
    reciprocalCAPSubstitution_eulerCAPCurrent_at_zero hzero

/--
A completed EEP state in which the source, CAP closure, Mellin observation,
and bounded parameter-weighted hierarchy orbit are inseparable.

This does not declare every Euler zero to inhabit the type.  Inhabitance is a
constructor theorem and therefore cannot be confused with the definition of
the carrier.
-/
structure IntrinsicWeightedEEPCompletion (sigma tau : ℝ) where
  source : IntrinsicEulerCurrent
  source_eq : source = intrinsicEulerCurrent sigma tau
  closed : capOuterBoundary source = 0
  weighted_orbit_bounded :
    ∀ level : ℕ,
      ‖forwardScaleOrbit (sigma, tau)
          (capMellinMode source) level‖ ≤
        ‖capMellinMode source‖

/-- A closed left-half-plane Euler source constructs a weighted completion. -/
def intrinsicWeightedEEPCompletionOfLeft
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0)
    (hsigma : sigma ≤ (1 / 2 : ℝ)) :
    IntrinsicWeightedEEPCompletion sigma tau where
  source := intrinsicEulerCurrent sigma tau
  source_eq := rfl
  closed := hzero
  weighted_orbit_bounded :=
    norm_forwardScaleOrbit_le sigma tau hsigma
      (capMellinMode (intrinsicEulerCurrent sigma tau))

/-- Typed weighted completion immediately supplies one-step forward admission. -/
theorem forwardAdmission_of_completion
    {sigma tau : ℝ}
    (completion : IntrinsicWeightedEEPCompletion sigma tau) :
    ‖spectralForwardHierarchyTransfer (sigma, tau)
        (capMellinMode (intrinsicEulerCurrent sigma tau))‖ ≤
      ‖capMellinMode (intrinsicEulerCurrent sigma tau)‖ := by
  have hbound := completion.weighted_orbit_bounded 1
  rw [completion.source_eq] at hbound
  simpa [forwardScaleOrbit] using hbound

/-- At a closed Euler source, weighted completion is equivalent to the left-half-plane bound. -/
theorem nonempty_intrinsicWeightedEEPCompletion_iff
    {sigma tau : ℝ}
    (hzero :
      capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0) :
    Nonempty (IntrinsicWeightedEEPCompletion sigma tau) ↔
      sigma ≤ (1 / 2 : ℝ) := by
  constructor
  · rintro ⟨completion⟩
    have hmode :
        capMellinMode (intrinsicEulerCurrent sigma tau) ≠ 0 :=
      mellin_mode_nonzero_at_closed_outer_boundary hzero
    exact
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) hmode).1
        (forwardAdmission_of_completion completion)
  · intro hsigma
    exact
      ⟨intrinsicWeightedEEPCompletionOfLeft hzero hsigma⟩

/-! ## Universal constructor boundary -/

/-- Every closed intrinsic Euler source inhabits the strengthened EEP type. -/
def EveryClosedEulerHasWeightedCompletion : Prop :=
  ∀ sigma tau : ℝ,
    capOuterBoundary (intrinsicEulerCurrent sigma tau) = 0 →
      Nonempty (IntrinsicWeightedEEPCompletion sigma tau)

/-- Universal typed inhabitance is exactly the paper's direct forward-admission law. -/
theorem everyClosedEulerHasWeightedCompletion_iff_admission :
    EveryClosedEulerHasWeightedCompletion ↔ EEPForwardAdmission := by
  constructor
  · intro hcompletion sigma tau hzero
    obtain ⟨completion⟩ := hcompletion sigma tau hzero
    simpa [EEPForwardAdmission, CurrentDerivedMellinSelection,
      intrinsicEulerCurrent, capMellinMode, capOuterBoundary] using
      forwardAdmission_of_completion completion
  · intro hadmission sigma tau hzero
    have hmode :
        capMellinMode (intrinsicEulerCurrent sigma tau) ≠ 0 :=
      mellin_mode_nonzero_at_closed_outer_boundary hzero
    have hforward :
        ‖spectralForwardHierarchyTransfer (sigma, tau)
            (capMellinMode (intrinsicEulerCurrent sigma tau))‖ ≤
          ‖capMellinMode (intrinsicEulerCurrent sigma tau)‖ := by
      simpa [EEPForwardAdmission, CurrentDerivedMellinSelection,
        intrinsicEulerCurrent, capMellinMode, capOuterBoundary] using
        hadmission sigma tau (by simpa using hzero)
    have hsigma : sigma ≤ (1 / 2 : ℝ) :=
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) hmode).1 hforward
    exact
      ⟨intrinsicWeightedEEPCompletionOfLeft hzero hsigma⟩

/-- The strengthened typed-inhabitance theorem closes the existing RH reduction. -/
theorem riemannHypothesis_of_everyClosedEulerHasWeightedCompletion
    (hcompletion : EveryClosedEulerHasWeightedCompletion) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_eepForwardAdmission
    (everyClosedEulerHasWeightedCompletion_iff_admission.1 hcompletion)

end

end NativeIntrinsicWeightedCompletion
end AnalyticEEP
end HatHull
end EEPRH
