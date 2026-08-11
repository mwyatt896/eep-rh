import EEPRH.AnalyticEEP.NativeEulerCAPClosingRoute
import EEPRH.AnalyticEEP.NativeCAPMellinFiniteBoundaryAudit
import EEPRH.PenroseNative

/-!
# Geometry-derived EEP rules and the forward-admission boundary

The Hat/CAP geometry does explain why the EEP ruleset exists.  The authenticated
child-occurrence table constructs a cellular chain map, a reciprocal closed
current sector, and exact symplectic and signed conservation laws.  The legal
Hat hierarchy independently supplies coherent refinement at every depth.

This file packages those two facts and then checks whether they already imply
the parameter-weighted positive-norm law called `EEPForwardAdmission`.
They do not: the same coherent hierarchy carrier contains a fixed nonzero state
whose forward weighted transfer strictly expands whenever `sigma > 1/2`.
Consequently, a proof that the intrinsic Euler current is forward admitted at
each of its zeros must use an additional arithmetic-specific local balance
identity; it cannot follow from hierarchy coherence and CAP cellular closure
alone.

The final section also records the precise Penrose negative control.  A carrier
cannot be simultaneously a deterministic native recoding of the Penrose hull
and of the Hat/EEP hull, because their reproduced cohomology profiles and
local-indistinguishability class counts differ.  This proves that changing the
tiling ruleset is mathematically substantive, but it does not by itself prove
the positive admission law for the Hat Euler current.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeGeometryDerivedAdmissionBoundary

open NativeCriticalStripDependency
open NativeEulerLegalHierarchyState
open NativeEulerCAPClosingRoute
open NativeSpectralEulerHalfPlane
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## The rules genuinely supplied by Hat/CAP geometry -/

/--
The exact structural certificate derived from the twenty-two authenticated CAP
child occurrences.  This contains no zero-location, norm-passivity, critical-
line, or RH premise.
-/
theorem geometryDerivedCAPRules :
    CAPOccurrenceStructuralCertificate :=
  capOccurrenceStructuralCertificate

/-- Every native phase coordinate has a coherent legal Hat hierarchy. -/
theorem geometryDerivedHierarchyRules
    (value : PhaseScalar) :
    ∀ {source target : ℕ} (h : source ≤ target),
      finitePhaseRefine h
          ((phaseLegalHierarchy value).finite source) =
        (phaseLegalHierarchy value).finite target := by
  intro source target h
  exact (phaseLegalHierarchy value).refine h

/--
The occurrence-derived CAP rules and the coherent legal hierarchy coexist for
every phase value.  This is the precise formal sense in which the geometry
constructs the EEP ruleset.
-/
theorem geometryDerivedRulesExist
    (value : PhaseScalar) :
    CAPOccurrenceStructuralCertificate ∧
      (∀ {source target : ℕ} (h : source ≤ target),
        finitePhaseRefine h
            ((phaseLegalHierarchy value).finite source) =
          (phaseLegalHierarchy value).finite target) :=
  ⟨geometryDerivedCAPRules, geometryDerivedHierarchyRules value⟩

/-! ## Why the structural rules do not yet imply forward admission -/

/--
On the strict right half-plane, the paper's parameter-weighted forward
transfer strictly increases the norm of the canonical nonzero Hat test state.
This is an all-parameter symbolic theorem, not a finite experiment.
-/
theorem forwardTransfer_strictlyExpands_testState_of_half_lt
    (sigma tau : ℝ)
    (hsigma : (1 / 2 : ℝ) < sigma) :
    ‖xiOperatorTestState‖ <
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          xiOperatorTestState‖ := by
  have hnot :
      ¬ ‖spectralForwardHierarchyTransfer (sigma, tau)
            xiOperatorTestState‖ ≤
          ‖xiOperatorTestState‖ := by
    intro hcontractive
    have hle : sigma ≤ (1 / 2 : ℝ) :=
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) xiOperatorTestState_ne_zero).mp hcontractive
    linarith
  exact lt_of_not_ge hnot

/--
Exact CAP occurrence rules and an exact coherent Hat hierarchy therefore can
coexist with strict forward expansion.  Geometry supplies the structural
rules, but those rules alone do not prove the RH-strength admission inequality.
-/
theorem geometryRules_coexist_with_strictForwardExpansion
    (sigma tau : ℝ)
    (hsigma : (1 / 2 : ℝ) < sigma) :
    CAPOccurrenceStructuralCertificate ∧
      (∀ {source target : ℕ} (h : source ≤ target),
        finitePhaseRefine h
            ((phaseLegalHierarchy (phaseMk sigma tau)).finite source) =
          (phaseLegalHierarchy (phaseMk sigma tau)).finite target) ∧
      ‖xiOperatorTestState‖ <
        ‖spectralForwardHierarchyTransfer (sigma, tau)
            xiOperatorTestState‖ :=
  ⟨geometryDerivedCAPRules,
    geometryDerivedHierarchyRules (phaseMk sigma tau),
    forwardTransfer_strictlyExpands_testState_of_half_lt
      sigma tau hsigma⟩

/-! ## Penrose/Hat hybrid negative control -/

/--
A proposed purely local Hat--Penrose hybrid cannot be a native presentation of
both hulls.  Any such hybrid must add genuinely new global degrees of freedom
or else leave a detectable interface obstruction.
-/
theorem noNativePenroseHatHybrid
    (penrose hat : EulerPatchSystem)
    (shared : CohomologicalEulerSystem)
    (hPenrose : NativeRecoding (penroseSystem penrose) shared)
    (hHat : NativeRecoding (hatEEPSystem hat) shared) :
    False :=
  hatEEP_extension_is_not_native_penrose
    penrose hat shared hPenrose hHat

end

end NativeGeometryDerivedAdmissionBoundary
end AnalyticEEP
end HatHull
end EEPRH
