import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
import EEPRH.HatHull.CAPAPOrientedCellularChains
import EEPRH.HatHull.CAPQECCPhysicalHBacktrackRefinement

/-!
# Closed-form cross-role incidence on the authenticated Hat occurrence carrier

This file implements Wave 83, Gate K1.  The old finite-fibre source map
`crossRoleSourceInjection` is retained as a fixed source-to-role morphism
`j₀`.  It is lifted pointwise to the full analytic profile and then pushed
through one legal Hat occurrence refinement with the already authenticated
sixfold role/orientation character.

Thus the incidence map is the functorial composite

`J_inc(role) = occurrenceLift(role) ∘ j₀`.

The twenty-two source occurrences enter through the dependent occurrence
carrier and the source-authenticated orientation function.  They do not
appear as branches in the definition.  The load-bearing K1 theorem proves
that role transport commutes with this incidence pushforward.

The integral AP cellular square `∂₂ S₂ = S₁ ∂₂` remains the independent
topological half of Gate K2.  No spectral parameter, Xi value, zero test,
admission premise, desired Green sign, critical-line law, or RH theorem is
used below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerClosedFormCrossRoleIncidence

open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeEEPRoleLabelledHyperseam
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## The fixed fibre morphism lifted to every legal parent cylinder -/

/--
Apply the fixed source-to-role fibre morphism on every legal parent patch.
This definition is coordinate-free in the occurrence address: the same
bounded profile map is used on every cylinder.
-/
def crossRoleSourceInjectionParentLinear
    (depth : ℕ) :
    ThetaProfileParentHilbert depth →ₗ[ℂ]
      ThetaProfileParentHilbert depth where
  toFun state :=
    WithLp.toLp 2 fun patch =>
      crossRoleSourceInjectionProfileCLM (state patch)
  map_add' left right := by
    apply PiLp.ext
    intro patch
    exact map_add crossRoleSourceInjectionProfileCLM
      (left patch) (right patch)
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    exact map_smul crossRoleSourceInjectionProfileCLM
      scalar (state patch)

@[simp]
theorem crossRoleSourceInjectionParentLinear_apply
    (depth : ℕ) (state : ThetaProfileParentHilbert depth)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    crossRoleSourceInjectionParentLinear depth state patch =
      crossRoleSourceInjectionProfileCLM (state patch) :=
  rfl

/-! ## Closed-form occurrence pushforward -/

/--
Authenticated closed-form cross-role incidence at one hierarchy step.

The occurrence lift supplies the PF-normalized legal child replication and
the character

`ζ₆ ^ (roleDegree * sourceChildOrientation)`.

There is no case split over the twenty-two source occurrences.
-/
def authenticatedCrossRoleIncidenceLinear
    (depth : ℕ) (role : EEPPortRole) :
    ThetaProfileParentHilbert depth →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert depth :=
  (thetaProfileArithmeticScaleOccurrenceLiftLinear depth role).comp
    (crossRoleSourceInjectionParentLinear depth)

@[simp]
theorem authenticatedCrossRoleIncidenceLinear_apply
    (depth : ℕ) (role : EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    authenticatedCrossRoleIncidenceLinear depth role state =
      thetaProfileArithmeticScaleOccurrenceLift depth role
        (crossRoleSourceInjectionParentLinear depth state) :=
  rfl

/--
Pointwise closed form on one refined legal occurrence.  This is the exact
formula used by the structural proof; it contains no occurrence lookup
table beyond the authenticated `terminalCAPOccurrence` accessor.
-/
theorem authenticatedCrossRoleIncidenceLinear_apply_occurrence
    (depth : ℕ) (role : EEPPortRole)
    (state : ThetaProfileParentHilbert depth)
    (next : hierarchySystem.LegalPatch depth.succ.succ) :
    authenticatedCrossRoleIncidenceLinear depth role state next =
      complexArithmeticScaleResidualCharacter role
          (terminalCAPOccurrence depth next) •
        ((Real.sqrt
            (slotProbability
              (terminalParent
                (legalPatchSuccEquiv depth next).1.1)
              (legalPatchSuccEquiv depth next).2) : ℂ) •
          crossRoleSourceInjectionProfileCLM
            (state (legalPatchSuccEquiv depth next).1)) := by
  rfl

/-! ## Gate K1 naturality -/

/--
Foundational K1 naturality square.  Refining the source current with its
source-role character and then applying the occurrence-wise role transport
is exactly refinement with the target-role character.

The proof is structural: it reuses the character quotient theorem and never
enumerates the twenty-two occurrences.
-/
theorem authenticatedCrossRoleIncidence_roleTransport_naturality
    (depth : ℕ) (source target : EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileArithmeticScaleRoleTransport depth source target
        (authenticatedCrossRoleIncidenceLinear depth source state) =
      authenticatedCrossRoleIncidenceLinear depth target state := by
  exact thetaProfileArithmeticScaleRoleTransport_occurrenceLift
    depth source target
      (crossRoleSourceInjectionParentLinear depth state)

/-- Operator-valued statement of the same commuting square. -/
theorem authenticatedCrossRoleIncidence_roleTransport_naturality_operator
    (depth : ℕ) (source target : EEPPortRole) :
    (thetaProfileArithmeticScaleRoleTransport depth source target :
        ThetaProfileOccurrenceHilbert depth →ₗ[ℂ]
          ThetaProfileOccurrenceHilbert depth).comp
        (authenticatedCrossRoleIncidenceLinear depth source) =
      authenticatedCrossRoleIncidenceLinear depth target := by
  apply LinearMap.ext
  intro state
  exact authenticatedCrossRoleIncidence_roleTransport_naturality
    depth source target state

/-!
The already proved integral AP square is exported here as the independent
topological half of the next gate.  This theorem does not identify it with
the analytic role square; that typed fusion is Gate K2.
-/
theorem integralAPCellularNaturality :
    CAPAPOrientedCellularChains.boundary2Integral *
        CAPAPOrientedCellularChains.substitution2Integral =
      CAPAPOrientedCellularChains.substitution1Integral *
        CAPAPOrientedCellularChains.boundary2Integral :=
  CAPAPOrientedCellularChains.boundary2Integral_substitution_chainMap

/-! ## Constructive K1 certificate -/

structure ClosedFormCrossRoleIncidenceK1Certificate : Prop where
  naturality :
    ∀ depth source target state,
      thetaProfileArithmeticScaleRoleTransport depth source target
          (authenticatedCrossRoleIncidenceLinear depth source state) =
        authenticatedCrossRoleIncidenceLinear depth target state
  apCellularNaturality :
    CAPAPOrientedCellularChains.boundary2Integral *
        CAPAPOrientedCellularChains.substitution2Integral =
      CAPAPOrientedCellularChains.substitution1Integral *
        CAPAPOrientedCellularChains.boundary2Integral
  physicalSeamRefinesByReversal :
    ∀ depth,
      CAPQECCPhysicalHBacktrackRefinement.negativeXRefinementPath depth =
        CAPQECCPhysicalHBacktrackRefinement.reverseDirectedWord
          (CAPQECCPhysicalHBacktrackRefinement.positiveXRefinementPath depth)

/-- Gate K1 is inhabited entirely from existing authenticated data. -/
theorem closedFormCrossRoleIncidenceK1Certificate :
    ClosedFormCrossRoleIncidenceK1Certificate where
  naturality :=
    authenticatedCrossRoleIncidence_roleTransport_naturality
  apCellularNaturality := integralAPCellularNaturality
  physicalSeamRefinesByReversal :=
    CAPQECCPhysicalHBacktrackRefinement.negativeXRefinementPath_eq_reverse

end

end NativeCanonicalEulerClosedFormCrossRoleIncidence
end AnalyticEEP
end HatHull
end EEPRH
