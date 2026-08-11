import EEPRH.AnalyticEEP.NativeCanonicalEulerClosedFormCrossRoleIncidence

/-!
# Structural AP/role commutation for the closed-form incidence map

This file implements Wave 83, Gate K2 on the complete authenticated
pre-Fourier AP face carrier.  The topological substitution is the integral
twenty-four-face map `S₂` constructed from the twenty-two typed CAP source
occurrences.  The role-side substitution is its unitary character twist.

For one arithmetic role `role`, put

`χ_role(face) = ζ₆ ^ (residualDegree(role) * face.orientation)`.

The source-aware incidence map is the pointwise natural transformation

`J_role(f)(face) = χ_role(face) • j₀(f(face))`,

where `j₀` is the already proved fixed cross-role source injection.  The
role transport from a parent face to a child face is the quotient character

`τ_role(child,parent) = χ_role(child) * star χ_role(parent)`.

The load-bearing theorem proves, as an equality of linear maps,

`J_role ∘ S₂ = T_role ∘ J_role`.

Every coefficient and orientation sign of `S₂` remains literal.  No
spectral parameter, scalar correction, Xi value, zero test, admission
premise, desired Green sign, critical-line law, or RH theorem occurs here.

This is the full oriented AP cellular K2 square.  Restriction to a physical
collared-Hat subcomplex requires an independently authenticated invariant
collar inclusion; this file does not manufacture that inclusion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation

open scoped BigOperators
open NativeArithmeticScaleIncidenceCell
open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerClosedFormCrossRoleIncidence
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeContinuousThetaCAPHilbertCarrier
open NativeEEPRoleLabelledHyperseam
open CAPAPOrientedCellularChains

noncomputable section

/-! ## The complete source and role face states -/

/-- A complete profile is attached to each of the twenty-four oriented AP
faces.  No face or orientation sector is quotiented out. -/
abbrev APFaceSourceProfileState :=
  OrientedFaceGenerator → ContinuousThetaCAPCoefficientHilbert

/-- The role-side state has the same complete carrier.  The different name
records which side of the naturality square it occupies. -/
abbrev APFaceRoleProfileState :=
  OrientedFaceGenerator → ContinuousThetaCAPCoefficientHilbert

/-! ## Closed-form face character and unitary quotient -/

/-- Sixfold role/orientation character on one oriented AP face. -/
def apFaceRoleCharacter
    (role : EEPPortRole) (face : OrientedFaceGenerator) : ℂ :=
  complexCAPSixthRoot ^
    (eepRoleResidualScaleDegree role * face.2.1)

@[simp]
theorem norm_apFaceRoleCharacter
    (role : EEPPortRole) (face : OrientedFaceGenerator) :
    ‖apFaceRoleCharacter role face‖ = 1 := by
  unfold apFaceRoleCharacter
  rw [norm_pow, norm_complexCAPSixthRoot, one_pow]

/-- Unitary phase transition from one oriented parent face to one child
face.  It is a quotient of characters, not an adjustable scalar. -/
def apFaceRoleTransitionPhase
    (role : EEPPortRole)
    (child parent : OrientedFaceGenerator) : ℂ :=
  apFaceRoleCharacter role child *
    star (apFaceRoleCharacter role parent)

@[simp]
theorem norm_apFaceRoleTransitionPhase
    (role : EEPPortRole)
    (child parent : OrientedFaceGenerator) :
    ‖apFaceRoleTransitionPhase role child parent‖ = 1 := by
  unfold apFaceRoleTransitionPhase
  rw [norm_mul, norm_apFaceRoleCharacter, norm_star,
    norm_apFaceRoleCharacter, one_mul]

/-! ## The two stationary substitution operators -/

/-- Complex coefficient of the authenticated integral face substitution.
The cast changes coefficient ring only; it does not alter any orientation
sign or occurrence multiplicity. -/
def apFaceSubstitutionCoefficient
    (child parent : OrientedFaceGenerator) : ℂ :=
  (substitution2Integral child parent : ℂ)

/-- Topological inflation `S₂` on complete source-profile face states. -/
def apFaceTopologicalInflationLinear :
    APFaceSourceProfileState →ₗ[ℂ] APFaceSourceProfileState where
  toFun state child :=
    ∑ parent : OrientedFaceGenerator,
      apFaceSubstitutionCoefficient child parent • state parent
  map_add' left right := by
    funext child
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext child
    change
      (∑ parent : OrientedFaceGenerator,
          apFaceSubstitutionCoefficient child parent •
            (scalar • state parent)) =
        scalar •
          ∑ parent : OrientedFaceGenerator,
            apFaceSubstitutionCoefficient child parent • state parent
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro parent _
    simp only [smul_smul]
    congr 1
    ring

@[simp]
theorem apFaceTopologicalInflationLinear_apply
    (state : APFaceSourceProfileState)
    (child : OrientedFaceGenerator) :
    apFaceTopologicalInflationLinear state child =
      ∑ parent : OrientedFaceGenerator,
        apFaceSubstitutionCoefficient child parent • state parent :=
  rfl

/-- The role-side substitution `T_role`: the exact integral occurrence
coefficient multiplied by the forced unitary parent-to-child phase. -/
def apFaceRoleTransportLinear
    (role : EEPPortRole) :
    APFaceRoleProfileState →ₗ[ℂ] APFaceRoleProfileState where
  toFun state child :=
    ∑ parent : OrientedFaceGenerator,
      (apFaceSubstitutionCoefficient child parent *
          apFaceRoleTransitionPhase role child parent) •
        state parent
  map_add' left right := by
    funext child
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext child
    change
      (∑ parent : OrientedFaceGenerator,
          (apFaceSubstitutionCoefficient child parent *
              apFaceRoleTransitionPhase role child parent) •
            (scalar • state parent)) =
        scalar •
          ∑ parent : OrientedFaceGenerator,
            (apFaceSubstitutionCoefficient child parent *
                apFaceRoleTransitionPhase role child parent) •
              state parent
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro parent _
    simp only [smul_smul]
    congr 1
    ring

@[simp]
theorem apFaceRoleTransportLinear_apply
    (role : EEPPortRole)
    (state : APFaceRoleProfileState)
    (child : OrientedFaceGenerator) :
    apFaceRoleTransportLinear role state child =
      ∑ parent : OrientedFaceGenerator,
        (apFaceSubstitutionCoefficient child parent *
            apFaceRoleTransitionPhase role child parent) •
          state parent :=
  rfl

/-! ## The source-aware incidence natural transformation -/

/-- Closed-form incidence on the full AP face carrier.  It applies the same
fixed source morphism `j₀` on every face and twists only by the forced
sixfold role/orientation character. -/
def apFaceCrossRoleIncidenceLinear
    (role : EEPPortRole) :
    APFaceSourceProfileState →ₗ[ℂ] APFaceRoleProfileState where
  toFun state face :=
    apFaceRoleCharacter role face •
      crossRoleSourceInjectionProfileCLM (state face)
  map_add' left right := by
    funext face
    simp [map_add, smul_add]
  map_smul' scalar state := by
    funext face
    simp [map_smul, smul_smul, mul_comm]

@[simp]
theorem apFaceCrossRoleIncidenceLinear_apply
    (role : EEPPortRole)
    (state : APFaceSourceProfileState)
    (face : OrientedFaceGenerator) :
    apFaceCrossRoleIncidenceLinear role state face =
      apFaceRoleCharacter role face •
        crossRoleSourceInjectionProfileCLM (state face) :=
  rfl

/-! ## Gate K2: structural commutation -/

/-- The parent character cancels its conjugate in the quotient phase. -/
theorem star_apFaceRoleCharacter_mul_self
    (role : EEPPortRole) (face : OrientedFaceGenerator) :
    star (apFaceRoleCharacter role face) *
        apFaceRoleCharacter role face = 1 := by
  rw [show star (apFaceRoleCharacter role face) =
      starRingEnd ℂ (apFaceRoleCharacter role face) by rfl]
  rw [Complex.conj_mul', norm_apFaceRoleCharacter]
  norm_num

/--
Gate K2, pointwise form:

`J_inc(S₂ state) = T_role(J_inc state)`.

The proof distributes the fixed linear source morphism across the finite
authenticated substitution sum.  The only cancellation is the unitary
character identity `star χ * χ = 1`; integral AP signs remain inside the
unchanged `substitution2Integral` coefficient.
-/
theorem apFaceCrossRoleIncidence_substitution_naturality
    (role : EEPPortRole)
    (state : APFaceSourceProfileState) :
    apFaceCrossRoleIncidenceLinear role
        (apFaceTopologicalInflationLinear state) =
      apFaceRoleTransportLinear role
        (apFaceCrossRoleIncidenceLinear role state) := by
  funext child
  change
    apFaceRoleCharacter role child •
        crossRoleSourceInjectionProfileCLM
          (∑ parent : OrientedFaceGenerator,
            apFaceSubstitutionCoefficient child parent • state parent) =
      ∑ parent : OrientedFaceGenerator,
        (apFaceSubstitutionCoefficient child parent *
            apFaceRoleTransitionPhase role child parent) •
          (apFaceRoleCharacter role parent •
            crossRoleSourceInjectionProfileCLM (state parent))
  rw [map_sum]
  simp_rw [map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro parent _
  rw [smul_smul, smul_smul]
  congr 1
  unfold apFaceRoleTransitionPhase
  calc
    apFaceRoleCharacter role child *
        apFaceSubstitutionCoefficient child parent =
        apFaceSubstitutionCoefficient child parent *
          apFaceRoleCharacter role child * 1 := by ring
    _ = apFaceSubstitutionCoefficient child parent *
          apFaceRoleCharacter role child *
            (star (apFaceRoleCharacter role parent) *
              apFaceRoleCharacter role parent) := by
          rw [star_apFaceRoleCharacter_mul_self]
    _ = apFaceSubstitutionCoefficient child parent *
          (apFaceRoleCharacter role child *
            star (apFaceRoleCharacter role parent)) *
          apFaceRoleCharacter role parent := by ring

/-- Operator form of the Gate K2 commuting square. -/
theorem apFaceCrossRoleIncidence_substitution_naturality_operator
    (role : EEPPortRole) :
    (apFaceCrossRoleIncidenceLinear role).comp
        apFaceTopologicalInflationLinear =
      (apFaceRoleTransportLinear role).comp
        (apFaceCrossRoleIncidenceLinear role) := by
  apply LinearMap.ext
  intro state
  exact apFaceCrossRoleIncidence_substitution_naturality role state

/-! ## Exact structural certificate -/

structure ClosedFormCrossRoleStructuralK2Certificate : Prop where
  sourceAwareCommutation :
    ∀ role,
      (apFaceCrossRoleIncidenceLinear role).comp
          apFaceTopologicalInflationLinear =
        (apFaceRoleTransportLinear role).comp
          (apFaceCrossRoleIncidenceLinear role)
  integralCellularCommutation :
    boundary2Integral * substitution2Integral =
      substitution1Integral * boundary2Integral
  transitionIsUnitary :
    ∀ role child parent,
      ‖apFaceRoleTransitionPhase role child parent‖ = 1

/-- Gate K2 on the complete oriented AP carrier is inhabited without any
parameter or spectral hypothesis. -/
theorem closedFormCrossRoleStructuralK2Certificate :
    ClosedFormCrossRoleStructuralK2Certificate where
  sourceAwareCommutation :=
    apFaceCrossRoleIncidence_substitution_naturality_operator
  integralCellularCommutation :=
    boundary2Integral_substitution_chainMap
  transitionIsUnitary :=
    norm_apFaceRoleTransitionPhase

end

end NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation
end AnalyticEEP
end HatHull
end EEPRH
