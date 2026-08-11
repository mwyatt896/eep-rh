import EEPRH.AnalyticEEP.NativeEulerCAPScaleSeamGluing
import EEPRH.AnalyticEEP.NativeEulerCAPFoldTangent

/-!
# The authenticated cross-role scale-incidence complex

The published CAP occurrence carrier has five role-local copies.  This file
adds the missing *cross-role* boundary operator already implicit in the two
nonlinear Fold equations

`collar = archimedean * prime`,

`boundary = pole * collar`.

The operator is the exact Fold tangent.  It is authenticated occurrence by
occurrence: roles are coupled only when they carry the same published CAP
occurrence label.  No zero, centeredness, norm inequality, or RH premise
occurs in its construction.

The calculation also distinguishes two scale variations.

* Uniform hierarchy motion multiplies all five roles by the same infinitesimal
  coefficient `q`.
* Fold-compatible graded motion assigns arithmetic degrees `1,1,1,2,3` to
  prime, Archimedean, pole, collar, and boundary.

The graded motion is always a legal Fold tangent.  Uniform motion has exact
defects `-q * collar` and `-q * boundary`.  Thus, at a closed nonzero Euler
boundary with a nonzero collar, admitting the uniform hierarchy motion is
equivalent to the centered scale coefficient.  This isolates the precise
arithmetic--geometry intertwining theorem still needed from complete EEP
legality; it is not inserted into the incidence constructor.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPCrossRoleScaleIncidence

open scoped BigOperators QuadraticAlgebra
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPScaleCollarGreenFactorization
open NativeEulerCAPScaleSeamGluing
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Cross-role ports and the weighted cellular boundary -/

/-- Five ports of the nonlinear Euler Fold junction. -/
abbrev CrossRoleScalePort := Fin 5

/-- Two genuine inter-role junction cells: the prime--Archimedean Fold and
the pole--collar Fold. -/
abbrev CrossRoleScaleJunction := Fin 2

/-- A cross-role port authenticated by one actual published CAP occurrence.
All roles at a local junction must carry the same second component. -/
abbrev AuthenticatedCrossRoleScalePort :=
  CrossRoleScalePort × CAPOccurrence

/-- Coordinates of a Fold tangent in the role order
`prime, Archimedean, pole, collar, boundary`. -/
def variationCoordinates
    (variation : EulerCAPJunctionVariation) :
    CrossRoleScalePort → PhaseScalar :=
  ![
    variation.prime,
    variation.archimedean,
    variation.pole,
    variation.collar,
    variation.boundary
  ]

/-- Recover a junction variation from its five port coordinates. -/
def variationOfCoordinates
    (coordinates : CrossRoleScalePort → PhaseScalar) :
    EulerCAPJunctionVariation where
  prime := coordinates 0
  archimedean := coordinates 1
  pole := coordinates 2
  collar := coordinates 3
  boundary := coordinates 4

@[simp]
theorem variationOfCoordinates_variationCoordinates
    (variation : EulerCAPJunctionVariation) :
    variationOfCoordinates (variationCoordinates variation) = variation := by
  ext <;> rfl

/-- The weighted boundary map of the two cross-role Fold cells.  Its entries
are independently fixed by the canonical Euler source and the Leibniz rule. -/
def crossRoleScaleBoundaryLinear
    (cutoff : ℕ) (s : ℂ) :
    (CrossRoleScalePort → PhaseScalar) →ₗ[PhaseScalar]
      (CrossRoleScaleJunction → PhaseScalar) where
  toFun coordinates :=
    ![
      coordinates 3 -
        (junctionPrimeSource cutoff s * coordinates 1 +
          junctionArchimedeanSource cutoff s * coordinates 0),
      coordinates 4 -
        (junctionCollarSource cutoff s * coordinates 2 +
          junctionPoleSource cutoff s * coordinates 3)
    ]
  map_add' left right := by
    funext junction
    fin_cases junction <;> simp <;> ring
  map_smul' scalar coordinates := by
    funext junction
    fin_cases junction <;> simp <;> ring

/-- The cross-role boundary is exactly the already-proved Fold tangent
defect, now exposed as a genuine linear incidence operator. -/
theorem crossRoleScaleBoundaryLinear_variation
    (cutoff : ℕ) (s : ℂ)
    (variation : EulerCAPJunctionVariation) :
    crossRoleScaleBoundaryLinear cutoff s
        (variationCoordinates variation) =
      foldTangentDefect cutoff s variation := by
  funext junction
  fin_cases junction <;>
    rfl

/-! ## Occurrence authentication -/

/-- Lift a five-port variation to every genuine CAP occurrence while retaining
the role and occurrence labels. -/
def authenticatedCrossRoleVariation
    (variation : EulerCAPJunctionVariation) :
    AuthenticatedCrossRoleScalePort → PhaseScalar :=
  fun port => variationCoordinates variation port.1

/-- Apply the same weighted cross-role boundary at one authenticated
occurrence.  No role can be coupled to a differently labelled occurrence. -/
def authenticatedCrossRoleBoundaryAt
    (cutoff : ℕ) (s : ℂ)
    (state : AuthenticatedCrossRoleScalePort → PhaseScalar)
    (occurrence : CAPOccurrence) :
    CrossRoleScaleJunction → PhaseScalar :=
  crossRoleScaleBoundaryLinear cutoff s
    (fun role => state (role, occurrence))

/-- Authentication does not alter the local Fold boundary calculation. -/
theorem authenticatedCrossRoleBoundaryAt_variation
    (cutoff : ℕ) (s : ℂ)
    (variation : EulerCAPJunctionVariation)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff s
        (authenticatedCrossRoleVariation variation) occurrence =
      foldTangentDefect cutoff s variation := by
  exact crossRoleScaleBoundaryLinear_variation cutoff s variation

/-- Every canonical Fold tangent is locally divergence-free at every
authenticated CAP occurrence. -/
theorem authenticatedCanonicalFoldTangent_boundary_zero
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff s
        (authenticatedCrossRoleVariation
          (canonicalFoldTangent cutoff s
            deltaPrime deltaArchimedean deltaPole)) occurrence = 0 := by
  rw [authenticatedCrossRoleBoundaryAt_variation]
  exact canonicalFoldTangent_legal cutoff s
    deltaPrime deltaArchimedean deltaPole

/-! ## Uniform versus Fold-graded scale motion -/

/-- Move all five arithmetic roles by the same infinitesimal scale
coefficient.  This is the local analogue of the previously constructed
uniform Hilbert scale collar. -/
def uniformFoldScaleVariation
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    EulerCAPJunctionVariation where
  prime := q * junctionPrimeSource cutoff s
  archimedean := q * junctionArchimedeanSource cutoff s
  pole := q * junctionPoleSource cutoff s
  collar := q * junctionCollarSource cutoff s
  boundary := q * junctionBoundarySource cutoff s

/-- Uniform motion leaves one unmatched collar copy at the first Fold. -/
@[simp]
theorem uniformFoldScaleVariation_collar_defect
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    foldTangentDefect cutoff s
        (uniformFoldScaleVariation cutoff s q) 0 =
      -(q * junctionCollarSource cutoff s) := by
  simp [foldTangentDefect, uniformFoldScaleVariation,
    junctionCollarSource]
  ring

/-- Uniform motion leaves one unmatched boundary copy at the second Fold. -/
@[simp]
theorem uniformFoldScaleVariation_boundary_defect
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    foldTangentDefect cutoff s
        (uniformFoldScaleVariation cutoff s q) 1 =
      -(q * junctionBoundarySource cutoff s) := by
  simp [foldTangentDefect, uniformFoldScaleVariation,
    junctionBoundarySource]
  ring

/-- Exact admission condition for uniform scale motion. -/
theorem uniformFoldScaleVariation_legal_iff
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    SatisfiesFoldTangent cutoff s
        (uniformFoldScaleVariation cutoff s q) ↔
      q * junctionCollarSource cutoff s = 0 ∧
        q * junctionBoundarySource cutoff s = 0 := by
  constructor
  · intro hlegal
    have hcollar := congrFun hlegal 0
    have hboundary := congrFun hlegal 1
    rw [uniformFoldScaleVariation_collar_defect] at hcollar
    rw [uniformFoldScaleVariation_boundary_defect] at hboundary
    exact ⟨neg_eq_zero.mp hcollar, neg_eq_zero.mp hboundary⟩
  · rintro ⟨hcollar, hboundary⟩
    funext junction
    fin_cases junction
    · simpa using congrArg Neg.neg hcollar
    · simpa using congrArg Neg.neg hboundary

/-- Fold-compatible grading: the three primitive sources have degree one;
the collar and boundary automatically acquire degrees two and three. -/
def gradedFoldScaleVariation
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    EulerCAPJunctionVariation :=
  canonicalFoldTangent cutoff s
    (q * junctionPrimeSource cutoff s)
    (q * junctionArchimedeanSource cutoff s)
    (q * junctionPoleSource cutoff s)

/-- The degree-two collar is forced, not stipulated. -/
theorem gradedFoldScaleVariation_collar
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    (gradedFoldScaleVariation cutoff s q).collar =
      (q + q) * junctionCollarSource cutoff s := by
  simp [gradedFoldScaleVariation, junctionCollarSource]
  ring

/-- The degree-three boundary is forced by the second Fold. -/
theorem gradedFoldScaleVariation_boundary
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    (gradedFoldScaleVariation cutoff s q).boundary =
      (q + q + q) * junctionBoundarySource cutoff s := by
  simp [gradedFoldScaleVariation, junctionBoundarySource,
    junctionCollarSource]
  ring

/-- The Fold-graded motion is a legal cross-role current for every parameter
and every scale coefficient. -/
theorem gradedFoldScaleVariation_legal
    (cutoff : ℕ) (s : ℂ) (q : PhaseScalar) :
    SatisfiesFoldTangent cutoff s
      (gradedFoldScaleVariation cutoff s q) := by
  exact canonicalFoldTangent_legal cutoff s
    (q * junctionPrimeSource cutoff s)
    (q * junctionArchimedeanSource cutoff s)
    (q * junctionPoleSource cutoff s)

/-! ## The hierarchy coefficient and the exact centeredness boundary -/

/-- Native phase coefficient of the uniform signed hierarchy collar. -/
def hierarchyScaleCoefficient (point : SpectralPoint) : PhaseScalar :=
  phaseRealScale (1 - hierarchyMultiplier point)

/-- The hierarchy scale coefficient vanishes exactly on the center line. -/
theorem hierarchyScaleCoefficient_eq_zero_iff_centered
    (point : SpectralPoint) :
    hierarchyScaleCoefficient point = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · intro hzero
    have hre := congrArg phaseRe hzero
    have hdifference : 1 - hierarchyMultiplier point = 0 := by
      simpa [hierarchyScaleCoefficient, phaseRealScale,
        realToPhaseHom_apply] using hre
    have hmultiplier : hierarchyMultiplier point = 1 := by
      linarith
    exact
      (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
        point).mp hmultiplier
  · intro hcenter
    have hmultiplier : hierarchyMultiplier point = 1 :=
      (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
        point).mpr hcenter
    simp [hierarchyScaleCoefficient, hmultiplier,
      phaseRealScale, realToPhaseHom_apply]

/-- Uniform hierarchy variation of the actual finite Euler source. -/
def uniformHierarchyFoldVariation
    (cutoff : ℕ) (point : SpectralPoint) :
    EulerCAPJunctionVariation :=
  uniformFoldScaleVariation cutoff (spectralPointComplex point)
    (hierarchyScaleCoefficient point)

/-- At a closed exterior boundary, uniform Fold legality reduces exactly to
the remaining collar product. -/
theorem uniformHierarchyFoldVariation_legal_iff_collar_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    SatisfiesFoldTangent cutoff (spectralPointComplex point)
        (uniformHierarchyFoldVariation cutoff point) ↔
      hierarchyScaleCoefficient point *
        junctionCollarSource cutoff (spectralPointComplex point) = 0 := by
  rw [uniformHierarchyFoldVariation,
    uniformFoldScaleVariation_legal_iff]
  simp [hboundary]

/-- Therefore an admitted uniform hierarchy motion on a closed Euler state
with nonzero collar is centered.  The only additional hypothesis is precisely
that complete EEP scale transport is a legal tangent of its native Fold. -/
theorem centered_of_uniformHierarchyFoldAdmission
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0)
    (hadmit : SatisfiesFoldTangent cutoff
      (spectralPointComplex point)
      (uniformHierarchyFoldVariation cutoff point)) :
    point.1 = (1 / 2 : ℝ) := by
  have hproduct :
      hierarchyScaleCoefficient point *
          junctionCollarSource cutoff (spectralPointComplex point) = 0 :=
    (uniformHierarchyFoldVariation_legal_iff_collar_zero hboundary).mp hadmit
  have hcoefficient : hierarchyScaleCoefficient point = 0 := by
    rcases mul_eq_zero.mp hproduct with h | h
    · exact h
    · exact (hcollar h).elim
  exact (hierarchyScaleCoefficient_eq_zero_iff_centered point).mp
    hcoefficient

/-- With a closed exterior and nonzero collar, the requested uniform
hierarchy/Fold compatibility is not weaker than centeredness: it is exactly
centeredness.  This is the local cross-role form of the remaining admission
boundary. -/
theorem uniformHierarchyFoldAdmission_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    SatisfiesFoldTangent cutoff (spectralPointComplex point)
        (uniformHierarchyFoldVariation cutoff point) ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · exact centered_of_uniformHierarchyFoldAdmission
      hboundary hcollar
  · intro hcenter
    rw [uniformHierarchyFoldVariation_legal_iff_collar_zero hboundary]
    have hcoefficient : hierarchyScaleCoefficient point = 0 :=
      (hierarchyScaleCoefficient_eq_zero_iff_centered point).mpr hcenter
    rw [hcoefficient, zero_mul]

/-- The same equivalence holds occurrence by occurrence in the authenticated
cross-role complex. -/
theorem authenticatedUniformHierarchy_boundary_zero_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (occurrence : CAPOccurrence)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (authenticatedCrossRoleVariation
          (uniformHierarchyFoldVariation cutoff point)) occurrence = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [authenticatedCrossRoleBoundaryAt_variation]
  exact uniformHierarchyFoldAdmission_iff_centered hboundary hcollar

end

end NativeEulerCAPCrossRoleScaleIncidence
end AnalyticEEP
end HatHull
end EEPRH
