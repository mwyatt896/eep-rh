import EEPRH.AnalyticEEP.NativeEEPRoleLabelledHyperseam
import EEPRH.AnalyticEEP.NativeEulerCAPMixedCrossRoleScaleIncidenceExecution

/-!
# Finite acceptance gate for the role-labelled EEP hyperseam

This module linearizes the new typed hyperseam and compares it with the
already authenticated Fold tangent and mixed Fold-by-scale cell.  The purpose
is a strict conservativity audit: the new dependent syntax must prevent
ill-typed seams without silently adding a new arithmetic--scale law.

The audit proves that the two typed Fold tangent defects are exactly the two
coordinates of the existing cross-role boundary.  It also proves that adding
the canonical typed Fold witnesses does not change the old mixed-cell closure
condition.  Hence, at closed exterior and nonzero collar, typed mixed closure
is still equivalent to centeredness.  The typed refactor succeeds, but by
itself it cannot be the missing Green/passivity theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPRoleLabelledHyperseamFiniteGate

open scoped QuadraticAlgebra
open NativeEEPRoleLabelledHyperseam
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPMixedCrossRoleScaleIncidenceExecution
open NativeEulerCAPOccurrencePorts
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Typed tangent semantics -/

/-- A tangent value assigned to every named EEP role. -/
abbrev EEPTangentRoleState := EEPPortRole → PhaseScalar

/-- Read an existing five-coordinate junction variation in the named role
chart. -/
def tangentRoleStateOfVariation
    (variation : EulerCAPJunctionVariation) : EEPTangentRoleState
  | .prime => variation.prime
  | .archimedean => variation.archimedean
  | .pole => variation.pole
  | .collar => variation.collar
  | .boundary => variation.boundary

/-- Reconstruct the old junction variation from a named role state. -/
def variationOfTangentRoleState
    (state : EEPTangentRoleState) : EulerCAPJunctionVariation where
  prime := state .prime
  archimedean := state .archimedean
  pole := state .pole
  collar := state .collar
  boundary := state .boundary

@[simp]
theorem variationOfTangentRoleState_tangentRoleStateOfVariation
    (variation : EulerCAPJunctionVariation) :
    variationOfTangentRoleState
        (tangentRoleStateOfVariation variation) = variation := by
  cases variation
  rfl

@[simp]
theorem tangentRoleStateOfVariation_variationOfTangentRoleState
    (state : EEPTangentRoleState) :
    tangentRoleStateOfVariation
        (variationOfTangentRoleState state) = state := by
  funext role
  cases role <;> rfl

/-- Linearized defect of one typed atom.  Carry, hierarchy, and recovery
atoms have zero local Fold defect. -/
def typedHyperseamTangentDefect
    (cutoff : ℕ) (s : ℂ)
    (state : EEPTangentRoleState)
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) : PhaseScalar :=
  match atom with
  | .carry _ _ => 0
  | .foldPA _ =>
      state .collar -
        (junctionPrimeSource cutoff s * state .archimedean +
          junctionArchimedeanSource cutoff s * state .prime)
  | .foldOC _ =>
      state .boundary -
        (junctionCollarSource cutoff s * state .pole +
          junctionPoleSource cutoff s * state .collar)
  | .inflate _ _ => 0
  | .recover _ _ => 0

/-- The prime--Archimedean typed hyperseam is exactly coordinate zero of the
existing Fold tangent boundary. -/
@[simp]
theorem typedHyperseamTangentDefect_foldPA
    (cutoff : ℕ) (s : ℂ)
    (variation : EulerCAPJunctionVariation)
    (χ : Hat.Chirality) (occurrence : CAPOccurrence) :
    typedHyperseamTangentDefect cutoff s
        (tangentRoleStateOfVariation variation)
        (EEPAtomicHyperseam.foldPA (χ := χ) occurrence) =
      foldTangentDefect cutoff s variation 0 := by
  rfl

/-- The pole--collar typed hyperseam is exactly coordinate one of the
existing Fold tangent boundary. -/
@[simp]
theorem typedHyperseamTangentDefect_foldOC
    (cutoff : ℕ) (s : ℂ)
    (variation : EulerCAPJunctionVariation)
    (χ : Hat.Chirality) (occurrence : CAPOccurrence) :
    typedHyperseamTangentDefect cutoff s
        (tangentRoleStateOfVariation variation)
        (EEPAtomicHyperseam.foldOC (χ := χ) occurrence) =
      foldTangentDefect cutoff s variation 1 := by
  rfl

/-- Every Fold-generated tangent satisfies every typed atom. -/
theorem canonicalFoldTangent_typed_defect_zero
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar)
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    typedHyperseamTangentDefect cutoff s
      (tangentRoleStateOfVariation
        (canonicalFoldTangent cutoff s
          deltaPrime deltaArchimedean deltaPole)) atom = 0 := by
  cases atom <;>
    simp [typedHyperseamTangentDefect, tangentRoleStateOfVariation,
      canonicalFoldTangent]

/-! ## The canonical typed local Fold pair -/

/-- Both nonlinear Fold atoms at one authenticated occurrence and one depth. -/
structure CanonicalTypedFoldPair
    (depth : ℕ) (χ : Hat.Chirality) where
  occurrence : CAPOccurrence
  foldPA : EEPHyperseamAt depth χ [.prime, .archimedean] .collar
  foldOC : EEPHyperseamAt depth χ [.pole, .collar] .boundary
  foldPA_occurrence : foldPA.atom.occurrence = occurrence
  foldOC_occurrence : foldOC.atom.occurrence = occurrence

/-- The canonical pair exists at every real CAP occurrence. -/
def canonicalTypedFoldPair
    (depth : ℕ) (χ : Hat.Chirality)
    (occurrence : CAPOccurrence) : CanonicalTypedFoldPair depth χ where
  occurrence := occurrence
  foldPA := ⟨.foldPA occurrence⟩
  foldOC := ⟨.foldOC occurrence⟩
  foldPA_occurrence := rfl
  foldOC_occurrence := rfl

/-- Refinement preserves the two typed Fold witnesses and their common
authenticated occurrence. -/
def CanonicalTypedFoldPair.refine
    {depth : ℕ} {χ : Hat.Chirality}
    (pair : CanonicalTypedFoldPair depth χ) :
    CanonicalTypedFoldPair (depth + 1) χ where
  occurrence := pair.occurrence
  foldPA := pair.foldPA.refine
  foldOC := pair.foldOC.refine
  foldPA_occurrence := pair.foldPA_occurrence
  foldOC_occurrence := pair.foldOC_occurrence

@[simp]
theorem canonicalTypedFoldPair_refine
    (depth : ℕ) (χ : Hat.Chirality)
    (occurrence : CAPOccurrence) :
    (canonicalTypedFoldPair depth χ occurrence).refine =
      canonicalTypedFoldPair (depth + 1) χ occurrence := by
  rfl

/-! ## Exact finite closure comparison -/

/--
The old canonical mixed scale cell together with explicit well-typed Fold
witnesses.  The witnesses are required to inhabit the dependent EEP syntax;
the final conjunct is the actual geometric mixed-cell closure.
-/
def TypedCanonicalMixedScaleCellClosesAt
    (cutoff : ℕ) (point : SpectralPoint)
    (depth : ℕ) (χ : Hat.Chirality)
    (occurrence : CAPOccurrence) : Prop :=
  ∃ pair : CanonicalTypedFoldPair depth χ,
    pair.occurrence = occurrence ∧
    SatisfiesAtomicHyperseam
      (canonicalEEPRoleState cutoff (spectralPointComplex point))
      pair.foldPA.atom ∧
    SatisfiesAtomicHyperseam
      (canonicalEEPRoleState cutoff (spectralPointComplex point))
      pair.foldOC.atom ∧
    CanonicalMixedScaleCellClosesAt cutoff point occurrence

/-- Adding the dependent typed witnesses is conservative: it neither weakens
nor strengthens the existing mixed-cell closure condition. -/
theorem typedCanonicalMixedScaleCellClosesAt_iff_old
    (cutoff : ℕ) (point : SpectralPoint)
    (depth : ℕ) (χ : Hat.Chirality)
    (occurrence : CAPOccurrence) :
    TypedCanonicalMixedScaleCellClosesAt
        cutoff point depth χ occurrence ↔
      CanonicalMixedScaleCellClosesAt cutoff point occurrence := by
  constructor
  · rintro ⟨_pair, _hoccurrence, _hpa, _hoc, hcloses⟩
    exact hcloses
  · intro hcloses
    refine ⟨canonicalTypedFoldPair depth χ occurrence, rfl, ?_, ?_, hcloses⟩
    · exact canonicalEEPRoleState_satisfies cutoff
        (spectralPointComplex point) _
    · exact canonicalEEPRoleState_satisfies cutoff
        (spectralPointComplex point) _

/--
Finite acceptance result.  At closed exterior and nonzero collar, the
role-labelled typed refactor still closes exactly at the center.  Thus the
refactor authenticates syntax and preserves existing mathematics, but does
not independently derive the missing arithmetic--scale Green law.
-/
theorem typedCanonicalMixedScaleCellClosesAt_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (depth : ℕ) (χ : Hat.Chirality)
    (occurrence : CAPOccurrence)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    TypedCanonicalMixedScaleCellClosesAt
        cutoff point depth χ occurrence ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [typedCanonicalMixedScaleCellClosesAt_iff_old]
  exact canonicalMixedScaleCellClosesAt_iff_centered
    occurrence hboundary hcollar

end

end NativeEEPRoleLabelledHyperseamFiniteGate
end AnalyticEEP
end HatHull
end EEPRH
