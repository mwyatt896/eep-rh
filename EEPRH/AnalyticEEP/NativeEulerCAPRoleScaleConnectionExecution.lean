import EEPRH.AnalyticEEP.NativeEEPRoleLabelledHyperseamFiniteGate
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedThetaRouter
import EEPRH.AnalyticEEP.NativeCanonicalEulerPolarizedCAPRefinementGreenAudit

/-!
# Execution of the authenticated role--scale connection gate

The proposed repair asks for a local operator which changes arithmetic role
and hierarchy scale at the same time.  This file performs the finite symbolic
gate before any Xi zero, passivity statement, or RH predicate is used.

There are two logically distinct results.

1. The existing typed EEP syntax contains role-changing Fold atoms and
   scale-changing inflation/recovery atoms, but no atom does both at once.
2. The canonical diagonal connection obtained by differentiating the two
   native Folds can nevertheless be written explicitly and authenticated by
   one CAP occurrence.  Its four diagonal paths are

   `prime -> collar`, `Archimedean -> collar`,
   `pole -> boundary`, and `collar -> boundary`.

The decisive audit is that this canonical diagonal connection is exactly the
already constructed Fold tangent.  On the theta source it is exactly the
existing multiplicative theta Fold variation.  Hence its Fold coboundary is
zero and a closed theta annulus has zero exterior variation.  It does not
create the nonzero hierarchy Green memory missing from ordinary isometric
refinement.

Thus this module constructs and authenticates the natural candidate rather
than hiding it behind an existence field.  It also proves why that candidate
does not supply a new Xi factorization: the genuinely new datum would have to
be an additional role--scale primitive, not a repackaging of Fold
differentiation or ordinary refinement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPRoleScaleConnectionExecution

open scoped QuadraticAlgebra
open NativeArithmeticScaleIncidenceCell
open NativeCanonicalEulerPolarizedCAPRefinementGreenAudit
open NativeCriticalStripDependency
open NativeEEPRoleLabelledHyperseam
open NativeEEPRoleLabelledHyperseamFiniteGate
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPThetaTailGluing
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Exhaustion of the present typed atomic syntax -/

/-- Existing atoms which genuinely change an arithmetic role. -/
def ExistingAtomChangesRole
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) : Prop :=
  match atom with
  | .foldPA _ => True
  | .foldOC _ => True
  | _ => False

/-- Existing atoms which genuinely move through the hierarchy. -/
def ExistingAtomChangesScale
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) : Prop :=
  match atom with
  | .inflate _ _ => True
  | .recover _ _ => True
  | _ => False

/-- No currently authenticated atomic constructor changes role and scale at
the same time.  This is a type-level fact, not a numerical audit. -/
theorem existingAtom_not_changesRole_and_changesScale
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    ¬ (ExistingAtomChangesRole atom ∧ ExistingAtomChangesScale atom) := by
  cases atom <;> simp [ExistingAtomChangesRole, ExistingAtomChangesScale]

/-! ## The four Fold-derived diagonal paths -/

/-- The only four directed cross-role paths present in the derivative of the
two native nonlinear Folds. -/
inductive FoldDiagonalKind where
  | primeToCollar
  | archimedeanToCollar
  | poleToBoundary
  | collarToBoundary
  deriving DecidableEq, Repr

/-- Source role of a Fold-derived diagonal path. -/
def FoldDiagonalKind.source : FoldDiagonalKind → EEPPortRole
  | .primeToCollar => .prime
  | .archimedeanToCollar => .archimedean
  | .poleToBoundary => .pole
  | .collarToBoundary => .collar

/-- Target role of a Fold-derived diagonal path. -/
def FoldDiagonalKind.target : FoldDiagonalKind → EEPPortRole
  | .primeToCollar => .collar
  | .archimedeanToCollar => .collar
  | .poleToBoundary => .boundary
  | .collarToBoundary => .boundary

/-- Every diagonal path genuinely changes the arithmetic role. -/
theorem FoldDiagonalKind.source_ne_target
    (kind : FoldDiagonalKind) : kind.source ≠ kind.target := by
  cases kind <;> decide

/-- A diagonal role--scale path authenticated by one published CAP
occurrence and one hierarchy depth. -/
structure AuthenticatedFoldDiagonal where
  depth : ℕ
  kind : FoldDiagonalKind
  occurrence : CAPOccurrence

/-- The diagonal path begins at its source role at the recorded depth. -/
def AuthenticatedFoldDiagonal.sourceAddress
    (diagonal : AuthenticatedFoldDiagonal) : ℕ × EEPPortRole :=
  (diagonal.depth, diagonal.kind.source)

/-- The diagonal path ends at its target role one hierarchy step later. -/
def AuthenticatedFoldDiagonal.targetAddress
    (diagonal : AuthenticatedFoldDiagonal) : ℕ × EEPPortRole :=
  (diagonal.depth + 1, diagonal.kind.target)

/-- A diagonal connection changes both depth and role. -/
theorem authenticatedFoldDiagonal_changes_depth_and_role
    (diagonal : AuthenticatedFoldDiagonal) :
    diagonal.sourceAddress.1 ≠ diagonal.targetAddress.1 ∧
      diagonal.sourceAddress.2 ≠ diagonal.targetAddress.2 := by
  constructor
  · simp [AuthenticatedFoldDiagonal.sourceAddress,
      AuthenticatedFoldDiagonal.targetAddress]
  · exact diagonal.kind.source_ne_target

/-! ## Universal derivative connection -/

/-- A primitive tangent variation has independent values only on the three
source roles. -/
def primitiveRoleVariation
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) : EEPRoleState
  | .prime => deltaPrime
  | .archimedean => deltaArchimedean
  | .pole => deltaPole
  | .collar => 0
  | .boundary => 0

/-- Contribution of one Fold-derived diagonal path.  The formula is
parameter independent: `base` and `delta` are inputs, and no spectral
predicate occurs in the rule. -/
def foldDiagonalContribution
    (base delta : EEPRoleState) : FoldDiagonalKind → PhaseScalar
  | .primeToCollar => base .archimedean * delta .prime
  | .archimedeanToCollar => base .prime * delta .archimedean
  | .poleToBoundary => base .collar * delta .pole
  | .collarToBoundary =>
      base .pole *
        (base .prime * delta .archimedean +
          base .archimedean * delta .prime)

/-- Sum of the four diagonal contributions in their two composite output
roles. -/
def foldDiagonalCurrent
    (base delta : EEPRoleState) : EEPRoleState
  | .prime => 0
  | .archimedean => 0
  | .pole => 0
  | .collar =>
      foldDiagonalContribution base delta .primeToCollar +
        foldDiagonalContribution base delta .archimedeanToCollar
  | .boundary =>
      foldDiagonalContribution base delta .poleToBoundary +
        foldDiagonalContribution base delta .collarToBoundary

/-- Complete role--scale connection: source channels are carried and the
two composite channels are supplied by the four diagonal paths. -/
def roleScaleConnectionCurrent
    (base delta : EEPRoleState) : EEPRoleState
  | .prime => delta .prime
  | .archimedean => delta .archimedean
  | .pole => delta .pole
  | .collar => foldDiagonalCurrent base delta .collar
  | .boundary => foldDiagonalCurrent base delta .boundary

/-- Canonical finite Euler base state inserted only after the universal
connection has been defined. -/
def canonicalRoleScaleConnectionCurrent
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) : EEPRoleState :=
  roleScaleConnectionCurrent (canonicalEEPRoleState cutoff s)
    (primitiveRoleVariation deltaPrime deltaArchimedean deltaPole)

/-- The apparently new diagonal connection is exactly the existing Fold
tangent, coordinate for coordinate. -/
theorem canonicalRoleScaleConnectionCurrent_eq_foldTangent
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
    canonicalRoleScaleConnectionCurrent cutoff s
        deltaPrime deltaArchimedean deltaPole =
      tangentRoleStateOfVariation
        (canonicalFoldTangent cutoff s
          deltaPrime deltaArchimedean deltaPole) := by
  funext role
  cases role <;>
    simp [canonicalRoleScaleConnectionCurrent,
      roleScaleConnectionCurrent, foldDiagonalCurrent,
      foldDiagonalContribution, primitiveRoleVariation,
      canonicalEEPRoleState, tangentRoleStateOfVariation,
      canonicalFoldTangent, junctionCollarSource] <;>
    ring

/-! ## Occurrence authentication and local closure -/

/-- Lift the canonical role--scale connection to every actual CAP occurrence.
The same occurrence labels every role in a local junction. -/
def authenticatedCanonicalRoleScaleConnection
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
    ArithmeticScaleFace → PhaseScalar :=
  fun face =>
    canonicalRoleScaleConnectionCurrent cutoff s
      deltaPrime deltaArchimedean deltaPole
      (eepPortRoleOfCellKind face.1)

/-- The occurrence-authenticated connection is the existing authenticated
Fold tangent state. -/
theorem authenticatedCanonicalRoleScaleConnection_eq_faceState
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
    authenticatedCanonicalRoleScaleConnection cutoff s
        deltaPrime deltaArchimedean deltaPole =
      arithmeticScaleFaceState
        (canonicalFoldTangent cutoff s
          deltaPrime deltaArchimedean deltaPole) := by
  funext face
  rcases face with ⟨role, occurrence⟩
  fin_cases role <;>
    simp [authenticatedCanonicalRoleScaleConnection,
      arithmeticScaleFaceState, authenticatedCrossRoleVariation,
      variationCoordinates, eepPortRoleOfCellKind,
      canonicalRoleScaleConnectionCurrent_eq_foldTangent,
      tangentRoleStateOfVariation]

/-- Therefore the natural role--scale connection is a Fold cocycle at every
authenticated occurrence. -/
theorem authenticatedCanonicalRoleScaleConnection_coboundary_zero
    (cutoff : ℕ) (s : ℂ)
    (deltaPrime deltaArchimedean deltaPole : PhaseScalar) :
    arithmeticScaleFoldCoboundary cutoff s
        (authenticatedCanonicalRoleScaleConnection cutoff s
          deltaPrime deltaArchimedean deltaPole) = 0 := by
  rw [authenticatedCanonicalRoleScaleConnection_eq_faceState]
  funext cell
  rw [arithmeticScaleFoldCoboundary_faceState]
  exact congrFun
    (canonicalFoldTangent_legal cutoff s
      deltaPrime deltaArchimedean deltaPole) cell.1

/-! ## Canonical theta specialization -/

/-- Primitive source variation carried by a theta annulus. -/
def thetaPrimitiveRoleVariation
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) : EEPRoleState :=
  primitiveRoleVariation
    (phaseRealScale annulus.coarse *
      junctionPrimeSource cutoff (spectralPointComplex point))
    (-(phaseRealScale annulus.reflectedFine) *
      junctionArchimedeanSource cutoff (spectralPointComplex point))
    (-(phaseRealScale annulus.neutral) *
      junctionPoleSource cutoff (spectralPointComplex point))

/-- Specializing the universal diagonal connection to the canonical Euler
base and theta source gives exactly the previously constructed
multiplicative theta Fold variation. -/
theorem roleScaleConnection_theta_eq_multiplicativeFoldVariation
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) :
    roleScaleConnectionCurrent
        (canonicalEEPRoleState cutoff (spectralPointComplex point))
        (thetaPrimitiveRoleVariation cutoff point annulus) =
      tangentRoleStateOfVariation
        (thetaCAPMultiplicativeFoldVariation cutoff point annulus) := by
  funext role
  cases role <;>
    simp [roleScaleConnectionCurrent, foldDiagonalCurrent,
      foldDiagonalContribution, thetaPrimitiveRoleVariation,
      primitiveRoleVariation, canonicalEEPRoleState,
      tangentRoleStateOfVariation,
      thetaCAPMultiplicativeFoldVariation, canonicalFoldTangent,
      junctionCollarSource] <;>
    ring

/-- A closed theta annulus makes the exterior coordinate of the natural
diagonal connection vanish.  The connection is therefore the old closed
theta/Fold router rather than a new nonzero Green boundary. -/
theorem roleScaleConnection_theta_boundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (hclosed : annulus.netBoundary = 0) :
    roleScaleConnectionCurrent
        (canonicalEEPRoleState cutoff (spectralPointComplex point))
        (thetaPrimitiveRoleVariation cutoff point annulus) (.boundary) = 0 := by
  rw [roleScaleConnection_theta_eq_multiplicativeFoldVariation]
  exact thetaCAPMultiplicativeFoldVariation_boundary
    cutoff point annulus hclosed

/-! ## Bundled execution result -/

/-- The natural authenticated cross-role/scale candidate exists and is
nontrivially typed, but its arithmetic action is exactly the old Fold
tangent and its closed theta exterior is zero.  Ordinary refinement still
has zero Green increment.  Hence this candidate does not furnish the missing
nonzero Xi-controlled hierarchy flux. -/
theorem naturalRoleScaleConnectionExecution
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (hclosed : annulus.netBoundary = 0)
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (authenticatedCanonicalRoleScaleConnection cutoff
          (spectralPointComplex point)
          ((thetaPrimitiveRoleVariation cutoff point annulus) .prime)
          ((thetaPrimitiveRoleVariation cutoff point annulus) .archimedean)
          ((thetaPrimitiveRoleVariation cutoff point annulus) .pole)) = 0 ∧
      roleScaleConnectionCurrent
          (canonicalEEPRoleState cutoff (spectralPointComplex point))
          (thetaPrimitiveRoleVariation cutoff point annulus) (.boundary) = 0 ∧
      finitePrimitiveRefinementGreenIncrement
          depth role radius a alpha = 0 := by
  refine ⟨?_, roleScaleConnection_theta_boundary_zero
    cutoff point annulus hclosed, ?_⟩
  · exact authenticatedCanonicalRoleScaleConnection_coboundary_zero
      cutoff (spectralPointComplex point)
      ((thetaPrimitiveRoleVariation cutoff point annulus) .prime)
      ((thetaPrimitiveRoleVariation cutoff point annulus) .archimedean)
      ((thetaPrimitiveRoleVariation cutoff point annulus) .pole)
  · exact finitePrimitiveRefinementGreenIncrement_zero
      depth role radius a alpha

end

end NativeEulerCAPRoleScaleConnectionExecution
end AnalyticEEP
end HatHull
end EEPRH
