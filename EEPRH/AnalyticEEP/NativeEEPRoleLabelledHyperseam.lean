import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedRoleOccurrenceRouting
import EEPRH.AnalyticEEP.NativeEulerCAPCrossRoleScaleIncidence
import EEPRH.HatChirality

/-!
# Role-labelled typed EEP hyperseams

This module performs the first dependency inversion required after the
geometry-only seam-connection no-go theorem.  The existing carrier is a free
function on `EulerCAPCellKind × CAPOccurrence`; its arithmetic role and its
geometric occurrence can therefore be separated.  Here the role becomes a
type index and the only inter-role primitives are the two native nonlinear
Fold signatures

`(prime, Archimedean) => collar`,

`(pole, collar) => boundary`.

Every primitive contains an authenticated CAP occurrence.  Illegal role
combinations have no constructor.  Forgetting the indices recovers genuine
CAP occurrence data, while arithmetic evaluation recovers the already-proved
finite Euler--CAP Fold junction.  No Xi zero, centeredness, passivity, norm
defect, or RH statement occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPRoleLabelledHyperseam

open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Named roles and their existing finite coordinates -/

/-- The five arithmetic roles of the native Euler--CAP junction. -/
inductive EEPPortRole where
  | prime
  | archimedean
  | pole
  | collar
  | boundary
  deriving DecidableEq, Repr

namespace EEPPortRole

/-- Existing finite role coordinate used by the proved junction modules. -/
def cellKind : EEPPortRole → EulerCAPCellKind
  | .prime => primeCell
  | .archimedean => archimedeanCell
  | .pole => poleCell
  | .collar => collarCell
  | .boundary => boundaryCell

/-- Native reciprocal/expanding channel selected by the typed junction. -/
def channel : EEPPortRole → Fin 2
  | .prime => 1
  | .archimedean => 1
  | .pole => 1
  | .collar => 1
  | .boundary => 0

@[simp] theorem cellKind_prime : cellKind .prime = primeCell := rfl
@[simp] theorem cellKind_archimedean :
    cellKind .archimedean = archimedeanCell := rfl
@[simp] theorem cellKind_pole : cellKind .pole = poleCell := rfl
@[simp] theorem cellKind_collar : cellKind .collar = collarCell := rfl
@[simp] theorem cellKind_boundary : cellKind .boundary = boundaryCell := rfl

@[simp] theorem channel_prime : channel .prime = 1 := rfl
@[simp] theorem channel_archimedean : channel .archimedean = 1 := rfl
@[simp] theorem channel_pole : channel .pole = 1 := rfl
@[simp] theorem channel_collar : channel .collar = 1 := rfl
@[simp] theorem channel_boundary : channel .boundary = 0 := rfl

end EEPPortRole

/-! ## Dependent authenticated ports -/

/--
An authenticated EEP port.  Arithmetic role and handedness are indices,
not mutable fields.  The occurrence carries the published parent, child
slot, sixfold orientation, and CAP displacement data.
-/
structure TypedEEPPort
    (χ : Hat.Chirality) (role : EEPPortRole) where
  occurrence : CAPOccurrence

namespace TypedEEPPort

/-- Parent metatile of a typed port. -/
def parent
    {χ : Hat.Chirality} {role : EEPPortRole}
    (port : TypedEEPPort χ role) : MetaTile :=
  port.occurrence.parent

/-- Child metatile of a typed port. -/
def child
    {χ : Hat.Chirality} {role : EEPPortRole}
    (port : TypedEEPPort χ role) : MetaTile :=
  port.occurrence.child

/-- Authenticated sixfold orientation of a typed port. -/
def orientation
    {χ : Hat.Chirality} {role : EEPPortRole}
    (port : TypedEEPPort χ role) : Fin 6 :=
  port.occurrence.orientation

/-- Reflection changes only the superselection index.  The local CAP
occurrence remains the same source-authenticated combinatorial occurrence;
its geometric interpretation is read in the reflected sector. -/
def reflect
    {χ : Hat.Chirality} {role : EEPPortRole}
    (port : TypedEEPPort χ role) :
    TypedEEPPort (Hat.Chirality.flip χ) role :=
  ⟨port.occurrence⟩

theorem reflect_reflect_heq
    {χ : Hat.Chirality} {role : EEPPortRole}
    (port : TypedEEPPort χ role) :
    HEq (reflect (reflect port)) port := by
  cases χ <;> cases port <;> rfl

end TypedEEPPort

/-! ## The legal atomic hyperseams -/

/--
Typed local EEP cells.  This is a hyperseam rather than a unary edge:
the two Fold atoms have two inputs and one output.  All constructors carry
one actual CAP occurrence, forcing every input and output of a local Fold to
share the same authenticated geometric address.
-/
inductive EEPAtomicHyperseam
    (χ : Hat.Chirality) : List EEPPortRole → EEPPortRole → Type
  | carry (role : EEPPortRole) (occurrence : CAPOccurrence) :
      EEPAtomicHyperseam χ [role] role
  | foldPA (occurrence : CAPOccurrence) :
      EEPAtomicHyperseam χ [.prime, .archimedean] .collar
  | foldOC (occurrence : CAPOccurrence) :
      EEPAtomicHyperseam χ [.pole, .collar] .boundary
  | inflate (role : EEPPortRole) (occurrence : CAPOccurrence) :
      EEPAtomicHyperseam χ [role] role
  | recover (role : EEPPortRole) (occurrence : CAPOccurrence) :
      EEPAtomicHyperseam χ [role] role

namespace EEPAtomicHyperseam

/-- Every atom retains its authenticated occurrence. -/
def occurrence
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) : CAPOccurrence :=
  match atom with
  | .carry _ occurrence => occurrence
  | .foldPA occurrence => occurrence
  | .foldOC occurrence => occurrence
  | .inflate _ occurrence => occurrence
  | .recover _ occurrence => occurrence

/-- Forget arithmetic roles and retain the genuine CAP signature. -/
def geometryProjection
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) : MetaTile × Fin 6 :=
  occurrenceSignature atom.occurrence

/-- Reflection maps every legal constructor to the same typed constructor in
the opposite chirality sector. -/
def reflect
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    EEPAtomicHyperseam (Hat.Chirality.flip χ) inputs output :=
  match atom with
  | .carry role occurrence => .carry role occurrence
  | .foldPA occurrence => .foldPA occurrence
  | .foldOC occurrence => .foldOC occurrence
  | .inflate role occurrence => .inflate role occurrence
  | .recover role occurrence => .recover role occurrence

theorem reflect_reflect_heq
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    HEq (reflect (reflect atom)) atom := by
  cases χ <;> cases atom <;> rfl

@[simp]
theorem geometryProjection_reflect
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    geometryProjection (reflect atom) = geometryProjection atom := by
  cases atom <;> rfl

/-! ### Ill-typed signatures are impossible by construction -/

theorem no_prime_pole_to_collar
    {χ : Hat.Chirality} :
    EEPAtomicHyperseam χ [.prime, .pole] .collar → False := by
  intro atom
  cases atom

theorem no_prime_archimedean_to_boundary
    {χ : Hat.Chirality} :
    EEPAtomicHyperseam χ [.prime, .archimedean] .boundary → False := by
  intro atom
  cases atom

theorem no_pole_collar_to_collar
    {χ : Hat.Chirality} :
    EEPAtomicHyperseam χ [.pole, .collar] .collar → False := by
  intro atom
  cases atom

end EEPAtomicHyperseam

/-! ## Arithmetic semantics -/

/-- A value assignment to the five typed roles. -/
abbrev EEPRoleState := EEPPortRole → PhaseScalar

/-- The exact local equation imposed by one atomic hyperseam. -/
def SatisfiesAtomicHyperseam
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (state : EEPRoleState)
    (atom : EEPAtomicHyperseam χ inputs output) : Prop :=
  match atom with
  | .carry _ _ => True
  | .foldPA _ => state .collar = state .archimedean * state .prime
  | .foldOC _ => state .boundary = state .pole * state .collar
  | .inflate _ _ => True
  | .recover _ _ => True

/-- Canonical finite Euler source read in the new named-role chart. -/
def canonicalEEPRoleState
    (cutoff : ℕ) (s : ℂ) : EEPRoleState :=
  fun role =>
    finiteEulerCAPJunctionSource cutoff s role.cellKind role.channel

@[simp] theorem canonicalEEPRoleState_prime
    (cutoff : ℕ) (s : ℂ) :
    canonicalEEPRoleState cutoff s .prime = junctionPrimeSource cutoff s := by
  rfl

@[simp] theorem canonicalEEPRoleState_archimedean
    (cutoff : ℕ) (s : ℂ) :
    canonicalEEPRoleState cutoff s .archimedean =
      junctionArchimedeanSource cutoff s := by
  rfl

@[simp] theorem canonicalEEPRoleState_pole
    (cutoff : ℕ) (s : ℂ) :
    canonicalEEPRoleState cutoff s .pole = junctionPoleSource cutoff s := by
  rfl

@[simp] theorem canonicalEEPRoleState_collar
    (cutoff : ℕ) (s : ℂ) :
    canonicalEEPRoleState cutoff s .collar = junctionCollarSource cutoff s := by
  rfl

@[simp] theorem canonicalEEPRoleState_boundary
    (cutoff : ℕ) (s : ℂ) :
    canonicalEEPRoleState cutoff s .boundary =
      junctionBoundarySource cutoff s := by
  rfl

/-- The existing canonical source satisfies every well-typed atomic
hyperseam, at every occurrence, without a zero or centeredness premise. -/
theorem canonicalEEPRoleState_satisfies
    (cutoff : ℕ) (s : ℂ)
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    SatisfiesAtomicHyperseam (canonicalEEPRoleState cutoff s) atom := by
  cases atom <;>
    simp [SatisfiesAtomicHyperseam, junctionCollarSource,
      junctionBoundarySource]

/-! ## Depth-indexed occurrence semantics -/

/-- Normalized role values recovered after a concrete CAP depth. -/
def normalizedEEPRoleStateAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) : EEPRoleState :=
  fun role =>
    normalizedAuthenticatedJunctionSourceAt cutoff s depth
      role.cellKind role.channel

/-- The normalized depth-indexed state is exactly the canonical typed source. -/
theorem normalizedEEPRoleStateAt_eq
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    normalizedEEPRoleStateAt cutoff s depth =
      canonicalEEPRoleState cutoff s := by
  funext role
  unfold normalizedEEPRoleStateAt canonicalEEPRoleState
  rw [normalizedAuthenticatedJunctionSourceAt_eq]

/-- Consequently every typed atom remains arithmetically legal at every CAP
depth. -/
theorem normalizedEEPRoleStateAt_satisfies
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    SatisfiesAtomicHyperseam
      (normalizedEEPRoleStateAt cutoff s depth) atom := by
  rw [normalizedEEPRoleStateAt_eq]
  exact canonicalEEPRoleState_satisfies cutoff s atom

/-- A typed atom placed at one hierarchy depth. -/
structure EEPHyperseamAt
    (depth : ℕ) (χ : Hat.Chirality)
    (inputs : List EEPPortRole) (output : EEPPortRole) where
  atom : EEPAtomicHyperseam χ inputs output

namespace EEPHyperseamAt

/-- Refinement preserves the complete role signature and occurrence atom. -/
def refine
    {depth : ℕ} {χ : Hat.Chirality}
    {inputs : List EEPPortRole} {output : EEPPortRole}
    (cell : EEPHyperseamAt depth χ inputs output) :
    EEPHyperseamAt (depth + 1) χ inputs output :=
  ⟨cell.atom⟩

/-- Recovery removes one hierarchy level without changing the typed atom. -/
def recover
    {depth : ℕ} {χ : Hat.Chirality}
    {inputs : List EEPPortRole} {output : EEPPortRole}
    (cell : EEPHyperseamAt (depth + 1) χ inputs output) :
    EEPHyperseamAt depth χ inputs output :=
  ⟨cell.atom⟩

/-- Reflection changes the chirality index and preserves the legal role
signature. -/
def reflect
    {depth : ℕ} {χ : Hat.Chirality}
    {inputs : List EEPPortRole} {output : EEPPortRole}
    (cell : EEPHyperseamAt depth χ inputs output) :
    EEPHyperseamAt depth (Hat.Chirality.flip χ) inputs output :=
  ⟨cell.atom.reflect⟩

@[simp]
theorem recover_refine
    {depth : ℕ} {χ : Hat.Chirality}
    {inputs : List EEPPortRole} {output : EEPPortRole}
    (cell : EEPHyperseamAt depth χ inputs output) :
    recover (refine cell) = cell := by
  cases cell
  rfl

theorem reflect_reflect_heq
    {depth : ℕ} {χ : Hat.Chirality}
    {inputs : List EEPPortRole} {output : EEPPortRole}
    (cell : EEPHyperseamAt depth χ inputs output) :
    HEq (reflect (reflect cell)) cell := by
  cases χ <;> cases cell <;> rename_i atom <;> cases atom <;> rfl

/-- Arithmetic evaluation is invariant under one normalized CAP refinement. -/
theorem satisfies_refine_iff
    (cutoff : ℕ) (s : ℂ)
    {depth : ℕ} {χ : Hat.Chirality}
    {inputs : List EEPPortRole} {output : EEPPortRole}
    (cell : EEPHyperseamAt depth χ inputs output) :
    SatisfiesAtomicHyperseam
        (normalizedEEPRoleStateAt cutoff s (depth + 1))
        (refine cell).atom ↔
      SatisfiesAtomicHyperseam
        (normalizedEEPRoleStateAt cutoff s depth) cell.atom := by
  rw [normalizedEEPRoleStateAt_eq, normalizedEEPRoleStateAt_eq]
  cases cell
  rfl

end EEPHyperseamAt

/-! ## Conservative recovery of the old junction -/

/-- The named-role state is exactly the old source under the role/channel
dictionary. -/
theorem canonicalEEPRoleState_recovers_old_source
    (cutoff : ℕ) (s : ℂ) (role : EEPPortRole) :
    canonicalEEPRoleState cutoff s role =
      finiteEulerCAPJunctionSource cutoff s role.cellKind role.channel := by
  rfl

/-- The complete old typed-legality predicate is retained. -/
theorem canonicalEEPRoleState_old_typed_legal
    (cutoff : ℕ) (s : ℂ) :
    SatisfiesTypedEulerCAPJunction cutoff s
      (finiteEulerCAPJunctionSource cutoff s) :=
  finiteEulerCAPJunctionSource_typed_legal cutoff s

/-- One theorem bundles occurrence refinement and typed-hyperseam legality. -/
theorem authenticated_refinement_preserves_typed_hyperseam
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    {χ : Hat.Chirality} {inputs : List EEPPortRole}
    {output : EEPPortRole}
    (atom : EEPAtomicHyperseam χ inputs output) :
    (fun kind =>
      coarsenOccurrencePorts
        (finiteEulerCAPJunctionOccurrencePortsAt cutoff s depth kind)) =
        (fun kind =>
          finiteEulerCAPJunctionFaceCellAt cutoff s (depth + 1) kind) ∧
      SatisfiesAtomicHyperseam
        (normalizedEEPRoleStateAt cutoff s (depth + 1)) atom := by
  exact ⟨
    coarsen_finiteEulerCAPJunctionOccurrencePortsAt_all cutoff s depth,
    normalizedEEPRoleStateAt_satisfies cutoff s (depth + 1) atom⟩

end

end NativeEEPRoleLabelledHyperseam
end AnalyticEEP
end HatHull
end EEPRH
