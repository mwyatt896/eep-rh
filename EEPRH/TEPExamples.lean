import EEPRH.TilingExtensionPlane

/-!
# Executable TEP comparison examples

These small exact models demonstrate the distinction between constructing a
tiling extension plane and satisfying the Einstein extension-plane profile.

They are controls, not models of the physical Hat:

* `periodicOneGeneratorTEP` is globally complete and has one native generator,
  but fails forced aperiodicity.
* `multiGeneratorTEP` is globally complete and nonperiodic by declaration, but
  fails the native one-generator law.
* `finiteDepthTEP` agrees with a legal constant system through an arbitrary
  finite cutoff, but fails global completion.

Thus all three are valid TEP objects while each carries a different formal EEP
failure certificate.
-/

namespace EEPRH

open EulerPatchSystem
open TilingExtensionPlane

/-- The constant projective patch system on a type `α`. -/
def constantPatchSystem (α : Type) : EulerPatchSystem where
  Patch _ := α
  Legal _ := True
  project _ patch := patch
  project_refl _ := rfl
  project_trans _ _ _ := rfl
  project_legal _ _ _ := trivial

/-- Every value of a constant patch system determines a completed branch. -/
def constantBranch {α : Type} (value : α) :
    (constantPatchSystem α).Branch where
  patch _ := ⟨value, trivial⟩
  projective _ := rfl

/-- A complete periodic one-generator tiling extension plane. -/
def periodicOneGeneratorTEP : TilingExtensionPlane where
  system := constantPatchSystem Unit
  Prototile := Unit
  prototileNonempty := ⟨()⟩
  Sector := Unit
  sectorNonempty := ⟨()⟩
  sector _ := ()
  Periodic _ := True

/-- The periodic control is a TEP but fails the EEP geometric profile. -/
theorem periodicOneGeneratorTEP_failure :
    periodicOneGeneratorTEP.GeometricFailure := by
  right
  right
  exact ⟨constantBranch (), trivial⟩

/-- A complete nonperiodic-by-predicate two-generator tiling extension plane. -/
def multiGeneratorTEP : TilingExtensionPlane where
  system := constantPatchSystem Bool
  Prototile := Bool
  prototileNonempty := ⟨false⟩
  Sector := Unit
  sectorNonempty := ⟨()⟩
  sector _ := ()
  Periodic _ := False

/-- The two-generator control fails the native monotile law. -/
theorem multiGeneratorTEP_failure :
    multiGeneratorTEP.GeometricFailure := by
  left
  intro hsub
  have heq : false = true := hsub.allEq false true
  cases heq

/--
A TEP that has legal finite representatives through `cutoff` and no patches
afterward.
-/
def finiteDepthTEP (cutoff : ℕ) : TilingExtensionPlane where
  system := (constantPatchSystem Unit).truncateAt cutoff
  Prototile := Unit
  prototileNonempty := ⟨()⟩
  Sector := Unit
  sectorNonempty := ⟨()⟩
  sector _ := ()
  Periodic _ := False

/-- The finite-depth control fails global completion. -/
theorem finiteDepthTEP_failure (cutoff : ℕ) :
    (finiteDepthTEP cutoff).GeometricFailure := by
  right
  left
  exact (constantPatchSystem Unit).truncateAt_no_branch cutoff

/--
The finite-depth control nevertheless has a legal patch at every depth up to
the declared cutoff.
-/
theorem finiteDepthTEP_legal_below
    (cutoff depth : ℕ)
    (hdepth : depth ≤ cutoff) :
    ∃ patch : (finiteDepthTEP cutoff).system.Patch depth,
      (finiteDepthTEP cutoff).system.Legal patch := by
  exact
    (constantPatchSystem Unit).truncateAt_legal_below
      cutoff depth hdepth () trivial

end EEPRH
