import EEPRH.EinsteinNormalForm

/-!
# Intrinsic Einstein-extension-plane arithmetic

This file formalizes the Einstein extension plane as one intrinsic
arithmetic--geometric carrier.

An `IntrinsicEEPArithmetic X` reads its semantic value directly from a legal
patch of the *same* inverse system `X`.  Its Fold is an operation on legal
patches of `X`, commutes with restriction, and computes the declared semantic
operation.  There is no product with an independent arithmetic register in
this definition.

The main compactness theorem proves that projectively compatible finite
representatives of every semantic value determine a coherent global EEP
representative of every value.
-/

namespace EEPRH

open EulerPatchSystem

/--
Arithmetic internal to one Euler patch system.

`value` is the quotient map from one legal EEP representative to its semantic
value.  `fold` is the fixed-carrier operation.  The two naturality laws say
that quotient and Fold are compatible with every hierarchy restriction.
-/
structure IntrinsicEEPArithmetic (X : EulerPatchSystem) where
  Value : Type
  valueNonempty : Nonempty Value
  op : Value → Value → Value
  value :
    (depth : ℕ) → X.LegalPatch depth → Value
  value_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (p : X.LegalPatch outer),
      value inner (X.legalProject hio p) = value outer p
  fold :
    (depth : ℕ) →
      X.LegalPatch depth →
      X.LegalPatch depth →
      X.LegalPatch depth
  fold_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (left right : X.LegalPatch outer),
      X.legalProject hio (fold outer left right) =
        fold inner
          (X.legalProject hio left)
          (X.legalProject hio right)
  value_fold :
    ∀ (depth : ℕ)
      (left right : X.LegalPatch depth),
      value depth (fold depth left right) =
        op (value depth left) (value depth right)
  represents :
    ∀ (depth : ℕ) (a : Value),
      ∃ p : X.LegalPatch depth, value depth p = a

namespace IntrinsicEEPArithmetic

variable {X Y : EulerPatchSystem}

/--
Transport intrinsic EEP arithmetic through a projective local equivalence.
This is the formal presentation-invariance theorem: collaring or another
deterministic finite-radius recoding changes representatives, not the
arithmetic carried by their inverse-limit classes.
-/
def transport
    (E : IntrinsicEEPArithmetic X)
    (equiv : EulerPatchEquiv X Y) :
    IntrinsicEEPArithmetic Y where
  Value := E.Value
  valueNonempty := E.valueNonempty
  op := E.op
  value depth p :=
    E.value depth ((equiv.patchEquiv depth).symm p)
  value_project hio p := by
    have hproject :
        X.legalProject hio ((equiv.patchEquiv _).symm p) =
          (equiv.patchEquiv _).symm (Y.legalProject hio p) := by
      simpa [EulerPatchEquiv.symm] using
        (equiv.symm.map_project hio p)
    rw [← hproject]
    exact E.value_project hio ((equiv.patchEquiv _).symm p)
  fold depth left right :=
    equiv.patchEquiv depth
      (E.fold depth
        ((equiv.patchEquiv depth).symm left)
        ((equiv.patchEquiv depth).symm right))
  fold_project hio left right := by
    have hleft :
        X.legalProject hio ((equiv.patchEquiv _).symm left) =
          (equiv.patchEquiv _).symm (Y.legalProject hio left) := by
      simpa [EulerPatchEquiv.symm] using
        (equiv.symm.map_project hio left)
    have hright :
        X.legalProject hio ((equiv.patchEquiv _).symm right) =
          (equiv.patchEquiv _).symm (Y.legalProject hio right) := by
      simpa [EulerPatchEquiv.symm] using
        (equiv.symm.map_project hio right)
    rw [equiv.map_project, E.fold_project]
    rw [hleft, hright]
  value_fold depth left right := by
    simp only [Equiv.symm_apply_apply]
    exact
      E.value_fold depth
        ((equiv.patchEquiv depth).symm left)
        ((equiv.patchEquiv depth).symm right)
  represents depth a := by
    obtain ⟨p, hp⟩ := E.represents depth a
    exact ⟨equiv.patchEquiv depth p, by simpa⟩

/-- Transporting through the identity recoding leaves every value unchanged. -/
@[simp]
theorem transport_refl_value
    (E : IntrinsicEEPArithmetic X)
    (depth : ℕ)
    (p : X.LegalPatch depth) :
    (E.transport (EulerPatchEquiv.refl X)).value depth p =
      E.value depth p :=
  rfl

/--
The fibre over one EEP value is itself an inverse system.  Its patches are
legal representatives of `X`; its legality predicate selects exactly one
semantic quotient fibre.
-/
def fiberSystem
    (E : IntrinsicEEPArithmetic X)
    (a : E.Value) :
    EulerPatchSystem where
  Patch depth := X.LegalPatch depth
  Legal := fun {depth} p => E.value depth p = a
  project hio p := X.legalProject hio p
  project_refl p := X.legalProject_refl p
  project_trans him hmo p := X.legalProject_trans him hmo p
  project_legal hio p hp := by
    rw [E.value_project hio p]
    exact hp

/-- Forget the fibre predicate and recover the underlying global EEP branch. -/
def forgetFiberBranch
    (E : IntrinsicEEPArithmetic X)
    (a : E.Value)
    (branch : (E.fiberSystem a).Branch) :
    X.Branch where
  patch depth := (branch.patch depth).1
  projective hio := by
    exact congrArg Subtype.val (branch.projective hio)

/-- Every patch in a fibre branch has the declared intrinsic semantic value. -/
theorem forgetFiberBranch_value
    (E : IntrinsicEEPArithmetic X)
    (a : E.Value)
    (branch : (E.fiberSystem a).Branch)
    (depth : ℕ) :
    E.value depth ((E.forgetFiberBranch a branch).patch depth) = a :=
  by
    change E.value depth (branch.patch depth).1 = a
    exact (branch.patch depth).2

/--
Finite local complexity plus finite representatives at every depth produces
one coherent global EEP representative for every semantic value.
-/
theorem globalBranchForValue
    (E : IntrinsicEEPArithmetic X)
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (a : E.Value) :
    ∃ branch : X.Branch,
      ∀ depth : ℕ, E.value depth (branch.patch depth) = a := by
  letI (depth : ℕ) : Finite ((E.fiberSystem a).Patch depth) :=
    Subtype.finite
  have hlevels :
      ∀ depth : ℕ,
        ∃ p : (E.fiberSystem a).Patch depth,
          (E.fiberSystem a).Legal p := by
    intro depth
    obtain ⟨p, hp⟩ := E.represents depth a
    change
      ∃ p : X.LegalPatch depth,
        E.value depth p = a
    exact ⟨p, hp⟩
  obtain ⟨branch⟩ :=
    (E.fiberSystem a).branch_nonempty_of_legal_at_every_depth hlevels
  exact
    ⟨E.forgetFiberBranch a branch,
      fun depth => E.forgetFiberBranch_value a branch depth⟩

/-- Intrinsic arithmetic therefore supplies at least one completed branch. -/
theorem branchNonempty
    (E : IntrinsicEEPArithmetic X)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    Nonempty X.Branch := by
  let a := E.valueNonempty.some
  obtain ⟨branch, _⟩ := E.globalBranchForValue a
  exact ⟨branch⟩

/--
Fold descends to a depthwise operation on semantic fibres.  In particular,
representatives never leave the fixed carrier when evaluated.
-/
def foldFiber
    (E : IntrinsicEEPArithmetic X)
    (depth : ℕ)
    (a b : E.Value) :
    (E.fiberSystem a).LegalPatch depth →
      (E.fiberSystem b).LegalPatch depth →
      (E.fiberSystem (E.op a b)).LegalPatch depth :=
  fun left right => by
    refine
      ⟨E.fold depth left.1 right.1, ?_⟩
    change
      E.value depth (E.fold depth left.1 right.1) =
        E.op a b
    calc
      E.value depth (E.fold depth left.1 right.1) =
          E.op (E.value depth left.1) (E.value depth right.1) :=
        E.value_fold depth left.1 right.1
      _ = E.op a b := by
        rw [left.2, right.2]

/-- Fibre Fold commutes with every hierarchy restriction. -/
theorem foldFiber_project
    (E : IntrinsicEEPArithmetic X)
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (a b : E.Value)
    (left : (E.fiberSystem a).LegalPatch outer)
    (right : (E.fiberSystem b).LegalPatch outer) :
    (E.fiberSystem (E.op a b)).legalProject hio
        (E.foldFiber outer a b left right) =
      E.foldFiber inner a b
        ((E.fiberSystem a).legalProject hio left)
        ((E.fiberSystem b).legalProject hio right) := by
  apply Subtype.ext
  exact E.fold_project hio left.1 right.1

/-- Projectively compatible finite Fold induces one Fold on global branches. -/
def foldBranch
    (E : IntrinsicEEPArithmetic X)
    (left right : X.Branch) :
    X.Branch where
  patch depth := E.fold depth (left.patch depth) (right.patch depth)
  projective hio := by
    rw [E.fold_project, left.projective hio, right.projective hio]

/-- The global Fold computes the semantic operation at every depth. -/
theorem foldBranch_value
    (E : IntrinsicEEPArithmetic X)
    (left right : X.Branch)
    (depth : ℕ) :
    E.value depth ((E.foldBranch left right).patch depth) =
      E.op
        (E.value depth (left.patch depth))
        (E.value depth (right.patch depth)) :=
  E.value_fold depth (left.patch depth) (right.patch depth)

/--
Global representatives of `a` and `b` Fold to a global representative of
`op a b`; no new carrier or completion argument is needed after each Fold.
-/
theorem fold_global_representatives
    (E : IntrinsicEEPArithmetic X)
    (a b : E.Value)
    (left right : X.Branch)
    (hleft :
      ∀ depth : ℕ, E.value depth (left.patch depth) = a)
    (hright :
      ∀ depth : ℕ, E.value depth (right.patch depth) = b) :
    ∀ depth : ℕ,
      E.value depth ((E.foldBranch left right).patch depth) =
        E.op a b := by
  intro depth
  rw [E.foldBranch_value, hleft depth, hright depth]

end IntrinsicEEPArithmetic

/--
Full intrinsic ring arithmetic on one EEP carrier.

Both addition and multiplication act on the same legal patch type, commute
with hierarchy restriction, and descend to the declared semiring.  The
semantic value is a quotient of the carrier itself; there is no independent
register in this structure.
-/
structure IntrinsicEEPRing
    (X : EulerPatchSystem)
    (A : Type)
    [Semiring A] where
  value :
    (depth : ℕ) → X.LegalPatch depth → A
  value_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (p : X.LegalPatch outer),
      value inner (X.legalProject hio p) = value outer p
  addFold :
    (depth : ℕ) →
      X.LegalPatch depth →
      X.LegalPatch depth →
      X.LegalPatch depth
  mulFold :
    (depth : ℕ) →
      X.LegalPatch depth →
      X.LegalPatch depth →
      X.LegalPatch depth
  addFold_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (left right : X.LegalPatch outer),
      X.legalProject hio (addFold outer left right) =
        addFold inner
          (X.legalProject hio left)
          (X.legalProject hio right)
  mulFold_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (left right : X.LegalPatch outer),
      X.legalProject hio (mulFold outer left right) =
        mulFold inner
          (X.legalProject hio left)
          (X.legalProject hio right)
  value_addFold :
    ∀ (depth : ℕ)
      (left right : X.LegalPatch depth),
      value depth (addFold depth left right) =
        value depth left + value depth right
  value_mulFold :
    ∀ (depth : ℕ)
      (left right : X.LegalPatch depth),
      value depth (mulFold depth left right) =
        value depth left * value depth right
  represents :
    ∀ (depth : ℕ) (a : A),
      ∃ p : X.LegalPatch depth, value depth p = a

namespace IntrinsicEEPRing

variable {X : EulerPatchSystem} {A : Type} [Semiring A]

/--
At any finite patch depth, the depthwise representation axiom forces the
semantic value type to be finite.

This is a capacity audit: a fixed finite legal patch cannot surject onto an
infinite arithmetic domain.
-/
theorem valueFiniteAt
    (E : IntrinsicEEPRing X A)
    (depth : ℕ)
    [Finite (X.Patch depth)] :
    Finite A := by
  letI : Finite (X.LegalPatch depth) := Subtype.finite
  exact Finite.of_surjective (E.value depth) (E.represents depth)

/--
Consequently the current depthwise-surjective intrinsic-ring interface cannot
be instantiated over an infinite semiring while retaining finite local
complexity at even one depth.
-/
theorem noFinitePatchRealizationOfInfiniteValue
    [Infinite A]
    (depth : ℕ)
    [Finite (X.Patch depth)] :
    ¬ Nonempty (IntrinsicEEPRing X A) := by
  rintro ⟨E⟩
  letI : Finite A := E.valueFiniteAt depth
  exact not_finite A

/-- Forget all but intrinsic addition. -/
def toAddArithmetic
    (E : IntrinsicEEPRing X A) :
    IntrinsicEEPArithmetic X where
  Value := A
  valueNonempty := ⟨0⟩
  op := (· + ·)
  value := E.value
  value_project := E.value_project
  fold := E.addFold
  fold_project := E.addFold_project
  value_fold := E.value_addFold
  represents := E.represents

/-- Forget all but intrinsic multiplication. -/
def toMulArithmetic
    (E : IntrinsicEEPRing X A) :
    IntrinsicEEPArithmetic X where
  Value := A
  valueNonempty := ⟨1⟩
  op := (· * ·)
  value := E.value
  value_project := E.value_project
  fold := E.mulFold
  fold_project := E.mulFold_project
  value_fold := E.value_mulFold
  represents := E.represents

/-- Every ring value has one coherent global EEP representative. -/
theorem globalBranchForValue
    (E : IntrinsicEEPRing X A)
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (a : A) :
    ∃ branch : X.Branch,
      ∀ depth : ℕ, E.value depth (branch.patch depth) = a :=
  E.toAddArithmetic.globalBranchForValue a

/-- Global intrinsic addition stays in the same completed EEP carrier. -/
def addBranch
    (E : IntrinsicEEPRing X A)
    (left right : X.Branch) :
    X.Branch :=
  E.toAddArithmetic.foldBranch left right

/-- Global intrinsic multiplication stays in the same completed EEP carrier. -/
def mulBranch
    (E : IntrinsicEEPRing X A)
    (left right : X.Branch) :
    X.Branch :=
  E.toMulArithmetic.foldBranch left right

/-- The quotient of global addition is semiring addition at every depth. -/
theorem addBranch_value
    (E : IntrinsicEEPRing X A)
    (left right : X.Branch)
    (depth : ℕ) :
    E.value depth ((E.addBranch left right).patch depth) =
      E.value depth (left.patch depth) +
        E.value depth (right.patch depth) :=
  E.toAddArithmetic.foldBranch_value left right depth

/-- The quotient of global multiplication is semiring multiplication. -/
theorem mulBranch_value
    (E : IntrinsicEEPRing X A)
    (left right : X.Branch)
    (depth : ℕ) :
    E.value depth ((E.mulBranch left right).patch depth) =
      E.value depth (left.patch depth) *
        E.value depth (right.patch depth) :=
  E.toMulArithmetic.foldBranch_value left right depth

end IntrinsicEEPRing

/--
The complete positive witness used by the Einstein side of the
classification.  Arithmetic, one-prototile geometry, and forced aperiodicity
all belong to one carrier.
-/
structure IntrinsicEinsteinEEP (X : EulerPatchSystem) where
  arithmetic : IntrinsicEEPArithmetic X
  Prototile : Type
  prototileNonempty : Nonempty Prototile
  prototileUnique : Subsingleton Prototile
  Periodic : X.Branch → Prop
  forcedAperiodic :
    ∀ branch : X.Branch, ¬ Periodic branch

namespace IntrinsicEinsteinEEP

variable {X : EulerPatchSystem}

/-- The intrinsic EEP package determines an Einstein carrier. -/
def toEinsteinCarrier
    (E : IntrinsicEinsteinEEP X)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    EinsteinCarrier where
  system := X
  Prototile := E.Prototile
  prototileNonempty := E.prototileNonempty
  prototileUnique := E.prototileUnique
  Periodic := E.Periodic
  complete := E.arithmetic.branchNonempty
  forcedAperiodic := E.forcedAperiodic

/-- The EEP carrier is its own presentation-invariant Einstein normal form. -/
def selfNormalForm
    (E : IntrinsicEinsteinEEP X)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    EinsteinNormalForm X where
  carrier := E.toEinsteinCarrier
  localEquiv := EulerPatchEquiv.refl X

/--
The positive extraction theorem: once the intrinsic EEP construction is
given, `EinsteinExtractable` is no longer an additional hypothesis.
-/
theorem einsteinExtractable
    (E : IntrinsicEinsteinEEP X)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    EinsteinExtractable X := by
  intro _
  exact ⟨E.selfNormalForm⟩

/--
The universal classification specializes unconditionally to an intrinsic EEP
carrier: completion and existence of an Einstein normal form are equivalent.
-/
theorem complete_iff_normalForm
    (E : IntrinsicEinsteinEEP X)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    Nonempty X.Branch ↔ Nonempty (EinsteinNormalForm X) :=
  complete_iff_hasEinsteinNormalForm E.einsteinExtractable

end IntrinsicEinsteinEEP

/--
The full-ring version of the positive Einstein witness used by the EEP
construction.
-/
structure IntrinsicEinsteinEEPRing
    (X : EulerPatchSystem)
    (A : Type)
    [Semiring A] where
  ring : IntrinsicEEPRing X A
  Prototile : Type
  prototileNonempty : Nonempty Prototile
  prototileUnique : Subsingleton Prototile
  Periodic : X.Branch → Prop
  forcedAperiodic :
    ∀ branch : X.Branch, ¬ Periodic branch

namespace IntrinsicEinsteinEEPRing

variable {X : EulerPatchSystem} {A : Type} [Semiring A]

/-- A full-ring EEP is in particular an intrinsic Einstein EEP. -/
def toIntrinsicEinsteinEEP
    (E : IntrinsicEinsteinEEPRing X A) :
    IntrinsicEinsteinEEP X where
  arithmetic := E.ring.toMulArithmetic
  Prototile := E.Prototile
  prototileNonempty := E.prototileNonempty
  prototileUnique := E.prototileUnique
  Periodic := E.Periodic
  forcedAperiodic := E.forcedAperiodic

/-- Full intrinsic EEP ring arithmetic discharges carrier extraction. -/
theorem einsteinExtractable
    (E : IntrinsicEinsteinEEPRing X A)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    EinsteinExtractable X :=
  E.toIntrinsicEinsteinEEP.einsteinExtractable

/-- Completion is equivalent to a normal form for the full EEP ring carrier. -/
theorem complete_iff_normalForm
    (E : IntrinsicEinsteinEEPRing X A)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    Nonempty X.Branch ↔ Nonempty (EinsteinNormalForm X) :=
  complete_iff_hasEinsteinNormalForm E.einsteinExtractable

end IntrinsicEinsteinEEPRing

end EEPRH
