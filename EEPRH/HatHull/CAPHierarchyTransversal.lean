import EEPRH.HatHull.CAPDisplacementDerivation
import EEPRH.HatHull.CAPMinkowskiDualRealization

/-!
# The compact finite-alphabet CAP hierarchy transversal

The authenticated Hat/CAP source currently determines two different pieces
of the eventual translation hull:

* a finite substitution alphabet, with exact parent/child incidence; and
* the compact rank-four CAP Minkowski torus.

It does **not** yet determine how an arbitrary physical translation
re-roots a hierarchy address.  That operation needs the genuine CAP
punctures/return vectors (rather than the recipe displacement candidates)
and border-forcing or recognizability data.

This file constructs the strongest unconditional hull component available
before that missing identification: the compact, finite-local-complexity
hierarchy transversal.  An address is an infinite sequence of typed child
steps satisfying the exact adjacent parent/child rule.  The alphabet is
finite, legality is closed in the product topology, every finite cylinder
observation is continuous, and the one-sided hierarchy shift is continuous.

The final section names the extra re-rooting datum required to turn this
compact transversal into a physical `ℝ²` translation system.  No such datum,
no model-set window, and no maximal-equicontinuous-factor statement is
assumed or manufactured here.
-/

namespace EEPRH
namespace HatHull
namespace CAPHierarchyTransversal

open CAPDisplacementDerivation
open CAPMinkowskiTopologicalLattice
open CAPMinkowskiDualRealization
open CAPTopologicalSpectrum

noncomputable section

/-! ## The finite discrete hierarchy alphabet -/

/--
The finite hierarchy alphabet, wrapped so that its topology is explicitly
discrete rather than inherited from the dependent-sum presentation of
`HierarchyStep`.
-/
structure CAPHierarchyLetter where
  step : HierarchyStep
  deriving DecidableEq, Fintype

instance capHierarchyLetterTopologicalSpace :
    TopologicalSpace CAPHierarchyLetter :=
  ⊥

instance capHierarchyLetterDiscreteTopology :
    DiscreteTopology CAPHierarchyLetter :=
  ⟨rfl⟩

instance capHierarchyLetterT2Space :
    T2Space CAPHierarchyLetter :=
  inferInstance

instance capHierarchyLetterCompactSpace :
    CompactSpace CAPHierarchyLetter :=
  Finite.compactSpace

/-- Discrete wrapper for the four metatile types used in closedness proofs. -/
structure CAPMetaTileLetter where
  tile : MetaTile
  deriving DecidableEq, Fintype

instance capMetaTileLetterTopologicalSpace :
    TopologicalSpace CAPMetaTileLetter :=
  ⊥

instance capMetaTileLetterDiscreteTopology :
    DiscreteTopology CAPMetaTileLetter :=
  ⟨rfl⟩

instance capMetaTileLetterT2Space :
    T2Space CAPMetaTileLetter :=
  inferInstance

/-- Wrapped parent type of one hierarchy letter. -/
def CAPHierarchyLetter.parentType
    (letter : CAPHierarchyLetter) :
    CAPMetaTileLetter :=
  ⟨letter.step.parent⟩

/-- Wrapped selected-child type of one hierarchy letter. -/
def CAPHierarchyLetter.childType
    (letter : CAPHierarchyLetter) :
    CAPMetaTileLetter :=
  ⟨letter.step.child⟩

/-- The exact source substitution has twenty-two typed child slots. -/
theorem capHierarchyLetter_card :
    Fintype.card CAPHierarchyLetter = 22 := by
  decide

/-! ## Infinite legal hierarchy addresses -/

/--
An infinite CAP hierarchy word is legal when every selected child type is
the parent type of the next descent step.
-/
def InfinitePrefixLegal
    (path : ℕ → CAPHierarchyLetter) : Prop :=
  ∀ index : ℕ,
    (path index).childType =
      (path (index + 1)).parentType

/-- The legal infinite hierarchy-address space. -/
abbrev CAPHierarchyAddress : Type :=
  {path : ℕ → CAPHierarchyLetter // InfinitePrefixLegal path}

/-- Legality at one adjacent pair is a closed cylinder condition. -/
theorem isClosed_adjacentLegality
    (index : ℕ) :
    IsClosed
      {path : ℕ → CAPHierarchyLetter |
        (path index).childType =
          (path (index + 1)).parentType} := by
  let legalPairs : Set
      (CAPHierarchyLetter × CAPHierarchyLetter) :=
    {pair |
      pair.1.childType = pair.2.parentType}
  let adjacentPair :
      (ℕ → CAPHierarchyLetter) →
        CAPHierarchyLetter × CAPHierarchyLetter :=
    fun path => (path index, path (index + 1))
  have hadjacent : Continuous adjacentPair :=
    (continuous_apply index).prodMk
      (continuous_apply (index + 1))
  change IsClosed (adjacentPair ⁻¹' legalPairs)
  exact (isClosed_discrete legalPairs).preimage hadjacent

/-- Infinite hierarchy legality is closed in the finite-alphabet product. -/
theorem isClosed_infinitePrefixLegal :
    IsClosed
      {path : ℕ → CAPHierarchyLetter |
        InfinitePrefixLegal path} := by
  rw [show
    {path : ℕ → CAPHierarchyLetter |
      InfinitePrefixLegal path} =
      ⋂ index : ℕ,
        {path : ℕ → CAPHierarchyLetter |
          (path index).childType =
            (path (index + 1)).parentType} by
      ext path
      simp [InfinitePrefixLegal]]
  exact isClosed_iInter isClosed_adjacentLegality

/-- The CAP hierarchy transversal carries the inherited product topology. -/
instance capHierarchyAddressTopologicalSpace :
    TopologicalSpace CAPHierarchyAddress :=
  inferInstance

/--
The exact finite-alphabet hierarchy transversal is compact.  This is a
genuine compactness theorem, not a compactness field in an abstract hull
interface.
-/
instance capHierarchyAddressCompactSpace :
    CompactSpace CAPHierarchyAddress :=
  isClosed_infinitePrefixLegal.isClosedEmbedding_subtypeVal.compactSpace

instance capHierarchyAddressT2Space :
    T2Space CAPHierarchyAddress :=
  inferInstance

/-- The stationary all-`H` address proves the compact transversal nonempty. -/
def stationaryHAddress : CAPHierarchyAddress :=
  ⟨fun _ => ⟨stationaryHStep⟩, by
    intro index
    rfl⟩

instance capHierarchyAddressNonempty :
    Nonempty CAPHierarchyAddress :=
  ⟨stationaryHAddress⟩

/-! ## Finite observations and finite local complexity -/

/-- Observe the first `depth` hierarchy steps of an infinite address. -/
def observePrefix
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    HierarchyPrefix depth :=
  fun index => (address.1 index.1).step

/-- The finite word before forgetting the explicit discrete wrapper. -/
def observeWord
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    Fin depth → CAPHierarchyLetter :=
  fun index => address.1 index.1

/-- Every finite observation of a legal address is a legal source prefix. -/
theorem observePrefix_legal
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    PrefixLegal (observePrefix depth address) := by
  intro index hasNext
  exact congrArg CAPMetaTileLetter.tile (address.2 index.1)

/-- Finite observations land in the existing legal-patch inverse system. -/
def observeLegalPatch
    (depth : ℕ)
    (address : CAPHierarchyAddress) :
    hierarchySystem.LegalPatch depth :=
  ⟨observePrefix depth address,
    observePrefix_legal depth address⟩

/-- Finite hierarchy observation is continuous in the product topology. -/
theorem continuous_observeWord
    (depth : ℕ) :
    Continuous (observeWord depth) := by
  apply continuous_pi
  intro index
  exact
      (continuous_apply index.1).comp
        continuous_subtype_val

/-- The clopen cylinder determined by one finite hierarchy word. -/
def hierarchyCylinder
    (depth : ℕ)
    (word : Fin depth → CAPHierarchyLetter) :
    Set CAPHierarchyAddress :=
  {address | observeWord depth address = word}

/-- Every finite hierarchy cylinder is clopen. -/
theorem isClopen_hierarchyCylinder
    (depth : ℕ)
    (word : Fin depth → CAPHierarchyLetter) :
    IsClopen (hierarchyCylinder depth word) := by
  change
    IsClopen
      ((observeWord depth) ⁻¹'
        ({word} :
          Set (Fin depth → CAPHierarchyLetter)))
  exact
    (isClopen_discrete
      ({word} :
        Set (Fin depth → CAPHierarchyLetter))).preimage
      (continuous_observeWord depth)

/-- Observations commute exactly with restriction to a smaller depth. -/
theorem observeLegalPatch_projective
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (address : CAPHierarchyAddress) :
    hierarchySystem.legalProject hio
        (observeLegalPatch outer address) =
      observeLegalPatch inner address := by
  apply Subtype.ext
  funext index
  rfl

/--
Every infinite legal hierarchy address defines a branch of the existing
finite-prefix inverse system.
-/
def addressToHierarchyBranch
    (address : CAPHierarchyAddress) :
    hierarchySystem.Branch where
  patch depth :=
    observeLegalPatch depth address
  projective hio :=
    observeLegalPatch_projective hio address

/--
Read the last newly visible descent step at each depth from an existing
hierarchy branch.
-/
def hierarchyBranchToAddress
    (branch : hierarchySystem.Branch) :
    CAPHierarchyAddress :=
  ⟨fun index =>
      ⟨(branch.patch (index + 1)).1
        ⟨index, Nat.lt_succ_self index⟩⟩,
    by
      intro index
      change
        CAPMetaTileLetter.mk
            (((branch.patch (index + 1)).1
              ⟨index, Nat.lt_succ_self index⟩).child) =
          CAPMetaTileLetter.mk
            (((branch.patch (index + 2)).1
              ⟨index + 1, by omega⟩).parent)
      apply congrArg CAPMetaTileLetter.mk
      have hprojective :=
        branch.projective
          (Nat.le_succ (index + 1))
      have hprefix :
          restrictPrefix
              (Nat.le_succ (index + 1))
              (branch.patch (index + 2)).1 =
            (branch.patch (index + 1)).1 :=
        congrArg Subtype.val hprojective
      have hcurrent :
          (branch.patch (index + 2)).1
              ⟨index, by omega⟩ =
            (branch.patch (index + 1)).1
              ⟨index, Nat.lt_succ_self index⟩ := by
        exact
          congrFun hprefix
            ⟨index, Nat.lt_succ_self index⟩
      have hindex : index < index + 2 := by
        omega
      have hnext : index + 1 < index + 2 := by
        omega
      calc
        ((branch.patch (index + 1)).1
            ⟨index, Nat.lt_succ_self index⟩).child =
            ((branch.patch (index + 2)).1
              ⟨index, hindex⟩).child := by
          rw [hcurrent]
        _ =
            ((branch.patch (index + 2)).1
              ⟨index + 1, hnext⟩).parent :=
          (branch.patch (index + 2)).2
            ⟨index, hindex⟩ (by
              exact hnext)⟩

/-- Address-to-branch-to-address is exactly the identity. -/
theorem hierarchyBranchToAddress_addressToHierarchyBranch
    (address : CAPHierarchyAddress) :
    hierarchyBranchToAddress
        (addressToHierarchyBranch address) =
      address := by
  apply Subtype.ext
  funext index
  rfl

/-- Branch-to-address-to-branch is exactly the identity. -/
theorem addressToHierarchyBranch_hierarchyBranchToAddress
    (branch : hierarchySystem.Branch) :
    addressToHierarchyBranch
        (hierarchyBranchToAddress branch) =
      branch := by
  cases branch with
  | mk patch projective =>
      have hpatch :
          (addressToHierarchyBranch
            (hierarchyBranchToAddress
              ⟨patch, projective⟩)).patch =
            patch := by
        funext depth
        apply Subtype.ext
        funext index
        have hprojective :=
          projective (Nat.succ_le_of_lt index.2)
        have hprefix :
            restrictPrefix
                (Nat.succ_le_of_lt index.2)
                (patch depth).1 =
              (patch (index.1 + 1)).1 :=
          congrArg Subtype.val hprojective
        exact
          (congrFun hprefix
            ⟨index.1, Nat.lt_succ_self index.1⟩).symm
      rw [EulerPatchSystem.Branch.mk.injEq]
      exact hpatch

/-- The compact address model and the existing hierarchy branch are equal
up to an explicit equivalence. -/
def capHierarchyAddressEquivBranch :
    CAPHierarchyAddress ≃ hierarchySystem.Branch where
  toFun := addressToHierarchyBranch
  invFun := hierarchyBranchToAddress
  left_inv :=
    hierarchyBranchToAddress_addressToHierarchyBranch
  right_inv :=
    addressToHierarchyBranch_hierarchyBranchToAddress

/--
At every hierarchy radius there are only finitely many observable legal
patterns.  This is the exact finite-local-complexity statement available on
the rooted transversal.
-/
theorem finite_range_observeLegalPatch
    (depth : ℕ) :
    Set.Finite
      (Set.range
        (observeLegalPatch depth)) :=
  Set.toFinite _

/--
The ambient number of depth-`n` words is exactly `22^n`; legal observations
form a finite subset of this space.
-/
theorem card_hierarchyWords
    (depth : ℕ) :
    Fintype.card (Fin depth → CAPHierarchyLetter) =
      22 ^ depth := by
  simp [capHierarchyLetter_card]

/-! ## The hierarchy shift -/

/-- Forget the first descent step of a legal infinite address. -/
def hierarchyShift
    (address : CAPHierarchyAddress) :
    CAPHierarchyAddress :=
  ⟨fun index => address.1 (index + 1), by
    intro index
    exact address.2 (index + 1)⟩

/-- Shifted observation is the corresponding tail of the source address. -/
theorem hierarchyShift_apply
    (address : CAPHierarchyAddress)
    (index : ℕ) :
    (hierarchyShift address).1 index =
      address.1 (index + 1) :=
  rfl

/-- The one-sided hierarchy shift is continuous. -/
theorem continuous_hierarchyShift :
    Continuous hierarchyShift := by
  unfold hierarchyShift
  exact
    (continuous_pi
      (fun index =>
        (continuous_apply (index + 1)).comp
          continuous_subtype_val)).subtype_mk
      (fun (address : CAPHierarchyAddress) index =>
        address.2 (index + 1))

/-! ## An unconditional compact action and its exact limitation -/

/--
The product of the compact hierarchy transversal and the compact CAP
Minkowski torus.

This is an unconditional compact CAP carrier.  It is not called the CAP
tiling hull because the action below does not yet re-root the hierarchy
coordinate.
-/
abbrev CAPUncoupledCarrier :=
  CAPHierarchyAddress × CAPMinkowskiTopologicalTorus

/--
Canonical physical translation on the torus coordinate, leaving the
hierarchy address fixed.
-/
def uncoupledTranslate
    (translation : TranslationPlane)
    (state : CAPUncoupledCarrier) :
    CAPUncoupledCarrier :=
  (state.1,
    canonicalCAPMinkowskiTorusShift translation + state.2)

theorem uncoupledTranslate_zero
    (state : CAPUncoupledCarrier) :
    uncoupledTranslate 0 state = state := by
  rcases state with ⟨address, point⟩
  simp [uncoupledTranslate]

theorem uncoupledTranslate_add
    (left right : TranslationPlane)
    (state : CAPUncoupledCarrier) :
    uncoupledTranslate (left + right) state =
      uncoupledTranslate left
        (uncoupledTranslate right state) := by
  rcases state with ⟨address, point⟩
  simp [uncoupledTranslate, add_assoc]

theorem continuous_uncoupledTranslate :
    Continuous
      (fun input :
        TranslationPlane × CAPUncoupledCarrier =>
        uncoupledTranslate input.1 input.2) := by
  change Continuous
    (fun input :
      TranslationPlane ×
        (CAPHierarchyAddress ×
          CAPMinkowskiTopologicalTorus) =>
      (input.2.1,
        canonicalCAPMinkowskiTorusShift input.1 +
          input.2.2))
  exact
    (continuous_fst.comp continuous_snd).prodMk
      ((canonicalCAPMinkowskiTorusShift_continuous.comp
          continuous_fst).add
        (continuous_snd.comp continuous_snd))

/--
The unconditional compact product action has the concrete CAP torus as an
equivariant factor.
-/
def uncoupledCAPTopologicalFactor :
    CAPTopologicalFactor CAPUncoupledCarrier
      CAPMinkowskiTopologicalTorus where
  translate := uncoupledTranslate
  translate_zero := uncoupledTranslate_zero
  translate_add := uncoupledTranslate_add
  continuous_translate := continuous_uncoupledTranslate
  torusShift := canonicalCAPMinkowskiTorusShift
  continuous_torusShift :=
    canonicalCAPMinkowskiTorusShift_continuous
  factor := Prod.snd
  continuous_factor := continuous_snd
  factor_surjective := by
    intro point
    exact ⟨(stationaryHAddress, point), rfl⟩
  factor_equivariant := by
    intro translation state
    rfl

/-- The unconditional compact product uses the canonical Minkowski shift. -/
theorem uncoupled_usesCanonicalCAPMinkowskiTorusShift :
    UsesCanonicalCAPMinkowskiTorusShift
      uncoupledCAPTopologicalFactor :=
  rfl

/-- Its continuous normalized CAP dual is therefore completely concrete. -/
def uncoupledNormalizedCAPDualRealization :
    NormalizedCAPDualRealization
      uncoupledCAPTopologicalFactor :=
  canonicalNormalizedCAPDualRealization
    uncoupledCAPTopologicalFactor
    uncoupled_usesCanonicalCAPMinkowskiTorusShift

/--
The exact reason this compact action is not yet the physical CAP hull:
physical translation leaves every hierarchy address unchanged.
-/
theorem uncoupledTranslate_address
    (translation : TranslationPlane)
    (state : CAPUncoupledCarrier) :
    (uncoupledTranslate translation state).1 =
      state.1 :=
  rfl

/-! ## Exact boundary to a physical translation hull -/

/--
Additional source data needed to re-root the compact hierarchy transversal
under physical translations.

This is deliberately weaker than a maximal-equicontinuous-factor package:
it asks only for a genuine continuous `ℝ²` action on the already constructed
transversal.  A CAP implementation must derive `reroot` from authenticated
punctures/return vectors and prove that it agrees with physical translation.
The current affine recipe candidates do not discharge that obligation:
the CAP-deformed boundary paths require their own placement interpreter and
parent-anchor calculation.
-/
structure CAPPhysicalRerooting where
  reroot :
    TranslationPlane →
      CAPHierarchyAddress →
      CAPHierarchyAddress
  reroot_zero :
    ∀ address,
      reroot 0 address = address
  reroot_add :
    ∀ left right address,
      reroot (left + right) address =
        reroot left (reroot right address)
  continuous_reroot :
    Continuous
      (fun input :
        TranslationPlane ×
          CAPHierarchyAddress =>
        reroot input.1 input.2)

/--
Once genuine re-rooting data is supplied, the compact FLC transversal is a
continuous physical translation system.

This theorem packages no torus factor and makes no spectrum claim.
-/
structure CAPContinuousTranslationSystem where
  translate :
    TranslationPlane →
      CAPHierarchyAddress →
      CAPHierarchyAddress
  translate_zero :
    ∀ address,
      translate 0 address = address
  translate_add :
    ∀ left right address,
      translate (left + right) address =
        translate left (translate right address)
  continuous_translate :
    Continuous
      (fun input :
        TranslationPlane × CAPHierarchyAddress =>
        translate input.1 input.2)

/-- Genuine re-rooting data immediately supplies the physical action laws. -/
def CAPPhysicalRerooting.toContinuousTranslationSystem
    (rerooting : CAPPhysicalRerooting) :
    CAPContinuousTranslationSystem where
  translate := rerooting.reroot
  translate_zero := rerooting.reroot_zero
  translate_add := rerooting.reroot_add
  continuous_translate := rerooting.continuous_reroot

/--
The precise source boundary for the physical CAP action: the authenticated
files construct the compact transversal, while this re-rooting operation has
to be derived from CAP-specific child placements, parent anchors, and return
vectors.
-/
def MissingCAPPhysicalActionDatum : Prop :=
  Nonempty CAPPhysicalRerooting

/--
The additional coupling needed to identify the compact Minkowski torus as an
equivariant factor of the physical hierarchy hull.

Unlike `CAPTopologicalFactor`, the hull here is no longer abstract: it is the
compact finite-alphabet address space constructed above.  What remains as
input is exactly the geometric re-rooting and its torus coordinate.
-/
structure CAPPhysicalHullCoupling
    extends CAPPhysicalRerooting where
  torusCoordinate :
    CAPHierarchyAddress →
      CAPMinkowskiTopologicalTorus
  continuous_torusCoordinate :
    Continuous torusCoordinate
  torusCoordinate_surjective :
    Function.Surjective torusCoordinate
  torusCoordinate_equivariant :
    ∀ translation address,
      torusCoordinate (reroot translation address) =
        canonicalCAPMinkowskiTorusShift translation +
          torusCoordinate address

/-- A genuine physical coupling instantiates the concrete topological-factor
interface without any further hull assumptions. -/
def CAPPhysicalHullCoupling.toCAPTopologicalFactor
    (coupling : CAPPhysicalHullCoupling) :
    CAPTopologicalFactor CAPHierarchyAddress
      CAPMinkowskiTopologicalTorus where
  translate := coupling.reroot
  translate_zero := coupling.reroot_zero
  translate_add := coupling.reroot_add
  continuous_translate := coupling.continuous_reroot
  torusShift := canonicalCAPMinkowskiTorusShift
  continuous_torusShift :=
    canonicalCAPMinkowskiTorusShift_continuous
  factor := coupling.torusCoordinate
  continuous_factor :=
    coupling.continuous_torusCoordinate
  factor_surjective :=
    coupling.torusCoordinate_surjective
  factor_equivariant :=
    coupling.torusCoordinate_equivariant

theorem CAPPhysicalHullCoupling.usesCanonicalShift
    (coupling : CAPPhysicalHullCoupling) :
    UsesCanonicalCAPMinkowskiTorusShift
      coupling.toCAPTopologicalFactor :=
  rfl

/-- A genuine physical coupling automatically inherits the concrete
normalized CAP dual characters and exact physical phases. -/
def CAPPhysicalHullCoupling.normalizedDualRealization
    (coupling : CAPPhysicalHullCoupling) :
    NormalizedCAPDualRealization
      coupling.toCAPTopologicalFactor :=
  canonicalNormalizedCAPDualRealization
    coupling.toCAPTopologicalFactor
    coupling.usesCanonicalShift

/--
The full source boundary before a concrete CAP topological factor is
available.
-/
def MissingCAPPhysicalHullFactorDatum : Prop :=
  Nonempty CAPPhysicalHullCoupling

end

end CAPHierarchyTransversal
end HatHull
end EEPRH
