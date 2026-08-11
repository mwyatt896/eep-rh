import EEPRH.HatHull.CAPFWindowFirstReturnWindowSeparation
import EEPRH.HatHull.CAPWindowPrimitivity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Density and uniqueness for the `F⁰` first-return attractor

This file contains two independent symbolic results.

First, it packages the exact topological mechanism by which finite
first-return cylinders are dense in the full `F⁰` CAP window.  A point is
coded by an infinite legal backward address.  If that address returns, its
first return already contains the point.  If it never returns, an arbitrarily
long prefix can be completed by an authenticated path back to `F⁰`; the
resulting return cylinder lies inside the original prefix cylinder.  Uniform
cylinder shrinkage then gives approximation.

Second, it proves a general fixed-point uniqueness theorem for the closed
Hutchinson operator of any uniformly contracting family.  The theorem is
stated for an arbitrary index type, so it applies in particular to the
countable family of genuine first-return words.

No source-triangle fill, source-triangle separation, seed interior, boundary
regularity, or measure argument is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowReturnAttractorUniqueness

open scoped Topology
open Filter
open Set
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowFiniteCoding
open CAPWindowPrimitivity
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnWindowSeparation
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## A general closed Hutchinson uniqueness theorem -/

section Hutchinson

variable {X I : Type*} [MetricSpace X]

/-- Closed Hutchinson operator of a family of maps. -/
def closedHutchinson
    (maps : I → X → X)
    (set : Set X) : Set X :=
  closure (⋃ index : I, maps index '' set)

/--
The closed Hutchinson operator of a uniformly `c`-Lipschitz family contracts
Hausdorff distance by at most `c`.
-/
theorem hausdorffDist_closedHutchinson_le
    (maps : I → X → X)
    (c : ℝ)
    (hcpos : 0 < c)
    (hLipschitz :
      ∀ index : I,
        LipschitzWith ⟨c, hcpos.le⟩ (maps index))
    (left right : Set X)
    (hleftNonempty : left.Nonempty)
    (hrightNonempty : right.Nonempty)
    (hleftBounded : Bornology.IsBounded left)
    (hrightBounded : Bornology.IsBounded right) :
    Metric.hausdorffDist
        (closedHutchinson maps left)
        (closedHutchinson maps right) ≤
      c * Metric.hausdorffDist left right := by
  rw [closedHutchinson, closedHutchinson,
    Metric.hausdorffDist_closure]
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  let delta : ℝ := epsilon / c
  have hdelta : 0 < delta :=
    div_pos hepsilon hcpos
  have hfinite :
      Metric.hausdorffEDist left right ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      hleftNonempty hrightNonempty
      hleftBounded hrightBounded
  have hstrict :
      Metric.hausdorffDist left right <
        Metric.hausdorffDist left right + delta :=
    lt_add_of_pos_right _ hdelta
  have hboundNonneg :
      0 ≤
        c * Metric.hausdorffDist left right +
          epsilon :=
    add_nonneg
      (mul_nonneg hcpos.le
        Metric.hausdorffDist_nonneg)
      hepsilon.le
  apply Metric.hausdorffDist_le_of_mem_dist
    hboundNonneg
  · intro point membership
    rcases Set.mem_iUnion.1 membership with
      ⟨index, sourcePoint, sourceMembership, rfl⟩
    obtain ⟨targetPoint, targetMembership,
        hdistance⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt
        sourceMembership hstrict hfinite
    refine
      ⟨maps index targetPoint,
        Set.mem_iUnion.2
          ⟨index,
            ⟨targetPoint, targetMembership, rfl⟩⟩,
        ?_⟩
    have hlip :=
      (hLipschitz index).dist_le_mul
        sourcePoint targetPoint
    calc
      dist (maps index sourcePoint)
          (maps index targetPoint) ≤
        c * dist sourcePoint targetPoint := hlip
      _ ≤
        c *
          (Metric.hausdorffDist left right + delta) :=
        mul_le_mul_of_nonneg_left hdistance.le hcpos.le
      _ =
        c * Metric.hausdorffDist left right +
          epsilon := by
        dsimp [delta]
        field_simp
  · intro point membership
    rcases Set.mem_iUnion.1 membership with
      ⟨index, sourcePoint, sourceMembership, rfl⟩
    obtain ⟨targetPoint, targetMembership,
        hdistance⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt'
        sourceMembership hstrict hfinite
    refine
      ⟨maps index targetPoint,
        Set.mem_iUnion.2
          ⟨index,
            ⟨targetPoint, targetMembership, rfl⟩⟩,
        ?_⟩
    have hlip :=
      (hLipschitz index).dist_le_mul
        sourcePoint targetPoint
    calc
      dist (maps index sourcePoint)
          (maps index targetPoint) ≤
        c * dist sourcePoint targetPoint := hlip
      _ ≤
        c *
          (Metric.hausdorffDist left right + delta) :=
        mul_le_mul_of_nonneg_left
          (by simpa [dist_comm] using hdistance.le)
          hcpos.le
      _ =
        c * Metric.hausdorffDist left right +
          epsilon := by
        dsimp [delta]
        field_simp

/--
Two nonempty bounded closed fixed points of one uniformly strict contracting
closed Hutchinson operator coincide.
-/
theorem closedHutchinson_fixedPoint_unique
    (maps : I → X → X)
    (c : ℝ)
    (hcpos : 0 < c)
    (hclt : c < 1)
    (hLipschitz :
      ∀ index : I,
        LipschitzWith ⟨c, hcpos.le⟩ (maps index))
    (left right : Set X)
    (hleftClosed : IsClosed left)
    (hrightClosed : IsClosed right)
    (hleftNonempty : left.Nonempty)
    (hrightNonempty : right.Nonempty)
    (hleftBounded : Bornology.IsBounded left)
    (hrightBounded : Bornology.IsBounded right)
    (hleftFixed : closedHutchinson maps left = left)
    (hrightFixed : closedHutchinson maps right = right) :
    left = right := by
  have hfinite :
      Metric.hausdorffEDist left right ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      hleftNonempty hrightNonempty
      hleftBounded hrightBounded
  have hcontract :
      Metric.hausdorffDist left right ≤
        c * Metric.hausdorffDist left right := by
    have estimate :=
      hausdorffDist_closedHutchinson_le
        maps c hcpos hLipschitz
        left right hleftNonempty hrightNonempty
        hleftBounded hrightBounded
    rw [hleftFixed, hrightFixed] at estimate
    exact estimate
  have hzero :
      Metric.hausdorffDist left right = 0 := by
    have hnonneg :=
      Metric.hausdorffDist_nonneg
        (s := left) (t := right)
    nlinarith
  exact
    (hleftClosed.hausdorffDist_zero_iff_eq
      hrightClosed hfinite).1 hzero

end Hutchinson

/-! ## First-return maps are uniformly strict contractions -/

/-- Every genuine first-return word has positive depth. -/
theorem firstReturn_depth_pos
    (word : CAPF0FirstReturnWord) :
    0 < word.1 := by
  rcases word with ⟨depth, word⟩
  cases depth with
  | zero =>
      cases word
  | succ depth =>
      exact Nat.zero_lt_succ depth

/-- Every genuine first-return action is `η₋`-Lipschitz. -/
theorem lipschitzWith_firstReturnAffine_eta
    (word : CAPF0FirstReturnWord) :
    LipschitzWith
      ⟨etaConjReal, etaConjReal_pos.le⟩
      (firstReturnAffine word) := by
  apply
    (lipschitzWith_windowWordAffine
      (firstReturnFiniteWord word)).weaken
  exact
    pow_le_of_le_one
      etaConjReal_pos.le
      etaConjReal_lt_one.le
      (Nat.ne_of_gt (firstReturn_depth_pos word))

/-- Closed Hutchinson operator of all genuine `F⁰` first returns. -/
def firstReturnHutchinson
    (set : Set CAPProjectionPlane) :
    Set CAPProjectionPlane :=
  closedHutchinson firstReturnAffine set

/-! ## Authenticated finite completion back to `F⁰` -/

/--
A finite backward word avoids `F⁰` at each selected source.  Its initial
target is not tested; for a nonreturn address based at `F⁰`, this lets the
word start at `F⁰` and immediately leave it.
-/
def FiniteWordAvoidsF0 :
    {depth : ℕ} →
      {initial terminal : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
      Prop
  | _, _, _, .nil _ => True
  | _, _, _, .cons edge _ _ tail =>
      edgeSource edge ≠ f0WindowClass ∧
        FiniteWordAvoidsF0 tail

/--
Prepend an `F⁰`-avoiding finite prefix to a first-passage tail.  The total
depth is retained existentially, avoiding irrelevant arithmetic casts.
-/
def prependFiniteWordFirstPassage
    {prefixDepth tailDepth : ℕ}
    {initial terminal : CAPWindowClass}
    (finitePrefix :
      CAPWindowFiniteWord prefixDepth initial terminal)
    (havoid : FiniteWordAvoidsF0 finitePrefix)
    (tail : CAPF0FirstPassageWord tailDepth terminal) :
    AnyFirstPassage initial := by
  induction finitePrefix with
  | nil component =>
      exact ⟨tailDepth, tail⟩
  | @cons depth initial next terminal edge
      target_eq source_eq rest inductionHypothesis =>
      have htail :
          FiniteWordAvoidsF0 rest :=
        havoid.2
      let continued :=
        inductionHypothesis htail tail
      exact
        ⟨continued.1 + 1,
          .step edge target_eq source_eq
            (by simpa [source_eq] using havoid.1)
            continued.2⟩

/--
The affine action of the completed first-passage word is exactly the action
of the preserved prefix followed by the appended return tail.
-/
theorem windowWordAffine_prependFiniteWordFirstPassage
    {prefixDepth tailDepth : ℕ}
    {initial terminal : CAPWindowClass}
    (finitePrefix :
      CAPWindowFiniteWord prefixDepth initial terminal)
    (havoid : FiniteWordAvoidsF0 finitePrefix)
    (tail : CAPF0FirstPassageWord tailDepth terminal)
    (point : CAPProjectionPlane) :
    windowWordAffine
        (prependFiniteWordFirstPassage
          finitePrefix havoid tail).2.toFiniteWord point =
      windowWordAffine finitePrefix
        (windowWordAffine tail.toFiniteWord point) := by
  induction finitePrefix with
  | nil component =>
      rfl
  | @cons depth initial next terminal edge
      target_eq source_eq rest inductionHypothesis =>
      change
        edgeAffine edge
            (windowWordAffine
              (prependFiniteWordFirstPassage
                rest havoid.2 tail).2.toFiniteWord point) =
          edgeAffine edge
            (windowWordAffine rest
              (windowWordAffine tail.toFiniteWord point))
      rw [inductionHypothesis havoid.2 tail]

/--
The completed return cylinder is contained in the cylinder of the preserved
prefix.
-/
theorem completedFirstPassageCylinder_subset_prefix
    {prefixDepth tailDepth : ℕ}
    {initial terminal : CAPWindowClass}
    (finitePrefix :
      CAPWindowFiniteWord prefixDepth initial terminal)
    (havoid : FiniteWordAvoidsF0 finitePrefix)
    (tail : CAPF0FirstPassageWord tailDepth terminal) :
    windowWordCylinder
        (prependFiniteWordFirstPassage
          finitePrefix havoid tail).2.toFiniteWord ⊆
      windowWordCylinder finitePrefix := by
  rintro point ⟨sourcePoint, sourceMembership, rfl⟩
  rw [windowWordAffine_prependFiniteWordFirstPassage]
  refine
    ⟨windowWordAffine tail.toFiniteWord sourcePoint,
      ?_, rfl⟩
  exact windowWordAffine_mem tail.toFiniteWord
    sourceMembership

/-- Change the propositionally equal initial component of a first passage. -/
def castFirstPassageInitial
    {depth : ℕ}
    {left right : CAPWindowClass}
    (passage : CAPF0FirstPassageWord depth left)
    (hequal : left = right) :
    CAPF0FirstPassageWord depth right :=
  hequal ▸ passage

/-- Initial-index casts do not change the underlying geometric cylinder. -/
theorem windowWordCylinder_castFirstPassageInitial
    {depth : ℕ}
    {left right : CAPWindowClass}
    (passage : CAPF0FirstPassageWord depth left)
    (hequal : left = right) :
    windowWordCylinder
        (castFirstPassageInitial passage hequal).toFiniteWord =
      windowWordCylinder passage.toFiniteWord := by
  cases hequal
  rfl

/-- Every target visited by a forward path, after its source, avoids `F⁰`. -/
def PathTargetsAvoidF0 :
    {source target : CAPWindowClass} →
      CAPWindowPath source target → Prop
  | _, _, .nil _ => True
  | _, _, .cons edge tail =>
      edgeTarget edge ≠ f0WindowClass ∧
        PathTargetsAvoidF0 tail

instance pathTargetsAvoidF0Decidable
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    Decidable (PathTargetsAvoidF0 path) := by
  induction path with
  | nil =>
      exact isTrue trivial
  | cons edge tail inductionHypothesis =>
      exact
        @instDecidableAnd
          (edgeTarget edge ≠ f0WindowClass)
          (PathTargetsAvoidF0 tail)
          (inferInstanceAs
            (Decidable
              (edgeTarget edge ≠ f0WindowClass)))
          inductionHypothesis

/-- A typed path between distinct endpoints has positive length. -/
theorem path_length_pos_of_ne
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target)
    (hne : source ≠ target) :
    0 < path.length := by
  cases path with
  | nil =>
      exact False.elim (hne rfl)
  | cons edge tail =>
      simp

/--
Extend an existing first passage along a forward path whose visited targets
avoid `F⁰`.
-/
def extendFirstPassageAlongPath
    {passageDepth : ℕ}
    {source target : CAPWindowClass}
    (passage :
      CAPF0FirstPassageWord passageDepth source)
    (hsource : source ≠ f0WindowClass)
    (path : CAPWindowPath source target)
    (havoid : PathTargetsAvoidF0 path) :
    AnyFirstPassage target := by
  induction path generalizing passageDepth with
  | nil component =>
      exact ⟨passageDepth, passage⟩
  | cons edge path inductionHypothesis =>
      let nextPassage :
          CAPF0FirstPassageWord
            (passageDepth + 1) (edgeTarget edge) :=
        .step edge rfl rfl hsource passage
      exact
        inductionHypothesis
          nextPassage havoid.1 havoid.2

/--
Reverse a positive forward path out of `F⁰` into an exact first-passage word.
-/
def firstPassageOfPathFromF0
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target)
    (hsource : source = f0WindowClass)
    (hpositive : 0 < path.length)
    (havoid : PathTargetsAvoidF0 path) :
    AnyFirstPassage target := by
  induction path with
  | nil =>
      simp at hpositive
  | cons edge tail inductionHypothesis =>
      let first :
          CAPF0FirstPassageWord 1
            (edgeTarget edge) :=
        .finish edge rfl
          (by simpa using hsource)
      exact
        extendFirstPassageAlongPath
          first havoid.1 tail havoid.2

/--
The explicit canonical route from `F⁰` to any other oriented component never
revisits `F⁰`.
-/
theorem canonicalWindowPath_from_f0_avoidsF0
    (target : CAPWindowClass)
    (hne : target ≠ f0WindowClass) :
    PathTargetsAvoidF0
      (canonicalWindowPath f0WindowClass target) := by
  rcases target with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;>
    first
    | exact (hne rfl).elim
    | decide

/-- Every component other than `F⁰` has an authenticated first passage back
to `F⁰` in the backward address direction. -/
def canonicalFirstPassageToF0
    (target : CAPWindowClass)
    (hne : target ≠ f0WindowClass) :
    AnyFirstPassage target :=
  firstPassageOfPathFromF0
    (canonicalWindowPath f0WindowClass target)
    rfl
    (path_length_pos_of_ne
      (canonicalWindowPath f0WindowClass target)
      hne.symm)
    (canonicalWindowPath_from_f0_avoidsF0
      target hne)

/-! ## Preserving a nonreturn prefix and appending the canonical return -/

/-- An infinite backward address never selects `F⁰` as a source. -/
def AddressNeverReturnsF0
    (address : CAPWindowBackwardAddress) : Prop :=
  ∀ depth : ℕ,
    edgeSource (address.1 depth) ≠ f0WindowClass

/-- Every finite prefix of a nonreturn address avoids `F⁰`. -/
theorem finiteWordAvoidsF0_windowWordPrefix
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hnever : AddressNeverReturnsF0 address) :
    FiniteWordAvoidsF0
      (windowWordPrefix depth address) := by
  induction depth generalizing address with
  | zero =>
      trivial
  | succ depth inductionHypothesis =>
      refine ⟨hnever 0, ?_⟩
      apply inductionHypothesis
      intro index
      simpa [AddressNeverReturnsF0,
        windowAddressShift_apply] using
        hnever (index + 1)

/-- After any positive prefix of a nonreturn address, the terminal component
is not `F⁰`. -/
theorem prefixTerminal_ne_f0_of_neverReturns
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hnever : AddressNeverReturnsF0 address) :
    edgeTarget (address.1 (depth + 1)) ≠
      f0WindowClass := by
  intro hequal
  apply hnever depth
  exact (address.2 depth).trans hequal

/--
For every positive preserved prefix of a nonreturn address based at `F⁰`,
there is a genuine finite first-return cylinder contained in that prefix
cylinder.
-/
theorem exists_firstReturnWindowCylinder_subset_prefix_of_neverReturns
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hinitial :
      edgeTarget (address.1 0) = f0WindowClass)
    (hnever : AddressNeverReturnsF0 address) :
    ∃ word : CAPF0FirstReturnWord,
      firstReturnWindowCylinder word ⊆
        windowWordCylinder
          (windowWordPrefix (depth + 1) address) := by
  let finitePrefix :=
    windowWordPrefix (depth + 1) address
  have hprefix :
      FiniteWordAvoidsF0 finitePrefix :=
    finiteWordAvoidsF0_windowWordPrefix
      (depth + 1) address hnever
  have hterminal :
      edgeTarget (address.1 (depth + 1)) ≠
        f0WindowClass :=
    prefixTerminal_ne_f0_of_neverReturns
      depth address hnever
  let returnTail :=
    canonicalFirstPassageToF0
      (edgeTarget (address.1 (depth + 1)))
      hterminal
  let completed :=
    prependFiniteWordFirstPassage
      finitePrefix hprefix returnTail.2
  have hsubset :
      windowWordCylinder completed.2.toFiniteWord ⊆
        windowWordCylinder finitePrefix :=
    completedFirstPassageCylinder_subset_prefix
      finitePrefix hprefix returnTail.2
  let word : CAPF0FirstReturnWord :=
    ⟨completed.1,
      castFirstPassageInitial completed.2 hinitial⟩
  exact
    ⟨word,
      by
        rw [firstReturnWindowCylinder,
          firstReturnFiniteWord,
          windowWordCylinder_castFirstPassageInitial]
        simpa [finitePrefix] using hsubset⟩

/-! ## A returning address lies in its genuine first-return cylinder -/

/-- Shift the terminal return equation by one address edge. -/
def shiftedReturnFinal
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hfinal :
      edgeSource (address.1 (depth + 1)) =
        f0WindowClass) :
    edgeSource
        ((windowAddressShift address).1 depth) =
      f0WindowClass := by
  simpa only [windowAddressShift_apply] using hfinal

/-- Shift the strict pre-return avoidance equations by one address edge. -/
def shiftedReturnBefore
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hbefore :
      ∀ index : ℕ, index < depth + 1 →
        edgeSource (address.1 index) ≠
          f0WindowClass) :
    ∀ index : ℕ, index < depth →
      edgeSource
          ((windowAddressShift address).1 index) ≠
        f0WindowClass := by
  intro index hindex
  simpa only [windowAddressShift_apply,
    Nat.add_comm] using
    hbefore (index + 1)
      (Nat.succ_lt_succ hindex)

/-- The first source of a positive minimal-return prefix is not `F⁰`. -/
def firstSourceNeF0BeforeReturn
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hbefore :
      ∀ index : ℕ, index < depth + 1 →
        edgeSource (address.1 index) ≠
          f0WindowClass) :
    edgeTarget (address.1 1) ≠
      f0WindowClass := by
  simpa only [← address.2 0] using
    hbefore 0 (Nat.zero_lt_succ depth)

/-- The shifted address begins at the next target component. -/
theorem shiftedAddressInitial_eq
    (address : CAPWindowBackwardAddress) :
    edgeTarget
        ((windowAddressShift address).1 0) =
      edgeTarget (address.1 1) :=
  rfl

/--
Build the first-return word ending at a specified first `F⁰` source of an
infinite address.
-/
def addressFirstReturnWord
    : (depth : ℕ) →
      (address : CAPWindowBackwardAddress) →
      (hfinal :
        edgeSource (address.1 depth) =
          f0WindowClass) →
      (hbefore :
        ∀ index : ℕ, index < depth →
          edgeSource (address.1 index) ≠
            f0WindowClass) →
      CAPF0FirstPassageWord (depth + 1)
        (edgeTarget (address.1 0))
  | 0, address, hfinal, _ =>
      .finish (address.1 0) rfl hfinal
  | depth + 1, address, hfinal, hbefore =>
      .step (address.1 0) rfl
        (address.2 0)
        (firstSourceNeF0BeforeReturn
          depth address hbefore)
        (by
          exact
            castFirstPassageInitial
              (addressFirstReturnWord depth
                (windowAddressShift address)
                (shiftedReturnFinal
                  depth address hfinal)
                (shiftedReturnBefore
                  depth address hbefore))
              (shiftedAddressInitial_eq address))

theorem addressFirstReturnWord_succ
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hfinal :
      edgeSource (address.1 (depth + 1)) =
        f0WindowClass)
    (hbefore :
      ∀ index : ℕ, index < depth + 1 →
        edgeSource (address.1 index) ≠
          f0WindowClass) :
    addressFirstReturnWord (depth + 1)
        address hfinal hbefore =
      .step (address.1 0) rfl
        (address.2 0)
        (firstSourceNeF0BeforeReturn
          depth address hbefore)
        (castFirstPassageInitial
          (addressFirstReturnWord depth
            (windowAddressShift address)
            (shiftedReturnFinal
              depth address hfinal)
            (shiftedReturnBefore
              depth address hbefore))
          (shiftedAddressInitial_eq address)) := by
  rfl

/-- The coded phase lies in the genuine first-return cylinder determined by
its first `F⁰` source. -/
theorem windowAddressPhase_mem_addressFirstReturnCylinder
    (depth : ℕ)
    (address : CAPWindowBackwardAddress)
    (hfinal :
      edgeSource (address.1 depth) =
        f0WindowClass)
    (hbefore :
      ∀ index : ℕ, index < depth →
        edgeSource (address.1 index) ≠
          f0WindowClass) :
    windowAddressPhase address ∈
      firstPassageWindowCylinder
        (addressFirstReturnWord
          depth address hfinal hbefore) := by
  induction depth generalizing address with
  | zero =>
      simp only [addressFirstReturnWord]
      rw [firstPassageWindowCylinder_finish,
        windowAddressPhase_cocycle]
      refine
        ⟨windowAddressPhase
            (windowAddressShift address),
          ?_, rfl⟩
      have hmembership :=
        windowAddressPhase_mem_capInternalWindows
          (windowAddressShift address)
      have hterminal :
          edgeTarget (address.1 1) =
            f0WindowClass :=
        (address.2 0).symm.trans hfinal
      change
        windowAddressPhase
            (windowAddressShift address) ∈
          capInternalWindows
            (edgeTarget (address.1 1))
        at hmembership
      simpa [hterminal] using hmembership
  | succ depth inductionHypothesis =>
      rw [addressFirstReturnWord_succ,
        firstPassageWindowCylinder_step]
      have htailFinal :
          edgeSource
              ((windowAddressShift address).1 depth) =
            f0WindowClass := by
        exact shiftedReturnFinal
          depth address hfinal
      have htailBefore :
          ∀ index : ℕ, index < depth →
            edgeSource
              ((windowAddressShift address).1 index) ≠
              f0WindowClass := by
        exact shiftedReturnBefore
          depth address hbefore
      have htailMembership :=
        inductionHypothesis
          (windowAddressShift address)
          htailFinal htailBefore
      rw [windowAddressPhase_cocycle]
      refine
        ⟨windowAddressPhase
            (windowAddressShift address),
          ?_, rfl⟩
      change
        windowAddressPhase
            (windowAddressShift address) ∈
          windowWordCylinder
            (castFirstPassageInitial
              (addressFirstReturnWord depth
                (windowAddressShift address)
                (shiftedReturnFinal
                  depth address hfinal)
              (shiftedReturnBefore
                  depth address hbefore))
              (shiftedAddressInitial_eq address)).toFiniteWord
      rw [windowWordCylinder_castFirstPassageInitial]
      exact htailMembership

/-- If a legal address based at `F⁰` ever returns, its coded point belongs to
the genuine finite first-return union. -/
theorem windowAddressPhase_mem_firstReturnWindowUnion_of_returns
    (address : CAPWindowBackwardAddress)
    (hinitial :
      edgeTarget (address.1 0) = f0WindowClass)
    (hreturns :
      ∃ depth : ℕ,
        edgeSource (address.1 depth) =
          f0WindowClass) :
    windowAddressPhase address ∈
      firstReturnWindowUnion := by
  let firstDepth : ℕ := Nat.find hreturns
  have hfinal :
      edgeSource (address.1 firstDepth) =
        f0WindowClass :=
    Nat.find_spec hreturns
  have hbefore :
      ∀ index : ℕ, index < firstDepth →
        edgeSource (address.1 index) ≠
          f0WindowClass := by
    intro index hindex hequal
    have hminimal :
        firstDepth ≤ index :=
      Nat.find_min' hreturns hequal
    omega
  let passage :=
    addressFirstReturnWord firstDepth address
      hfinal hbefore
  have hpassage :
      windowAddressPhase address ∈
        firstPassageWindowCylinder passage :=
    windowAddressPhase_mem_addressFirstReturnCylinder
      firstDepth address hfinal hbefore
  let word : CAPF0FirstReturnWord :=
    ⟨firstDepth + 1,
      castFirstPassageInitial passage hinitial⟩
  rw [firstReturnWindowUnion]
  exact Set.mem_iUnion.2
    ⟨word,
      by
        rw [firstReturnWindowCylinder,
          firstReturnFiniteWord,
          windowWordCylinder_castFirstPassageInitial]
        exact hpassage⟩

/-! ## Exact density of finite first returns -/

/--
A nonreturn coded point is a limit of genuine finite first-return cylinders:
preserve a sufficiently long prefix and append the authenticated canonical
return route.
-/
theorem windowAddressPhase_mem_closure_firstReturnWindowUnion_of_neverReturns
    (address : CAPWindowBackwardAddress)
    (hinitial :
      edgeTarget (address.1 0) = f0WindowClass)
    (hnever : AddressNeverReturnsF0 address) :
    windowAddressPhase address ∈
      closure firstReturnWindowUnion := by
  rw [Metric.mem_closure_iff]
  intro epsilon hepsilon
  have hsmall :
      ∀ᶠ depth : ℕ in atTop,
        Metric.diam
            (windowWordCylinder
              (windowWordPrefix depth address)) <
          epsilon :=
    (tendsto_order.1
      (tendsto_diam_windowWordPrefixCylinder_zero
        address)).2 epsilon hepsilon
  rw [eventually_atTop] at hsmall
  obtain ⟨threshold, hthreshold⟩ := hsmall
  let preservedDepth : ℕ := threshold + 1
  have hdiameter :
      Metric.diam
          (windowWordCylinder
            (windowWordPrefix preservedDepth address)) <
        epsilon := by
    exact hthreshold preservedDepth
      (Nat.le_succ threshold)
  obtain ⟨word, hwordSubset⟩ :=
    exists_firstReturnWindowCylinder_subset_prefix_of_neverReturns
      threshold address hinitial hnever
  obtain ⟨nearbyPoint, hnearbyReturn⟩ :=
    (windowWordCylinder_nonempty
      (firstReturnFiniteWord word))
  have hnearbyUnion :
      nearbyPoint ∈ firstReturnWindowUnion := by
    rw [firstReturnWindowUnion]
    exact Set.mem_iUnion.2
      ⟨word, hnearbyReturn⟩
  refine ⟨nearbyPoint, hnearbyUnion, ?_⟩
  have hphasePrefix :
      windowAddressPhase address ∈
        windowWordCylinder
          (windowWordPrefix preservedDepth address) :=
    windowAddressPhase_mem_prefixCylinder
      preservedDepth address
  have hnearbyPrefix :
      nearbyPoint ∈
        windowWordCylinder
          (windowWordPrefix preservedDepth address) := by
    apply hwordSubset
    simpa [firstReturnWindowCylinder] using
      hnearbyReturn
  exact
    (Metric.dist_le_diam_of_mem
      (isCompact_windowWordCylinder
        (windowWordPrefix preservedDepth address)).isBounded
      hphasePrefix hnearbyPrefix).trans_lt
        hdiameter

/-- Every point of the full `F⁰` CAP window lies in the closure of the
genuine finite first-return cylinders. -/
theorem f0Window_subset_closure_firstReturnWindowUnion :
    (capInternalWindows f0WindowClass :
      Set CAPProjectionPlane) ⊆
        closure firstReturnWindowUnion := by
  intro point membership
  obtain ⟨address, hinitial, hphase⟩ :=
    exists_windowAddressPhase_eq_of_mem
      f0WindowClass point membership
  rw [← hphase]
  classical
  by_cases hreturns :
      ∃ depth : ℕ,
        edgeSource (address.1 depth) =
          f0WindowClass
  · exact subset_closure
      (windowAddressPhase_mem_firstReturnWindowUnion_of_returns
        address hinitial hreturns)
  · have hnever :
        AddressNeverReturnsF0 address := by
      intro depth hequal
      exact hreturns ⟨depth, hequal⟩
    exact
      windowAddressPhase_mem_closure_firstReturnWindowUnion_of_neverReturns
        address hinitial hnever

/--
The full `F⁰` CAP window is exactly the closure of its genuine finite
first-return cylinders.  This is unconditional and uses no seed interior or
measure argument.
-/
theorem closure_firstReturnWindowUnion_eq_f0 :
    closure firstReturnWindowUnion =
      (capInternalWindows f0WindowClass :
        Set CAPProjectionPlane) := by
  apply Set.Subset.antisymm
  · exact
      (capInternalWindows
        f0WindowClass).isCompact.isClosed
        |>.closure_subset_iff.2
          firstReturnWindowUnion_subset_f0
  · exact f0Window_subset_closure_firstReturnWindowUnion

/-- Equivalent orientation of the exact first-return closure theorem. -/
theorem f0Window_eq_closure_firstReturnWindowUnion :
    (capInternalWindows f0WindowClass :
      Set CAPProjectionPlane) =
        closure firstReturnWindowUnion :=
  closure_firstReturnWindowUnion_eq_f0.symm

/-! ## Fixed-point uniqueness for the CAP first-return operator -/

/-- The first-return Hutchinson operator applied to the actual `F⁰` window
is exactly the closure of the genuine first-return cylinders. -/
theorem firstReturnHutchinson_f0_eq_closure_union :
    firstReturnHutchinson
        (capInternalWindows f0WindowClass :
          Set CAPProjectionPlane) =
      closure firstReturnWindowUnion := by
  rfl

/-- The actual `F⁰` window is a fixed point of the closed first-return
Hutchinson operator. -/
theorem firstReturnHutchinson_f0_fixed :
    firstReturnHutchinson
        (capInternalWindows f0WindowClass :
          Set CAPProjectionPlane) =
      (capInternalWindows f0WindowClass :
        Set CAPProjectionPlane) := by
  rw [firstReturnHutchinson_f0_eq_closure_union,
    closure_firstReturnWindowUnion_eq_f0]

/--
Any other nonempty compact fixed point of the same genuine first-return
operator equals the actual `F⁰` window.  Applying this with the source
triangle requires only a proof that the source triangle is a fixed point;
no separation or fill premise enters this theorem.
-/
theorem compact_firstReturn_fixedPoint_eq_f0
    (candidate : Set CAPProjectionPlane)
    (hcandidateCompact : IsCompact candidate)
    (hcandidateNonempty : candidate.Nonempty)
    (hcandidateFixed :
      firstReturnHutchinson candidate = candidate) :
    candidate =
      (capInternalWindows f0WindowClass :
        Set CAPProjectionPlane) := by
  apply
    closedHutchinson_fixedPoint_unique
      firstReturnAffine etaConjReal
      etaConjReal_pos etaConjReal_lt_one
      lipschitzWith_firstReturnAffine_eta
      candidate
      (capInternalWindows f0WindowClass :
        Set CAPProjectionPlane)
  · exact hcandidateCompact.isClosed
  · exact
      (capInternalWindows
        f0WindowClass).isCompact.isClosed
  · exact hcandidateNonempty
  · exact
      (capInternalWindows f0WindowClass).nonempty
  · exact hcandidateCompact.isBounded
  · exact
      (capInternalWindows
        f0WindowClass).isCompact.isBounded
  · exact hcandidateFixed
  · exact firstReturnHutchinson_f0_fixed

end

end CAPFWindowReturnAttractorUniqueness
end HatHull
end EEPRH
