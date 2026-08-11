import EEPRH.HatHull.CAPInternalWindowCoding
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Compact code spaces for the abstract CAP internal windows

`CAPInternalWindowCoding` proves the exact symbolic converse for the
twenty-four-component graph-directed attractor: every point of every
`capInternalWindows` component is coded by at least one legal backward edge
address.

This file supplies the corresponding topological packaging.

* backward legality is a closed condition in the product of the finite
  discrete edge alphabet;
* the legal backward-address space, and every initial-target fibre, are
  compact Hausdorff spaces;
* the address series is continuous by a uniform summable majorant;
* each target-fibre coding map is a continuous surjection onto the matching
  abstract compact component; and
* the finite total bundle of all target fibres maps continuously and
  surjectively onto the total abstract-window bundle.

These are statements about the abstract fixed family constructed by the
graph-directed IFS.  No uniqueness of coding, window interior, boundary
regularity, disjointness, model-set identification, Delone property,
recognizability, or physical Hat-hull identification is asserted.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowCodeSpace

open scoped BigOperators Topology
open Set
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Closed and compact backward-address spaces -/

/-- Backward legality as a subset of the full finite-edge product. -/
def capWindowBackwardLegalSet :
    Set (ℕ → CAPWindowEdge) :=
  {edges | BackwardWindowLegal edges}

/-- Legality at one adjacent pair is a closed cylinder condition. -/
theorem isClosed_adjacentBackwardWindowLegality
    (depth : ℕ) :
    IsClosed
      {edges : ℕ → CAPWindowEdge |
        edgeSource (edges depth) =
          edgeTarget (edges (depth + 1))} := by
  let legalPairs : Set
      (CAPWindowEdge × CAPWindowEdge) :=
    {pair |
      edgeSource pair.1 =
        edgeTarget pair.2}
  let adjacentPair :
      (ℕ → CAPWindowEdge) →
        CAPWindowEdge × CAPWindowEdge :=
    fun edges =>
      (edges depth, edges (depth + 1))
  have hadjacent : Continuous adjacentPair :=
    (continuous_apply depth).prodMk
      (continuous_apply (depth + 1))
  change IsClosed (adjacentPair ⁻¹' legalPairs)
  exact
    (isClosed_discrete legalPairs).preimage
      hadjacent

/-- Infinite backward legality is closed in the finite-edge product. -/
theorem isClosed_capWindowBackwardLegalSet :
    IsClosed capWindowBackwardLegalSet := by
  rw [show
    capWindowBackwardLegalSet =
      ⋂ depth : ℕ,
        {edges : ℕ → CAPWindowEdge |
          edgeSource (edges depth) =
            edgeTarget (edges (depth + 1))} by
      ext edges
      simp [capWindowBackwardLegalSet,
        BackwardWindowLegal]]
  exact
    isClosed_iInter
      isClosed_adjacentBackwardWindowLegality

/-- The legal backward-address space carries the inherited product topology. -/
instance capWindowBackwardAddressTopologicalSpace :
    TopologicalSpace CAPWindowBackwardAddress :=
  inferInstance

/-- Legal backward addresses form a compact finite-alphabet code space. -/
instance capWindowBackwardAddressCompactSpace :
    CompactSpace CAPWindowBackwardAddress :=
  isClosed_capWindowBackwardLegalSet
    |>.isClosedEmbedding_subtypeVal.compactSpace

instance capWindowBackwardAddressT2Space :
    T2Space CAPWindowBackwardAddress :=
  inferInstance

/-- Initial-target legality as a closed subset of backward addresses. -/
def capWindowAddressesAtSet
    (target : CAPWindowClass) :
    Set CAPWindowBackwardAddress :=
  {address |
    edgeTarget (address.1 0) = target}

/-- Fixing the initial target colour is a closed cylinder condition. -/
theorem isClosed_capWindowAddressesAtSet
    (target : CAPWindowClass) :
    IsClosed (capWindowAddressesAtSet target) := by
  let targetEdges : Set CAPWindowEdge :=
    {edge | edgeTarget edge = target}
  let firstEdge :
      CAPWindowBackwardAddress →
        CAPWindowEdge :=
    fun address => address.1 0
  have hfirst : Continuous firstEdge :=
    (continuous_apply 0).comp
      continuous_subtype_val
  change IsClosed (firstEdge ⁻¹' targetEdges)
  exact
    (isClosed_discrete targetEdges).preimage
      hfirst

/-- A target-indexed address fibre carries the inherited topology. -/
instance capWindowAddressesAtTopologicalSpace
    (target : CAPWindowClass) :
    TopologicalSpace (CAPWindowAddressesAt target) :=
  inferInstance

/-- Every target-indexed legal address fibre is compact. -/
instance capWindowAddressesAtCompactSpace
    (target : CAPWindowClass) :
    CompactSpace (CAPWindowAddressesAt target) :=
  (isClosed_capWindowAddressesAtSet target)
    |>.isClosedEmbedding_subtypeVal.compactSpace

instance capWindowAddressesAtT2Space
    (target : CAPWindowClass) :
    T2Space (CAPWindowAddressesAt target) :=
  inferInstance

/-! ## Continuity of the coding series -/

/-- Reading one edge coordinate is continuous in the product topology. -/
theorem continuous_windowAddressEdge
    (depth : ℕ) :
    Continuous
      (fun address : CAPWindowBackwardAddress =>
        address.1 depth) :=
  (continuous_apply depth).comp
    continuous_subtype_val

/-- Each individual contracting address-series term is continuous. -/
theorem continuous_windowAddressTerm
    (depth : ℕ) :
    Continuous
      (windowAddressTerm depth) := by
  have htranslation :
      Continuous
        (fun edge : CAPWindowEdge =>
          edgeInternalTranslation edge) :=
    continuous_of_discreteTopology
  have hcoordinate :
      Continuous
        (fun address : CAPWindowBackwardAddress =>
          edgeInternalTranslation
            (address.1 depth)) :=
    htranslation.comp
      (continuous_windowAddressEdge depth)
  exact
    hcoordinate.const_smul
      (etaConjReal ^ depth)

/--
The infinite backward-address coding map is continuous.

Continuity follows from the same address-independent summable majorant used
to prove convergence in `CAPInternalWindowCoding`.
-/
theorem continuous_windowAddressPhase :
    Continuous windowAddressPhase := by
  exact
    continuous_tsum
      continuous_windowAddressTerm
      summable_internalPhaseMajorant
      norm_windowAddressTerm_le_majorant

/-- The global coding map packaged as a continuous map. -/
def windowAddressPhaseContinuous :
    C(CAPWindowBackwardAddress,
      CAPProjectionPlane) :=
  ⟨windowAddressPhase,
    continuous_windowAddressPhase⟩

/-! ## Component code spaces and continuous surjections -/

/-- One abstract fixed-window component as a compact subtype. -/
abbrev CAPInternalWindowComponent
    (target : CAPWindowClass) :=
  {point : CAPProjectionPlane //
    point ∈ capInternalWindows target}

instance capInternalWindowComponentCompactSpace
    (target : CAPWindowClass) :
    CompactSpace
      (CAPInternalWindowComponent target) :=
  isCompact_iff_compactSpace.mp
    (capInternalWindows target).isCompact

/--
The coding map from one initial-target address fibre to the corresponding
abstract fixed-window component.
-/
def windowComponentCode
    (target : CAPWindowClass)
    (address : CAPWindowAddressesAt target) :
    CAPInternalWindowComponent target :=
  ⟨windowAddressPhase address.1,
    by
      have membership :=
        windowAddressPhase_mem_capInternalWindows
          address.1
      rw [address.2] at membership
      exact membership⟩

/-- Component coding is continuous. -/
theorem continuous_windowComponentCode
    (target : CAPWindowClass) :
    Continuous (windowComponentCode target) := by
  exact
    (continuous_windowAddressPhase.comp
      continuous_subtype_val).subtype_mk
        (fun address =>
          (windowComponentCode target address).2)

/--
The completed converse theorem makes every component code map surjective.
-/
theorem surjective_windowComponentCode
    (target : CAPWindowClass) :
    Function.Surjective
      (windowComponentCode target) := by
  intro point
  obtain ⟨address, targetEquation,
      phaseEquation⟩ :=
    exists_windowAddressPhase_eq_of_mem
      target point.1 point.2
  refine
    ⟨⟨address, targetEquation⟩, ?_⟩
  apply Subtype.ext
  exact phaseEquation

/-- Equivalently, the component code image is the entire compact subtype. -/
theorem range_windowComponentCode
    (target : CAPWindowClass) :
    Set.range (windowComponentCode target) =
      Set.univ :=
  Set.range_eq_univ.mpr
    (surjective_windowComponentCode target)

/--
In the ambient internal plane, the coding image is exactly the requested
abstract fixed-window component.
-/
theorem range_windowAddressPhase_at_eq_capInternalWindows
    (target : CAPWindowClass) :
    Set.range
        (fun address : CAPWindowAddressesAt target =>
          windowAddressPhase address.1) =
      (capInternalWindows target :
        Set CAPProjectionPlane) :=
  (capInternalWindows_eq_range_windowAddressPhase
    target).symm

/-! ## Finite total bundles -/

/-- Disjoint finite bundle of all target-indexed backward code spaces. -/
abbrev CAPTotalWindowAddress :=
  Σ target : CAPWindowClass,
    CAPWindowAddressesAt target

/-- Disjoint finite bundle of all abstract fixed-window components. -/
abbrev CAPTotalInternalWindow :=
  Σ target : CAPWindowClass,
    CAPInternalWindowComponent target

instance capTotalWindowAddressCompactSpace :
    CompactSpace CAPTotalWindowAddress :=
  inferInstance

instance capTotalInternalWindowCompactSpace :
    CompactSpace CAPTotalInternalWindow :=
  inferInstance

/-- Target-preserving coding on the total twenty-four-component bundle. -/
def totalWindowCode :
    CAPTotalWindowAddress →
      CAPTotalInternalWindow :=
  Sigma.map id
    (fun target =>
      windowComponentCode target)

/-- The total target-preserving code is continuous. -/
theorem continuous_totalWindowCode :
    Continuous totalWindowCode := by
  exact
    Continuous.sigma_map
      (fun target =>
        continuous_windowComponentCode target)

/-- The total target-preserving code is surjective. -/
theorem surjective_totalWindowCode :
    Function.Surjective totalWindowCode := by
  rintro ⟨target, point⟩
  obtain ⟨address, codeEquation⟩ :=
    surjective_windowComponentCode
      target point
  refine ⟨⟨target, address⟩, ?_⟩
  change
    (⟨target,
      windowComponentCode target address⟩ :
        CAPTotalInternalWindow) =
      ⟨target, point⟩
  apply Sigma.ext
  · rfl
  · exact heq_of_eq codeEquation

/-- The total code image is the entire total abstract-window bundle. -/
theorem range_totalWindowCode :
    Set.range totalWindowCode =
      Set.univ :=
  Set.range_eq_univ.mpr
    surjective_totalWindowCode

end

end CAPWindowCodeSpace
end HatHull
end EEPRH
